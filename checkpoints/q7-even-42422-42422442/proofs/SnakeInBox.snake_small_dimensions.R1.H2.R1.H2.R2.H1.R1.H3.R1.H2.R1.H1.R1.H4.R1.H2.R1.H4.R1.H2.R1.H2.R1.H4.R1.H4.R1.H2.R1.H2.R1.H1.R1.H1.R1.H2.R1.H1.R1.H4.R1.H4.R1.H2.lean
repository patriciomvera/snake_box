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
private def s27980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 8707836089169320017990) (lf 57349)) (node (lf 26941189349415) (lf 7084369458605781860368) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583948877) (lf 1080973869248528456) (lf 7583948877) (lf 7583948877)) (node (lf 132507057873069) (lf 972855590743572494) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 1144021517400522768) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 7896125284738862252062) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 137998104920076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415253) (lf 7305649325995941199894) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925139) (lf 98966985883700) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1153059504323035172) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 7969876235535350530084) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794689) (lf 117653516173379) (lf 794689) (lf 794689)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 1071965570347876400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8781695132953935151192) (lf 1597587)) (node (lf 1071952929991475342) (lf 8855337954478412857360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473472877428808) (lf 1135019264605536332) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826572574767) (lf 8707754993589701623822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758505101) (lf 963877533244899358) (lf 13758505101) (lf 13758505101)) (node (lf 9076626847213796245654) (lf 783720898397323308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130504671069667342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 1135007172595253302) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 7896107279136445759534) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 138003205521456) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002305) (lf 8707908128071660404772) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113556504708) (lf 14362632278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 963870381587415094) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 738667307924226060) (lf 7449927751) (lf 7449927751)) (node (lf 3440955) (lf 1153051255569743920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 9076870070726705397868) (lf 11074183301)) (node (lf 11216124835161333661712) (lf 131951059927056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 1080980466318344270) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788341934) (lf 7969732111551181389844) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96216999387275) (lf 900814488306475052) (lf 96216999387275) (lf 96216999387275)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 1130522263658627092) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1024123) (lf 9076770944255903072278) (lf 1024123) (lf 1024123))) (node (node (lf 729109) (lf 1135012670153392192) (lf 729109) (lf 729109)) (node (lf 1153027620231151800) (lf 117659421818926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 1153059505665212472) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326211) (lf 9445561719338782097446) (lf 3326211) (lf 3326211))) (node (node (lf 1368229) (lf 1135039058432458864) (lf 1368229) (lf 1368229)) (node (lf 5167996939) (lf 8265060184905422045248) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 8707745985290935238668) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 9445624779629170049080) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 918813493921603600) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 7379517371482252951582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 131955757547606) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657969201) (lf 9002893894868871446548) (lf 8657969201) (lf 8657969201))) (node (node (lf 3288473613) (lf 810743594935025710) (lf 3288473613) (lf 3288473613)) (node (lf 4362575925) (lf 11543363628) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1130533258909286422) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 828752495148138532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2080563215) (lf 112163272900684) (lf 2080563215) (lf 2080563215)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 882806686598234160) (lf 3178789) (lf 3178789))) (node (node (lf 26941055082509) (lf 8855148803294062952464) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 9298122889031309770816) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 6125057700878335901710) (lf 16040960235) (lf 16040960235)) (node (lf 3473749) (lf 9002902928456405270596) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 9445705852119044259910) (lf 1138821)) (node (lf 61026184060967) (lf 8855256889685120040976) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302198289) (lf 8265105225299742343240) (lf 5302198289) (lf 5302198289)) (node (lf 139104396091597) (lf 1107963581577953294) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 909820592747806859) (lf 810737553727979550) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407757334) (lf 9298077834343338311710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 1130522263121756172) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 747680004737122326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 1080962874132160564) (lf 14295408773) (lf 14295408773)) (node (lf 8523358271) (lf 8264961095818015064110) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 1130512369261789222) (lf 2072797) (lf 2072797)) (node (lf 70927023841377) (lf 7969885242734605287460) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1368227) (lf 1335374) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 8855301946572114755638) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 1153059509154873452) (lf 15906676933) (lf 15906676933)) (node (lf 3326257) (lf 1044953867785797680) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8781713147352444665944) (lf 2483134469)) (node (lf 26941189365777) (lf 112159850332176) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716473472877395984) (lf 116561923440716) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 69826438291535) (lf 8781623034677966864398) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 9297942734051098345516) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 1062927584632987662) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 9445561710542689075222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 918839882200670272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 112161863598126) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 138005084799024) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686305) (lf 9445777891021384646692) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10847144912193109418018) (lf 1080987066810892384) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159881) (lf 8265105215404137693238) (lf 7047159881) (lf 7047159881)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 1153055653616320560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 711647910458277904) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1135024762163740750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 9002758786880050085908) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 123159866671304) (lf 1130538756333289492) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056435) (lf 9076861016248450646038) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 1144019866924638272) (lf 253979) (lf 253979)) (node (lf 1597507) (lf 131953073193006) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 972885279906660420) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567))) (node (node (lf 1908901) (lf 16912769148) (lf 1908901) (lf 1908901)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 9076689873965052117004) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342663) (lf 9076770962947600744504) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 1008895936393117712) (lf 1187975) (lf 1187975)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 131956428636256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 8560181044298291658772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956877) (lf 1008901984982138926) (lf 9731956877) (lf 9731956877)) (node (lf 8389107765) (lf 117659287601196) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1153059503383511062) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1044925280483147812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 104464276177038) (lf 1008918479804039244) (lf 104464276177038) (lf 104464276177038)) (node (lf 8412670172896167502018) (lf 8855355988668131672116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1153059506604736582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1098979471933243440) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238059478307651620) (lf 6715398548333900709904) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 9298167925027583557696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 7305649321597894688782) (lf 16040943787) (lf 16040943787)) (node (lf 3473751) (lf 8707836088069808390212) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 9076843028238220197958) (lf 1138823)) (node (lf 91277957880799342247591950) (lf 864770298527350800) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510190665) (lf 8855446071655795523656) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007368016167116) (lf 9002839848374808018958) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95117487743115) (lf 878307491057238046) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 8855446048566051340318) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130537656284774412) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 828744798566744086) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691241495) (lf 1135006073083625524) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 70927023611969) (lf 9002902910864219226148) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10773348927599370608674) (lf 138551552344142) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130538762775740532) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 1153040260453302320) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 9445840970003470270552) (lf 4630814725)) (node (lf 62125695688721) (lf 9664315408) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309199059) (lf 9298122895628379537484) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 9076861011850404134926) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603766799) (lf 1135014319085289502) (lf 25840603766799) (lf 25840603766799)) (node (lf 1405158271937331252) (lf 7896017206044386557996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 5973385289) (lf 1152999578522574862) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 9445615753738217619478) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 954868679756505152) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543153) (lf 1008901980485697582) (lf 4362543153) (lf 4362543153)) (node (lf 794713) (lf 1130512370469748792) (lf 794713) (lf 794713)) (node (lf 1157564759124345056) (lf 828753594659766310) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12282355879) (lf 15033983072) (lf 12282355879) (lf 12282355879)) (node (lf 14564270279) (lf 131953610063926) (lf 14564270279) (lf 14564270279)) (node (lf 15638257831) (lf 972854491231944716) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 8560172056890246201400) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 1135039055815114830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210993) (lf 891794094777827348) (lf 7584210993) (lf 7584210993))) (node (node (lf 783713206245908618) (lf 1080958476085649452) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564851) (lf 9298059827641410191404) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 82466593529878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558109) (lf 9445840933719586553878) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14832607381) (lf 109956397858883) (lf 14832607381) (lf 14832607381)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 8781623047872106397734) (lf 3211535) (lf 3211535))) (node (node (lf 3154485291) (lf 17046683715) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1080969471202017344) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 9076861010750892507148) (lf 16175145191) (lf 16175145191)) (node (lf 3178833) (lf 9076861034940148318264) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490069637) (lf 1080971122617221136) (lf 13490069637) (lf 13490069637)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 140753663541480) (lf 9003056024455457079316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 12013707411) (lf 12013707411)) (node (lf 1581245) (lf 138550008840236) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1107975676205858852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552427150) (lf 13690830915) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172895966150788) (lf 1008905279020580916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130537661385048152) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 972885277557686320) (lf 3227943) (lf 3227943))) (node (node (lf 130304812884109) (lf 95667175669776) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 138551351017536) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391835) (lf 9445705851019532632132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 9076897071433748742214) (lf 1204363)) (node (lf 131403384938639) (lf 105562780467216) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510190609) (lf 138551887888456) (lf 6510190609) (lf 6510190609)) (node (lf 9298226494919463764140) (lf 8560172033800502018062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940485) (lf 86866653634590) (lf 9731940485) (lf 9731940485)) (node (lf 135801968320663) (lf 139648580960286) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 738668412469018638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 1098960780235505686) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 963870386754863158) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 8523604047) (lf 101158828245019) (lf 8523604047) (lf 8523604047)) (node (lf 70926084087873) (lf 8707836070477622345764) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12148121765) (lf 14228414548) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 7896125297933001785398) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 639588116121894924) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 1108013059601662000) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1613957) (lf 3359103) (lf 9445795942803289505896) (lf 1613957)) (node (lf 62126769446929) (lf 117657408552976) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374758) (lf 6125057704176870785044) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81604190059559036492267526) (lf 864785697394393132) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953526453) (lf 7379517379178834346028) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764553) (lf 137998641790996) (lf 119311441764553) (lf 119311441764553)) (node (lf 1112522164304265398) (lf 9445624760937472376854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 466967) (lf 1080969474624847936) (lf 466967) (lf 466967)) (node (lf 141300197744825) (lf 8265096203806836424750) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1130534360702631992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157563658807279808) (lf 1153012772662280230) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15503646887) (lf 16107044899) (lf 15503646887) (lf 15503646887)) (node (lf 15638012101) (lf 8265042170506912530496) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 8560181064089500958776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 864780748316999696) (lf 1368199) (lf 1368199)) (node (lf 64325255864357) (lf 7527082316872943042590) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 123159530176596) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194609) (lf 9002839851673342902292) (lf 7584194609) (lf 7584194609))) (node (node (lf 1140973581) (lf 1135001675037114412) (lf 1140973581) (lf 1140973581)) (node (lf 2056371) (lf 8855355984270085161004) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672121417788) (lf 7969741127546529169444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14765490324) (lf 13422362691) (lf 14765490324) (lf 14765490324)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1153059506470518852) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8781713119864653971494) (lf 3359007) (lf 3359007))) (node (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 116561118134336) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 6051207674188580175886) (lf 16175145161) (lf 16175145161)) (node (lf 3342673) (lf 7969885260326791331908) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 1134986279256612880) (lf 1138699) (lf 1138699)) (node (lf 65424767508531) (lf 900806792127774750) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254295) (lf 137999849668635) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275))) (node (node (lf 945853788350218387) (lf 864790088998453300) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130533259848810532) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388927) (lf 7969822192339821985828) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509813777) (lf 1135019269370642508) (lf 6509813777) (lf 6509813777)) (node (lf 47833655336967) (lf 117659824472116) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 1130534363923857512) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 1098986069003108400) (lf 3391789) (lf 3391789))) (node (node (lf 1062952877763674252) (lf 810727102998806544) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 9298077857433082495048) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 747675606690611214) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 9076843027138708570180) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3342691) (lf 8781623065464292442182) (lf 548871)) (node (lf 61026184060971) (lf 7527091316375616405520) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231057) (lf 13422411848) (lf 5302231057) (lf 5302231057)) (node (lf 139104396091621) (lf 1044913185855242254) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 774706001822973982) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 8265060166213724373022) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511405016791359471638) (lf 1130504670935449612) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329169461) (lf 7969732112650693017622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 98961281540148) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 7527091332868290822190) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 137999849750566) (lf 1810645) (lf 1810645)) (node (lf 9408965512754617893054) (lf 8560172045895129923620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 123151745400899) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 7527136373262611120182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1130537662727225452) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 1098987168514752560) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 9003056061838852423768) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 109960827043856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644405983100600336) (lf 1144026463994495052) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129856700463) (lf 9076689875064563744782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112711552868493) (lf 1008895937332641822) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 7895990184446622285868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130511268139532302) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 8781478923887937257494) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532423) (lf 1144014371850010678) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 8855337970971087274030) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 138004279394352) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904033) (lf 8781695104366632828964) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1008906378532208694) (lf 5973286981) (lf 5973286981)) (node (lf 7449927719) (lf 6789140486433576091660) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 1108016358136594480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 9076897092324469669996) (lf 13221666949)) (node (lf 3691421747) (lf 138548129792016) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 14227767374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 8560027921910960783380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365063) (lf 918828892922937388) (lf 87420906365063) (lf 87420906365063)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 123159866687700) (lf 1130531059751780372) (lf 123159866687700) (lf 123159866687700)) (node (lf 1040507) (lf 9445705825730765193238) (lf 1040507) (lf 1040507))) (node (node (lf 5973155861) (lf 1135012667535679552) (lf 5973155861) (lf 5973155861)) (node (lf 140750441922748) (lf 9371909855430677545006) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589652184) (lf 891820483057057819) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 1515687) (lf 1135039055815114819) (lf 1515687) (lf 1515687)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 7969885229540465754124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211591) (lf 8560262128882793775160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 79170072240144) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 7527091324072197799966) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 9372026971011221946454) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 9076680871163843870740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 139277) (lf 864786796906020910) (lf 139277) (lf 139277)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 882795691481890852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572064459407374) (lf 954875276826345539) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 109963242962996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1130534361642156102) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 891813885987192880) (lf 3195173) (lf 3195173))) (node (node (lf 59926672416805) (lf 86871082516496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 9371909865326282195008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 738668407435853838) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 9076689904751377694788) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 8707908146763358076998) (lf 1204357)) (node (lf 61026184060943) (lf 100065222246416) (lf 61026184060943) (lf 61026184060943)) (node (lf 7584096335) (lf 117661166649416) (lf 7584096335) (lf 7584096335)) (node (lf 139104396091565) (lf 1152999578522746894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 878301993499017246) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 10603839518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 1130531059214909452) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 7969741119849947774998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670933) (lf 12080930868) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 8855256906177794457646) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 8560181053094384680996) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1400995) (lf 639043) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 105565330604086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 1130537662861443182) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 1062968266563715120) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 9076861052532334362712) (lf 4630618117)) (node (lf 62125695688749) (lf 9298077826646756917264) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473472743178256) (lf 8265105227498765598796) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 69826438094895) (lf 9445705821332718682126) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13758734477) (lf 10603749406) (lf 13758734477) (lf 13758734477)) (node (lf 3825655861) (lf 7084360466799689891884) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 1130533258372415502) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 7305793441184017317910) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 918841539252813888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9371810785588483047582) (lf 9298077843139431333934) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621446814) (lf 138005219033136) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224686273) (lf 8781713118765142343716) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10847144907794593103878) (lf 1080987068958376032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 117659958689846) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 828739301008605196) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 1153056753127964720) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 878288798419763216) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1144031961552699470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 9445480644649884631060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6420178585566483398790) (lf 963864889196724268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548467) (lf 8265042159511796252716) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1153059503249293332) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 9076870023447705403414) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 1144021520621748288) (lf 221195) (lf 221195)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1130522266879852612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424519) (lf 9076689888258703278118) (lf 3424519) (lf 3424519))) (node (node (lf 1908921) (lf 16912449603) (lf 1908921) (lf 1908921)) (node (lf 7315497029) (lf 954868679756595264) (lf 7315497029) (lf 7315497029)) (node (lf 1621357445551800392) (lf 8560262104693537964044) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3391821) (lf 9076843020541638803512) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490069639) (lf 1008885487811190800) (lf 13490069639) (lf 13490069639)) (node (lf 6936804533563976614036) (lf 7527136360068471586846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 138553498501216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 9076689878363098628116) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731948684) (lf 1080959579020197934) (lf 9731948684) (lf 9731948684)) (node (lf 8389107757) (lf 123156845821996) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1062939679261065252) (lf 2089087) (lf 2089087))) (node (node (lf 122056462221454) (lf 1080976071694614604) (lf 122056462221454) (lf 122056462221454)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130531064315183192) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1107986671322202160) (lf 3326245) (lf 3326245))) (node (node (lf 90673421238059478307651596) (lf 783705505234534416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 9371954901322555981888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 7969732108252646506510) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 8781623064364780814404) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 9445777909713082318918) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 7822284257551779889168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583932489) (lf 123158724870216) (lf 7583932489) (lf 7583932489)) (node (lf 9298240007368016167084) (lf 9076626824669780443150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112709673787531) (lf 918823944785068062) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 123155906297886) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1153059502712422412) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 891795194289455126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838725143) (lf 1144013272338382900) (lf 5838725143) (lf 5838725143)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 1130537658029604902) (lf 6376054863) (lf 6376054863)) (node (lf 70926889525345) (lf 9076689887159191650340) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10773348923200854310916) (lf 139646433083459) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 109963377180726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1153059509691744372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 1062977062656868400) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3441021) (lf 8781713156148537688168) (lf 1155205)) (node (lf 35737416605713) (lf 1143993478645661712) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 123158993305676) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 9445804900524521013262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789811215) (lf 1144003926154002462) (lf 43432789811215) (lf 43432789811215)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 1153059502846640142) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 7969885235038023893014) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7896026205551422750854) (lf 963877535526600768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 70922862534705) (lf 1080959575597367342) (lf 70922862534705) (lf 70922862534705)) (node (lf 1056865) (lf 1130522266074546232) (lf 1056865) (lf 1056865)) (node (lf 1157564759124345024) (lf 972868784883105830) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 11745419399) (lf 1135030259721961539) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 9372026953419035902006) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 1098955282677366796) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 9076680890955053170744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9666409167489918418951) (lf 878297594512916496) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 16912449614) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194665) (lf 972858889278455828) (lf 7584194665) (lf 7584194665))) (node (node (lf 783713206245908614) (lf 1080971124496269356) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564843) (lf 9371846803936382615596) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 82471626866710) (lf 1827037) (lf 1827037)) (node (lf 70926889558077) (lf 747687701318516772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14832607373) (lf 109964249645128) (lf 14832607373) (lf 14832607373)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1098986069003108379) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 9076770953051996094502) (lf 3244303) (lf 3244303))) (node (node (lf 11745468587) (lf 17047249022) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 12885540928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 6051198666989325418510) (lf 15638257865) (lf 15638257865)) (node (lf 3211601) (lf 9003083065844430651448) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646725) (lf 10939924496) (lf 1646725) (lf 1646725)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 139654083887216) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753663525096) (lf 9076843000750429503508) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 1144021519413788718) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 1153011673150652452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253969) (lf 13691805772) (lf 253969) (lf 253969)) (node (lf 1630279) (lf 1080962874132250676) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130538760896692312) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 1044942872669356080) (lf 3260711) (lf 3260711))) (node (node (lf 846771849111306380) (lf 9371729694952907980816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 139650862661696) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930637) (lf 9002749776382260445198) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440987) (lf 8707908145663846449220) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3195253) (lf 9445831952908610863174) (lf 1335435)) (node (lf 131404458745999) (lf 9298023783451228373008) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583932433) (lf 139651399532616) (lf 7583932433) (lf 7583932433)) (node (lf 9298240007367613317292) (lf 8781532962685419290638) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95117487743109) (lf 107212987547678) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130493675953225742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 1107967979624464406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 138001057775664) (lf 6375989279) (lf 6375989279)) (node (lf 14167680482238421401696) (lf 8781623046772594769956) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 11611185285) (lf 14227767363) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 675616913140924428) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 1153049056546455600) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 9445831971600308535400) (lf 10000375941)) (node (lf 11216124835161333678124) (lf 123154966773776) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8929188018558074372242) (lf 138552156323916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 738671705970737172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723237347941498886) (lf 864785690951942188) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105565532897460) (lf 8264961094718503436332) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1130504671472320532) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 8560262110191096102934) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 729111) (lf 12886237248) (lf 729111) (lf 729111)) (node (lf 141300197728441) (lf 8855392014166615818286) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709958095064) (lf 1130537659237564472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 7969822193439333613606) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 16107462768) (lf 15503515783) (lf 15503515783)) (node (lf 15638143177) (lf 109964048269376) (lf 15638143177) (lf 15638143177)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 8781541992974418231352) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 864770297789153296) (lf 1630343) (lf 1630343)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 131955623329876) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657969257) (lf 9445561709443177447444) (lf 8657969257) (lf 8657969257))) (node (node (lf 3288473615) (lf 1135014320024813612) (lf 3288473615) (lf 3288473615)) (node (lf 2056363) (lf 112161729380396) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 8560036937906308562980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14765490316) (lf 13423370312) (lf 14765490316) (lf 14765490316)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 972886377069330459) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9003074048749571244070) (lf 3408159) (lf 3408159))) (node (node (lf 8633859947400709554314) (lf 7526983229984559317008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 9371900858127027437632) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 675618012652552206) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375445) (lf 8560181070686570725444) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006739467) (lf 1135014318145765392) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 7896107270340352737310) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 738672805482364950) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 900818892459933748) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 98967723868206) (lf 1548461) (lf 1548461)) (node (lf 16980386013) (lf 1130534359360454692) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 8560118002699601379364) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092319) (lf 1144026466477916236) (lf 6510092319) (lf 6510092319)) (node (lf 47834057990151) (lf 123157382692916) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 1130537662458789992) (lf 7852564549) (lf 7852564549)) (node (lf 3440941) (lf 972886377069330480) (lf 3440941) (lf 3440941))) (node (node (lf 8707709974640019669132) (lf 8264952072126085890064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 9371864833728054919240) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 7969741115451901263886) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 9003074065242245660740) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 9002983994349209714758) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 819734302253563920) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510207049) (lf 1144024264971239496) (lf 6510207049) (lf 6510207049)) (node (lf 132507057823949) (lf 1071934784022118414) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 8855355976573503766558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1130511268005314572) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798484) (lf 8560027923010472411158) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136283283) (lf 963869287243235380) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 819750794927980590) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1130504672680280102) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 8707745998485074772004) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 131952334995534) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 864791189248278582) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1108015258624950299) (lf 15638241477) (lf 15638241477)) (node (lf 3211569) (lf 1107994367903711280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3342711) (lf 9076843038133824847960) (lf 1089541)) (node (lf 1071961176664227982) (lf 9298059812248247402512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716463577138528272) (lf 7896161338824648720460) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826438324303) (lf 9445624756539425865742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988677) (lf 1008893184392585246) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 8855220876281263800364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1130512367651176462) (lf 53332287348821) (lf 53332287348821)) (node (lf 65427854778423) (lf 9002839852772854530070) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118209782210711) (lf 900827140743299136) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 109962840309806) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 138004547862576) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904001) (lf 9003056033251550101540) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 30239724199943) (lf 14362894422) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028805) (lf 12214452278) (lf 7047028805) (lf 7047028805)) (node (lf 7986798663) (lf 7231862344203410636812) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 1153052355081388080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 9445840982098098176110) (lf 13221798021)) (node (lf 7717969971) (lf 139647641436176) (lf 7717969971) (lf 7717969971)) (node (lf 51132995510293) (lf 1080981565829988430) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 8707601874500905631764) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 918841537910636588) (lf 96217938927759) (lf 96217938927759)) (node (lf 417835) (lf 900814488709169196) (lf 417835) (lf 417835)) (node (lf 119311374647496) (lf 1130533258775068692) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072827) (lf 9076843001849941131286) (lf 2072827) (lf 2072827))) (node (node (lf 729145) (lf 1135014321366990912) (lf 729145) (lf 729145)) (node (lf 140750441922744) (lf 123156980039726) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 7969876236634862157862) (lf 3449251) (lf 3449251))) (node (node (lf 1908903) (lf 1135039060579942512) (lf 1908903) (lf 1908903)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800420) (lf 8707754992490189996044) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227975) (lf 8781623057767711047736) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 107212048023568) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 8264961087021922041886) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 138552827412566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 9445615752638705991700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288473613) (lf 918829992434565166) (lf 3288473613) (lf 3288473613)) (node (lf 8389140541) (lf 116559775957036) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130537656955863062) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 891802890870849572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014031999119) (lf 1008918477656555596) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 9371846808334429126708) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 972878680487821360) (lf 3227941) (lf 3227941))) (node (node (lf 59926672416781) (lf 6420241635954756255760) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 8855446067257749012544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 6789140487533087719438) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 9445624786226239815748) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 8781695123058330501190) (lf 1335429)) (node (lf 25841409253391) (lf 9371765723749927010320) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 9298122893429356281928) (lf 6510206993) (lf 6510206993)) (node (lf 132507057627309) (lf 7305739393590442262542) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 864780749256523806) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 116558836432926) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 9076545764274534137878) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087049461892) (lf 12080144436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (node (lf 70927023743073) (lf 8707755005684329529380) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1466531) (lf 1597518) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 9371810780636921724982) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1130538762373087342) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1071975465952673840) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 9076870059731589120088) (lf 2483200005)) (node (lf 35737416622097) (lf 1008885487811280912) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 9076842997451894620174) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 13087522846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543159) (lf 7379508371979579588652) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 1130534357884059662) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 8560172038198548529174) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 105558351306816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 9371864819434403758126) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140754333728816) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 9003074047650059616292) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10847144912192639614982) (lf 15033720928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 123157516910646) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 882782497342357516) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 774708755769425936) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 15033172046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 828743699055116308) (lf 7584211049) (lf 7584211049))) (node (node (lf 711647915559436422) (lf 1008900885470511148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 1130493676490096662) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 9445804904922567524374) (lf 2072701) (lf 2072701))) (node (node (lf 12684796045) (lf 918844280247222339) (lf 12684796045) (lf 12684796045)) (node (lf 581699) (lf 139649654702126) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 9445624769733565399078) (lf 3457291) (lf 3457291))) (node (node (lf 127555698213028) (lf 16913031292) (lf 127555698213028) (lf 127555698213028)) (node (lf 5167947789) (lf 963875879145553984) (lf 5167947789) (lf 5167947789)) (node (lf 1621357445551784008) (lf 8707836057283482812428) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3457357) (lf 9445777902016500924472) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 1080953530431176720) (lf 1646727) (lf 1646727)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 139653010145376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990184) (lf 9445624759837960749076) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 9371954890327439704108) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 137999715532836) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634616894) (lf 1071946878650023972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122058542669974) (lf 1080976073842098252) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1130533263338471512) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1153022668266995760) (lf 3162407) (lf 3162407))) (node (node (lf 130303739125901) (lf 8264925050528321617936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 131954281152576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 9002983993249698086980) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8781713137456840015942) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 7896071233846752313360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167980561) (lf 131954818023496) (lf 5167980561) (lf 5167980561)) (node (lf 8855504637150434525356) (lf 7305793436785970806798) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 918821190502998046) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 131951999451166) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 972859988790083606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 5838921751) (lf 5838921751)) (node (lf 8523341855) (lf 864786791201767470) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055)) (node (lf 70926889525313) (lf 9445624768634053771300) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10773348927598900822020) (lf 139651063988302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1153059509825962102) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 1071984262045827120) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3473789) (lf 9003074085033454960744) (lf 1220741)) (node (lf 62126769446957) (lf 8265096187314162008080) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 9371954907919625748556) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 6051207677487115059220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43433863553039) (lf 1144021518340046878) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565960) (lf 1130493676355878932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365750) (lf 8560181045397803286550) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 188437) (lf 1008911880586788928) (lf 188437) (lf 188437)) (node (lf 8657575993) (lf 11677581358) (lf 8657575993) (lf 8657575993)) (node (lf 141302345490649) (lf 1130531062167699512) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564759124213952) (lf 1098969576328527910) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15503581351) (lf 1144037461594194016) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906181) (lf 900825483825446976) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 7305739392490930634764) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 9445615772429915291704) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 810727102260609040) (lf 1171591) (lf 1171591)) (node (lf 64324987412517) (lf 95668115193886) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530389) (lf 17046683726) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695729) (lf 1044916484390125588) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 918828887218683948) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 137998776008726) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658419772) (lf 6789149506826970382372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12617678988) (lf 954873077803057219) (lf 12617678988) (lf 12617678988)) (node (lf 1630403) (lf 8855256909476329340980) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 9076843010646034153510) (lf 3277077) (lf 3277077))) (node (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 1135012667535769664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 666610813397794830) (lf 16175145189) (lf 16175145189)) (node (lf 3244369) (lf 9445831945212029468728) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 9664225296) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424645268) (lf 105563719991326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 9372081028500401651824) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 9445777882225291624468) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 810743595673223214) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130522264732368932) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 7231952429390097743908) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 532511) (lf 1135019267223158860) (lf 532511) (lf 532511)) (node (lf 47834058006599) (lf 12080234548) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1153059507812696152) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 1062957271447273520) (lf 3309863) (lf 3309863))) (node (node (lf 1062952877763674276) (lf 7084360451406527102992) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302181903) (lf 9372081002112122585152) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473755) (lf 8781695121958818873412) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 9445840960107865620550) (lf 1597579)) (node (lf 855780147877691534) (lf 9371810759746200797200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583899665) (lf 963882476215320652) (lf 7583899665) (lf 7583899665)) (node (lf 1957999) (lf 7969885230639977381902) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 954849988058832926) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925158) (lf 6715398563727063498796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1130494775464869902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298262528114529304756) (lf 1153003976569258006) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114341567) (lf 7527172397661583638574) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 138001863180336) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002353) (lf 9076770951952484466724) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12148056197) (lf 14228676692) (lf 12148056197) (lf 12148056197)) (node (lf 5973286983) (lf 8855355989767643299894) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 9076473701182937939980) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1071986461069115440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 9445840978799563292776) (lf 11074117765)) (node (lf 11216124826914795126800) (lf 9298167898639304491024) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 7231862348601457147924) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044590043142) (lf 878307491996762156) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 123709622493385) (lf 1130511268542185492) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372058511608756486326) (lf 8781623039076013375510) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5973155863) (lf 12885450816) (lf 5973155863) (lf 5973155863)) (node (lf 106115624304824) (lf 116559910174766) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564942040) (lf 1107986671322202139) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 9002839861568947552294) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 16107044931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 918839882334961728) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 7969876222341210996748) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 9002902921859335503928) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 878307490117713936) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 123159664394326) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084153393) (lf 7305793440084505690132) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 139279) (lf 1144008874291871788) (lf 139279) (lf 139279)) (node (lf 1126004373065187498) (lf 963864884029276204) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 1130522263792844822) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 8781397866791225835556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120958896734348) (lf 1135017065582231619) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115943860034904130) (lf 105565196386356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130522267014070342) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 9076861025044543668262) (lf 3440927) (lf 3440927))) (node (node (lf 1417261) (lf 711647911196475408) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8265105220901695832128) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 9076473702282449567758) (lf 7449976939) (lf 7449976939)) (node (lf 3391829) (lf 8707755023276515573828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 80396297311661228071944203) (lf 1144003925214478352) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1130493675819008012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 6789140491931134230550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704687637) (lf 918833290969448500) (lf 5704687637) (lf 5704687637)) (node (lf 16980091053) (lf 9371756733043346669614) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1130537657895387172) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106302) (lf 8707691955289546227748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 532497) (lf 1144026463994478659) (lf 532497) (lf 532497)) (node (lf 98531217821735768226848834) (lf 9371954894725486215220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 1130538761970434152) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 1044943972181000240) (lf 3457325) (lf 3457325))) (node (node (lf 1062952877763625100) (lf 8855247882485865283600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231113) (lf 963880277192065096) (lf 5302231113) (lf 5302231113)) (node (lf 139104396091627) (lf 9445480641351349747726) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 9076861041537218084932) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 1106053) (lf 3211625) (lf 9076770970644182138950) (lf 1106053)) (node (lf 26941189316623) (lf 8264961079325340647440) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948873) (lf 116561655005256) (lf 7583948873) (lf 7583948873)) (node (lf 132507057823917) (lf 1098956382188994574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 878297595452440606) (lf 13624270987) (lf 13624270987)) (node (lf 93696104703966975552176150) (lf 112160789856286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 1130512367516958732) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724904574675183108148) (lf 9445471638550141501462) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925125) (lf 1008905283517022260) (lf 12147925125) (lf 12147925125)) (node (lf 4362592287) (lf 7896026214343152943150) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 1130511269750145062) (lf 1810637) (lf 1810637)) (node (lf 70927023841393) (lf 9002893903664964468772) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351843) (lf 131954482479182) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1108015258960576620) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 1153030364848504880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 9445777919608686968920) (lf 1409392645)) (node (lf 35737416622125) (lf 7822338300747308433424) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473472877428752) (lf 8855392030659290234956) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 61030076637231) (lf 8560262105793049591822) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13758472325) (lf 1080950779504255006) (lf 13758472325) (lf 13758472325)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1130531059349127182) (lf 5973401685) (lf 5973401685)) (node (lf 13798700558169410289718) (lf 9076626829067826954262) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145159) (lf 918839888039215168) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 138004682096688) (lf 14967038111) (lf 14967038111)) (node (lf 141304358772929) (lf 9076843009546522525732) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10846928735012479320070) (lf 1135024764781297750) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 8265096208204882935862) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1108019656671526960) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3244417) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 14362001486) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 9002749779680795328532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 94568939372588) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558540946620442) (lf 7822320301741961707564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687688) (lf 1130537656821645332) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 9445777883324803252246) (lf 2089211) (lf 2089211))) (node (node (lf 1261056277933637652) (lf 1144019869408149568) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 140750441906360) (lf 9371954891426951331886) (lf 140750441906360) (lf 140750441906360)) (node (lf 876647) (lf 972885277557686299) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 8560172046994641551398) (lf 3482023) (lf 3482023))) (node (node (lf 1515685) (lf 1144046257687216240) (lf 1515685) (lf 1515685)) (node (lf 1053954476615417994) (lf 9298077853035035983936) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282160193960349040712) (lf 9002902897670079692812) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293511) (lf 9002983986652628320312) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 954842291477438480) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 139652339056726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 7969885233938512265236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 401425) (lf 107214061289518) (lf 401425) (lf 401425)) (node (lf 4094074925) (lf 8265105209906579554348) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 1130538756467507222) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513899808129212) (lf 972867685371478052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218043535) (lf 1008918473160097859) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377247941) (lf 8265060178308352278580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1062950674377408560) (lf 3260709) (lf 3260709))) (node (node (lf 59926403915789) (lf 94567664025616) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 123158187999296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 7231862345302922264590) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 9003056051943247773766) (lf 1597573)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583948817) (lf 9371909869724328706120) (lf 7583948817) (lf 7583948817)) (node (lf 139104127393965) (lf 8781478919489890746382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731940491) (lf 864777994370547742) (lf 9731940491) (lf 9731940491)) (node (lf 101717107859607) (lf 117658348077086) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130534357749841932) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 9445480645749396258838) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 1130533259983028262) (lf 6510338127) (lf 6510338127)) (node (lf 70927023743041) (lf 8781541981979301953572) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1351717) (lf 138549404860494) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 900819986267308086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1153059509289091182) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 1108004263508508720) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 9445831962804215513176) (lf 4630683653)) (node (lf 62126769446959) (lf 1080943082922950672) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 117661435084876) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 9445777878926756741134) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1130538755930636302) (lf 6510288981) (lf 6510288981)) (node (lf 140204310323383) (lf 9076680872263355498518) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 107215269249088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222010417) (lf 963865983540903982) (lf 35738222010417) (lf 35738222010417)) (node (lf 8657838169) (lf 1130511270958104632) (lf 8657838169) (lf 8657838169)) (node (lf 141303419248833) (lf 9076861023945032040484) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 9371954895824997842998) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 891789696731316236) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 7969876246530466807864) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 878296495001272336) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 16107044942) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 882786895388868628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783705509597364358) (lf 1080958479508570156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056381) (lf 109962706092076) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 1130494776001740822) (lf 679963) (lf 679963)) (node (lf 70926889558125) (lf 9445831926520331796502) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14832279693) (lf 918844288233209928) (lf 14832279693) (lf 14832279693)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 8560262118987189125158) (lf 3162383) (lf 3162383))) (node (node (lf 1400875) (lf 17046986878) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 1008911876090347584) (lf 7315496973) (lf 7315496973)) (node (lf 132506789404873) (lf 9003056020057410568204) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457359) (lf 8781713129760258621496) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 1080943082922860560) (lf 1187973) (lf 1187973)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 9372081019704308629600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753663541484) (lf 9002983966861419020308) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1130504672546062372) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186097745982) (lf 1098968476816900132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122058542669966) (lf 13691543628) (lf 122058542669966) (lf 122058542669966)) (node (lf 8412670170696942895236) (lf 963869282075787316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1130534362850115672) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 891820483057057840) (lf 3211559) (lf 3211559))) (node (node (lf 130303739076749) (lf 8855220860888101011472) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 9298239982621621616704) (lf 5302214727) (lf 5302214727)) (node (lf 68726792478797) (lf 8707601871202370748430) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359067) (lf 9076770969544670511172) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 9076861042636729712710) (lf 1597575)) (node (lf 131403384971407) (lf 8265006115321614434320) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096333) (lf 9372026963314640552008) (lf 7584096333) (lf 7584096333)) (node (lf 9298240007368015970476) (lf 7969876223440722624526) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 13758472331) (lf 13758472331)) (node (lf 105015642742935) (lf 138549069316126) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 738668406630473742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 1071939182068629526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984211) (lf 918834384642531382) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1153059504457252902) (lf 6376054815) (lf 6376054815)) (node (lf 70926889394241) (lf 8560262117887677497380) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044026257412) (lf 1080980466318344259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 918834384776822838) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 6051171644292049518604) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1099005860212703280) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3539325) (lf 9076861061328427384936) (lf 1351813)) (node (lf 62125695672337) (lf 116557896908816) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 131955086458956) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 9445408587055846572052) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43433863667727) (lf 783720904101576748) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953526455) (lf 9297969755648862617644) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 1130494775867523092) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280234678) (lf 9076689879462610255894) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3825393685) (lf 1008911876090257472) (lf 3825393685) (lf 3825393685)) (node (lf 96718788228421268288241712) (lf 1135002771931119662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345474265) (lf 1130533261190987832) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564758318907584) (lf 1107976775717486630) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12282290311) (lf 1144037459110920259) (lf 12282290311) (lf 12282290311)) (node (lf 14564270277) (lf 7822320312737077985344) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 8560117989505461846028) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 7969885253729721565240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 819744752043212816) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 7084360459103108497438) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969261) (lf 1098959680723877908) (lf 8657969261) (lf 8657969261))) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (node (lf 1466539) (lf 7896125292435443646508) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1130504671606538262) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658288700) (lf 7305658340891777351716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14765162636) (lf 13423108168) (lf 14765162636) (lf 14765162636)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 9445777892120896274470) (lf 3424537) (lf 3424537))) (node (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 9445399576558056931342) (lf 15638241481) (lf 15638241481)) (node (lf 3293521) (lf 9445840952411284226104) (lf 3293521) (lf 3293521)))) (node (node (node (lf 109960827551876) (lf 13087408144) (lf 109960827551876) (lf 109960827551876)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 139654889193596) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 9076861015148939018260) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 1548469) (lf 7896017207143898185774) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045)) (node (lf 141304358887615) (lf 7305739405685070168100) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 794655) (lf 1135019264605519939) (lf 794655) (lf 794655)) (node (lf 56630687899719) (lf 8265105214304626065460) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1071964470836232240) (lf 3326247) (lf 3326247))) (node (node (lf 1062944631225090188) (lf 7527082309176361648144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731087) (lf 112163608428616) (lf 7449731087) (lf 7449731087)) (node (lf 62129722466349) (lf 9445471634152094990350) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490139) (lf 9003056050843736145988) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3162487) (lf 8707908156658962727000) (lf 1335443)) (node (lf 1071961176664260774) (lf 900799095546380304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096273) (lf 13690847308) (lf 7584096273) (lf 7584096273)) (node (lf 69826572574799) (lf 8560181040999756775438) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11611021453) (lf 963857187447791646) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 137998239137806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041811574325428) (lf 7305739397988488773654) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 900815588220796974) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 138001997414448) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 9445705833427346587684) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15369412773) (lf 1135023662652096579) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 112162400469046) (lf 7047028807) (lf 7047028807)) (node (lf 7986864231) (lf 9445408582657800060940) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 1108015258624950320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 9003083094431732973676) (lf 13221601413)) (node (lf 11216124835161333678096) (lf 9371954874934276915216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734814781461) (lf 1008922871206674510) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 7305649324896429572116) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87420906365067) (lf 900814494413422636) (lf 87420906365067) (lf 87420906365067)) (node (lf 499755) (lf 8855301941074556616748) (lf 499755) (lf 499755)) (node (lf 1008925627905638600) (lf 1130512368053829652) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056315) (lf 9002983967960930648086) (lf 2056315) (lf 2056315))) (node (node (lf 466965) (lf 13087801408) (lf 466965) (lf 466965)) (node (lf 1153027620231151800) (lf 8855401021365870575662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 1130538758749208632) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 9076626837863919976486) (lf 3219847) (lf 3219847))) (node (node (lf 12416508069) (lf 16107724912) (lf 12416508069) (lf 12416508069)) (node (lf 5302231115) (lf 7896125303430559924288) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 9076689898154307928120) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 900799095143686160) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 7084369466302363254814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 9371954913417183887446) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161841) (lf 8560172037099036901396) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473615) (lf 810743601377476654) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 1080958476085739564) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 9002758795676143108132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 112155421147203) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 900818886755680308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 9445804913718660546598) (lf 3490079) (lf 3490079))) (node (node (lf 26941055131685) (lf 8264852992934283558928) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 117660629778496) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 9445408583757311688718) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424597) (lf 8781541999571487998020) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597722763) (lf 1143993478645571600) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 7822338308443889827870) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 7231862349700968775702) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 918833285130903604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2072765) (lf 7084369475098456277038) (lf 2072765) (lf 2072765)) (node (lf 14832804045) (lf 1130538757407031332) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 7305793448880598712356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 794641) (lf 116553870327875) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 131953475846196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1153059508886437992) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 1062958370958917680) (lf 3359023) (lf 3359023))) (node (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 6510207053) (lf 1008916274136858696) (lf 6510207053) (lf 6510207053)) (node (lf 132507057873101) (lf 891790796242944014) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195235) (lf 8560262136579375169606) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p27980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc943214543829e0d4c036807300ea150c8a49140a29705fc0be8934a2930b4c16681d52256074c2a086df02b203bc0678168a2830edc0f891412285451e26f8497025e05b2897c2fb02b602540ac8023225e03bc8a2c2dd09be05b28a1c17f02fa2f9a8a0c3b703e20d4c036807305de0d140e381f503e616241ef837102b202540818023227f05fc4d64543829e0ee403680730a860d4c2819049227e0bec8668371012a16440fd513f86a6140c17d90cf219a07d22a1c4d909a60d4c16981d30dfe140c82490cd06e21534339863a8a830b34169834283e3150c2698540829f18741db83ad06a601b4039814f05de07c4169912b03a6413c19e82b720921bdc21c9137227e1c9c39780d2a27f0cf4153913e8f6721143d2c2c70f661e9289fc17302fe2a4c5a28b7b175a30cc121913f18ba10dc2938496a27f0c2c3828115083631a4395872518d631b436085150d461bbc89ec285227720fc3cbc8270f2d44e611880fd1cad44de2d986f30d6910e61a9855108720dc4281810308d11bde1a9858d06e2140c231815883e3053c17781f103ea071c19e86f706320c6c0bf80d30e5e44d60b98a92a19f16441a9904906e2433c37ac50302b1053e0f8806d00e6053c82482fb02b2056c04a86f5219e07d2899c6c720f1433e1a98591219e040c1b846f585f6056c04a815920920d4c16d912b03a6040c07983710a9a1bd2703c17302fe05f453946f59c0e1bd43214e07878e139a0a7c1f1029d380e35a86b3053212620a7c07306a6140c82483710b2215542c6854d09aa0ee403682fb03ea07f416b912b03a6053c13980f91c0e0b5c70180f8a253033c0b7508f82fe05f45eb8b5b0d062fa2701ce030575381e0e681bd1c07046c36fc17302fa29d2342d0490c2107c6039858906a607c482483708437148c29d41f1872a01cc03683b903e219942c483650c221b7c84741f18cca16241a983df03de07c40f683710c221b3436286dd0dbe380c37b8685225218ec10d8e068d0b10f42ae868500fe008c08181589c0f0d4c1b8843d0d0a1bdc31d83190e6d10c6218867c9c0741e489782dc8d0b16542d980dd01ce378c7018e091c0e15f433a85c90d0a201c40dc82b103544c603f80cc9b33037407180e71b3144be04a815901e2008a896c6f30c7144ae0c581d5004544a638f8638a24f09f40d6512586320cf2891c0150ad144862d4911f869a0dfa88ec34d00a20e0240ec8151039446e12382dca23306242db8568a22f114c883478790421e1a88ac5c7222706ac888c63f10091f5e3fc87d6a21f20a43c1510da1f61f42885c1d3043934ee69d8257198d442622488330fbf209c3ef510786a60edc882c03906dd19e62b486c90cf2139a881c3b50bb5440618283368dab0b9436a50ff86960d7a87ec34d06f943ee41487c0a1f3060c0c946d58d821b5287bc05700ed43d62d585daa1e70d2c2b883a506bd43c612b8573005a0652877c571074e1722349c6930dc943b60b68329064a034a875c52906521c02874c4ff06ca0f92347c6c70a4a1ac437f46898d1e1a242b450e785d617e436c46e78d8e0c7429087270dfe16cc17984fb0dce17841a350e58a421b1c39390e3863a1c02870c5050dcd0d1e36286e50dce19dc2c38568868b0d1c1648344a1bf010c1b5473f8032004c29380cc8e7b001439f873ca1bb179c1e3439380ca0e4a19dc0350216040c15d8339067601b4011850302b6436e097807f02d11d5e413875687270d5424a85b90725436632785970b95435e2b981928dfb0c8c37e50bf88be130a001c003000242fa86ac4ff07d1434e4148804a1a303bc09747038d8e1c0a3cdc8150f35433e1a98187008a008a866c58907b60dc2865c1d303e5432665684e6a18f1644022836c8f7b1fe43de476390561d8a862c6770d71430e2d790bca18303c416e476b81de0104134810c8e871d0c3b550bf8ae2172484883608fdb20543f6438d86aa0e3285ec355071d42de1aa90b6a177178431c50b98d8e06f42db85bb0e0542de2de838ea16b06240de50b381de04a2858c4fd208d42be08490ad8206008a855c55f0d2d42a61aa8392a14f0d542de8392a14b0bc41a150a385e60d0a3aac8150ea9428633b8694a13f13e41f248479042211a84ec6c50dcd1f3e41587b68e8f1d1c3e7477990621de23f5c7fb0fd5426e38e8bf08e8b1d143f347998fd61fec3cc50998a0e425e178815aa12b1ef43fc8768a093141c82450938a12423a37ec6c70df942463db882b100d423e17f815aa11b1784309508b8f1e209c419508983a6087a843c5ad0bb542162a6854f0c71420e2d986b4a10320e4416507f85de0cf283ec0c701de0324011507b814e056a83cc18b031a0b7283bc1d303f141d61e284e6a0e70b3410f5071a0ca0cda837c19905ea07ca836c0c902dd41ae07b816c8f1b20c43c6506986ae0d642735067885a1202832c82f0f55418e0ad815705ee0432830c5830bb5417e2c6836e8c831d8431fc8290ed9034e31f85570c810346068801101a5417642287b1866e1d263a487b0a0b71bbc82cc8410f0320643c0505797260aa45b1477f90761dfa82ac0ef0045414e2178468905f20c4417475990761d62828c8430ebf1fec3af4839907620e2827c2b9209b0bb419e47fd8a96201441487fca09720e441d87a8a09302ac823c2fb02b5) (q (ReplayFast.packedGroup 6 0x1f9e3f388270fe546ce2ce9170a363020c273512d8bc244b28d7d09102a1200e3bb854b0f4e200a1d7c065075d46b622a84e6a3570d540328495072146a62d7838f86aa016c1c748139056204a3a7c8290e9d469e887823ca31b06148c6481788b61312316c62d0eee1e9c40b43b58b0a0ed28d2c1d70439468e39191a18a4214fa8cfc331047d0ed622e83b48f3b20ec3ce82c6a33b0c743928342a2e306148b8519b822a0e028ccc43d0989464623b919087f316841fc911ea32f157c31e5191869a16a48c8827b22e5465601a8076a3270d542d783b3071d45e635391790eed11be22f84c888d711ac26a846ea30b01448c2436f86a60dba8c8d1670701463e2818156a31b06ac11f910fa21e1db28c5c5510d65462618b829b05960cf28c3c27b035945f61a9803f22f90996133845f0d35098e132826305b946168b69167224f061489351498bba17ea1d7c5af06aa0ebc8a451838aba008a8c0c1ff019d45fe1a6828105a245cc8b3d1670f8d45f61ef836ca2f70f741eb84e6a2f31e9c41247ff90561ffc2a551778c4631ca40fc829103d449e2d39126876b0d4c1da41d983b20b728bac1850b4e0a040d643b580860ed28b9c1850b5206b21dac3b506dd45c610381aaa2df1f1c8b381aaa2db0d342d28475070145ae19490ac901f203c3bb5169800e005c2c6845b06dd459e3fc8774a2cb13741f151638ada1722245c5b30d7a157c32144898916122427351618b92457e87d8804a2bb08240d5515b869615ec2208360a20b28c4520861f1489127e1aa83ad2209127624e84db093d456603390b6a2af19dc2c68568a2ab110c1b051538b1a116c883505f86a6417a8a8c281219d203e3d3880f0b890b462d2847b07010a8e2dc805b07210a8615082d10545453e01980e90a8543c60c190f0a19f0614867514d830a081c0d580b922971dc43a9c8210ea545262478390a28f001c09550cf8b3a01340d6438b86aa0e2a13ac061071d09c613a82cb04e1423e27b8dd58a3e14ea6d9c48d07150b8617282e105c62ada098c4d909a60c8c37f412d8262004c0964d9b89ee1a7e25e853a8d331a7c2a886988c37006404b90628c2f186c2a786168efb13ec394853e88af07ac41a81d590321df20b3c15701de418a0a9c53b0a421ccc0f841518b3617220a7c1d10425038e0ea814f076e0d4c036807300ea433c17886df02a2038c0b38d99029a115a071c6df22960b240b4815301ce038c6cd813b1b61054e165814d02a5115e07380dd1c0205046ea415389b6059c03f80f90045054617b82ff22961b7c16782c906a605b40b7815108ae054c03f8023015a0f5c835445786a6055c281850706e2163407380e3211e36ca0a8c35301de0544043802282a30bdc1678151021a115c27351458cee1a5a867c1d505e2433a8a0c6772273163434b50cf876e433a89ac6430cd944ce16491298a4605ba0eac3b703aa433c894912f89fa086a894c1f10e5e416e82d8173081e2a2a86dc31f0535433e27e821b0dbd4336077812aa0b705cc54a4be58d8e034a58cc2130d86416a0c9c1830052079c0c941d580e6075437c815502b6134c28191430d770c6c827816d067703bc08641d583aa0cec8a1452b80fe033a19dc31b0df107560a783b7075a0ee41a9806d00e601d40ea858907be0dc40568503003602040ac810b22860d0c19e82b70a560cec37c454380fe02b20eac1d50a851ade077807f0045150e1a1914283ab0d4c0ea86df229615042a180ad00460f5c1ee906b02b214a407880ef0e6e0b740b4866d042e033a2a1c541012e01fc37b816f09a614a437487348a831b1c362873483ab413c19e82b703aa14ac37c8541015a0d941ee8159021a03bc07891448a83006486d452b8a5615042a1810d02b2135426c849720f20b7433d82508a870d9421780ad093201fc0b781288a83136c26984df0a4e056483c82dd2166094433d849c8a57006421b80ad07ba056407780f10932137c16e41d586a60b6c0c58081004602b41eb83dd02b203bc07984e703aa14ac29386f88a5714ac0b480cf042e19b40bf8c688a572a44392852a88c31adc2ac86ba83ab103c0bf8c4c829f0edc1d683b900da01cc03a814f0a820bbc2a18b1906360cf40e382b705de0c6c1a181d517ca11820eac3530cda07d416d81d52256074c86790cca0d741ac27350cda0921bdc86650cf89a644a2866c1590dd203bc39890ad8a5205b237ac1030de92f961a9858907be07b41b8850317ca44cc8974be586a6140c0ac912f08ae040c2b3855d20f21ad48a34a9182e605fc5484461a0920d4c0aa815b08c243341b8859103f92c662a186f8837b06242dd81bc8df305fc89a45438a82053c1db806d00ea07c4397872709fa086c85891310a8605cc54c8a950c3e2a2a2a1c0dd01ce38122a0c3b7228610e4291904902fa05cc535840314d910e627e853a829f0d4c0368073029e158c2a7904905f60dc4281815b02b20254856414f876e0ee41a9806d00e601d40a785430b661be417783450a820d0c0e382b7063a07d40f986b507be02542b386770872008a37cc1f106a61b7c8a5904905f61bdc37c82d705a6075489581d32292433c26985030a1205b486680ef04e619cc0bf817d16b62c645f28bd7211e44e237cc2fb20920d4c37c8503219a0dc42c881f48df316cc1a9912f0df2) (ReplayFast.packedGroup 6 0x9dc3a080ed025d1f463e88ded1bd2378432f91e722411f4683d84290fa218fc87d91fb1e16448476d51fba3663b5c8ec91f98b36447a8d9c049236541ee84d865f1db616a48a5907b23c542e67698ee5224242e48f347d78fae20328fbc5710b8d47d62da8390a3e73bec1cf8ef6a3e337b41cf8de8a3df3c2c76b83a50b3a01241038eff03560db431f856b100a1712781d1ed2136197c70183970f823c0a8f6cee5073e3ba28f5cded074a379a8f4c59b0cbe447c8f3d10d0851452e02482070356452c05e51e58cbe194479151e3a242459c8b951e18172452c0d351cb879a43ca8abcf09028638fa881c39f072e3c0a790d1d91bd63b9c76c8e458b52081c721d103224139062c4836c9c07197c32c8f208ea311d46fa45499dca37a476b8e3f1b4e06141038049004e01ec05d87510ea61dc40d381ab04ee152409780ed0e792ed68a68de907ee3c3a1eec05707ba06240e28e0300ee03ac7209157098e46445da83f51c892ed6153813f1c76390c198865f176a38f46005157871a478a720c38d22ae39041fa81451bd539064a98145027e39040779199811e008a701c3dd038a062402b838d107601dc0758e03073e0e5c78183530f82466422e91caa33304fc7214e0380ae0e3441d8f0b074a3bfc8f084c108ba46621eec05707ba479470184c7232204fc71cd1d91c76374c71c9117a3ba16a41039102a1eb2ed40c08bfe9c07051470147f7a10a43d21eec2a7039a20a402b90f701d647948ec839d1c06131c8c883dd0c8a38f472283f50fee0cc45e6813f06ee38e4103918c9c7b1cbc1a243dd872e476441483dd1c7a391609f8dd29c7b0e5c3fb813f1c7238f42d482070f82463432c8e448fef04fc71d43dd866a0cc43fb8ced1dc63bcc2a6836d222e0f5c1ee853509cd380e41482a71c0547961c6915723c7131c8f0d191233304fc71f519181de4334097917f864244a285dc5ab2175455e0a28f089c073b9c6f5833107ea380a5afcbb503020abc5ff8b5f09fa0bdc0ad515589fa055a8a6c3f507e637c241dc83b1e120e7c78b51038f921ddc0d550e7a1ce3c241cb8f00a1cf0e8c1ce8efea1af14b426350b99dce38ec6f18ee90096194c2cd911f1dd61f0c3e087cf1dc615c401791992381426e772865f1e151fde19887f71dc541ee0af8277025941b6721839f1c7d380e77381cd1db2209c10380491e1216a48c681ab0cb21dc43ba8f190ea61f1c05d911f00f60e5c6d487c11e0120ee1d4839d1e1520c62de8390905303740738de2904f16bc1c848238b76380a410c049229910fe2ce843e8fcf16743f343f98b420fe240cc051232120560c490b890230d4c8ab480180a245fa168c34d05a11fee0c190d68ff31b0487346938d8a1a4a373c6e721c91fde2c291028feb1c9484d47f38a0e41ea36dc6c10db506460c18190832f060c0cb4195830606521aec34b06b90d8e1a5836282c705240b141af830a06ba0d3c185034d0e061a68380835706140d541a9830a06a23f8c32520d91bc636186f08ddb1b0c37646d78d821b5a1c1c34d07051b6636086d88ddf1b0c37747e3874e45523cfc7fb0f3d1e9e3fd87e28e831e9c3a047898f4e1e223e3c7f90f8d01f640c807c8f9b20643e64053904e014a3c7c8270f1d1d36418874c8e7720c439d47cb90621f2a3d0c83b0f411e4e41d87928fdf205441147d590421f52002c8290009177e40885de8a9720042a544d18fe613423d1c7f509a11e863f784d08f3f1fdc268474d8fe21342163c7a3058d1d2e3d082c68e771e7c163407d8e9a01f2029c74b00a5001639d80048e831d0400251df8abe184a8eec5a900a20fd488f51db8b6a0e2a847c4b7211d45ce028917285470d54151427586aa09d2218c6c90861064e2bc8192a243014489050dd86ae4372870c6c521c1437e1a990dea0ff0c6483f50e38d8e438a33ec6c90cf9076e0c581da8df71b1c37d46ff8d8e1bfa380c6c70e010f1e1ab83c68343061c0d0436b86a60daa1b8c35306e117ae36585ea8dcb1b1437246e38d8a1b8a370c6c50dc10e461aa839084a30634128443b86b210ea374c6c50dd10db61a9836c86d30d4c1b451ab8b7246aa347c3230d1d43ae36390eaa18f0d4c86351d9809601446f0437d8b360d348b0837ca3af191431c51cba1b20daa1b0c0bf004507f61d38360835b16740c291cb035907de0fb82cd03f947561d690bca3a7016c8545155805e45528dec05b233716d485e517d8b32472c8a84db387620d546d950d38b3646f486981508f8316248be476d830a166c1a68151100a20a43b687c1233606b28e8c523098d473e129810c8eef1e9c3bb51cd8de611828dec185069a1db43e081ad0702445613b8471025d444e01a805700ee43660778023014220ae28383c507d11f9e0c290d90412444a3dbc5b3237910fe0c282090c9e44521bfd1110b8d0d8601790ef212245521afc02f069a201c402882b10521edc3e0835f06c20e041bf8445087e144c1df84d10fce12028e5d1110b9147268af85c68c37141c30d4db38b7236ca3eec8310fb945561a5857122a9471e23a8c0aa3730d348dc51c580ce429a8e1c185041e06aa8e0c34b06c146fe2b785c8a30f06140d6516f830a16748c343f9830a0fe4107916ea37b1bcc35951bb87be18428dcc477070145760c2915ca36f117426251b589a2))) (q (q (ReplayFast.packedGroup 6 0x3bbc7768441239a3bcc102c52f022a12d2013c02700f508060248f13222e3bc203ed1b30cbe1d42013c1cd00da0e5473f80271932325c6ec8de11bc637a40c2859d0cbe0d348ec85450fce201c40288090f9e18fc87d884722e606ac890838104ee07fc100820507de0fc4868812f1ba603b41228deb076e379c015802f18121cf4222842d00fa1e8a122c277070237c41a68c97193245b42398df50b66122c86286eb0de637cc6fb856f0a5e1c6c36786d30da21e7c16385df048a1ffa013c741004e3b4c76b865f07ea012c36ec59b23fd009e024859d0b963b941fa91dd07f2009c87d8eed100a15142e491630c8a196c2b5856f0ae23bac7798eef1dc6178436e91ba9cff01b4039839507620eb473f8dd91bc237ac6f3859d0ae207f46e980ef21a209dc15a81ad021a10f40014e7f9cfe287e7698a1f1db2037c32f854510121f5429884289cff172c7738e7f1dc5172e8d9865f0b9539fe2ce80490ae243bc0fe81ad100a09dc31f91b31cf6434471d4e7d87ea47b273cc3950ade15c46f98de722a60eb46f591b91bd1172e31f85ca9c8b166c88f857122c129ee1948a698a5205ba50fc3f7215216d476e47d787ee42a42da8f22854709dc09740bb88521f5c2a2407b817601ec1518dd9038629ea151c07b038a02ec151807b14d2016441881c3143e39f2082c10501f100ae01591ca94d301644188e8100960fd4742407b817601ec53481cb1bb229ee09c8de4943f0fd450f4a798af64702534c0bb054601ec0e58a6907ea39e453c81cb1cfd29e60258e4523da3b82534c1cb21ae3bdc09c8e80943f2ff408a8113171e47bc53c407b80f6287c6f04a61a30e459c1c04a1f9bda378c32f859d0176376402682a321ce37a409a813b1ba637ac8db8de723ee201431f90fb219e04541c0483b88ba0dba03dd0e7054602ec03d4817884a171c1e4920080f71d0406e883b07ea3c2c76b88171dca16740b08da700f6208241dc0dd0e82011c50f80eb02c2205c41d816922060c6c87a483b839a29ec08a91e314c23b6c76982b70b36197c534911f0302479a3a0ce8107ea47f21eec65b1de50a8e1ee82a31bc2016441881c523e10a8e05d83dd1bb220ec15190d71dea0ed46e981cb026e3792151d1f11bda47ac02d82a323ea16748a98df51be237cc140864d0ade203c86743dd87ba07141ee80590176070c418874123e53b5616482a49c6b00e42a4c58506d90f7605d90e707ba20ec06e8e350396152473fc1391da9152671a81cb0a920fd473e45499c6a072c73e85a902723b842a4914a9cfb04e477b4e35839639f473f83b5027e38d2790c4dd0a7d1d0609c874087bb439c41d80bb0e820f748db813520d93a0e06f914a90773a0c87381cb10753a0e05d90e71e4204e4741520385e205628fdc31b02d139e602591fb1cf148062b5836c9d0b3a1473d859b0cbe47fe88f915f0a8947f673c80491d0247ee7228e7aa3df0c840b451ed84f6478a8f0c24901f1474633385da9cff3a041cb8e7e97ff2ffc8818a78a32313e41f287b989ba14ea2e6c7d50f71172e40285458b9a15142e551038a4605aa82fc46320bd439e02d838ca1af016c41350b987ea28c284dc52902e13c8677b839d1df13a0e741839d1d013c0e1e280889df733cc27347419d0a0e7c740454982c239f206cc3cd21fd02ee02b80bb001604bc13b812b02be3c843a08827006a00cc0e281cb01b215241fa8e39027e37922a4cde91b4e3b9476b80df1e0503663a081c5017601bc02b800b025e09dc7908827006a00cc06c91e31df6378206ccde91b4e03642a44f2180ae1d0441380bb0072002c873812b025e0c848e8816e9e0701ec024820723c13bd66f483971bcd1d0605d80330072009402b87410fa23bd46f68de91b2e379c2cd91cb0f9e201c8fb865f1bc53bd63e88057017600e4019874100de3bd41fa8efb943e037c06c8da09deb369c06c8a228fa3015c1c647c9a12247da3a8d11123ed1d061c683dda2063c2c1d28efe8177015c1ee838d0ea207140e58ee11daa379477b80df0b52012410383f5035639148a58771072e1d4c3ea8ef50176161403d836d1b460f241ef8efd0cb21d048c6475180ae0f741c687c900ee03ac3e88751038637941fa8ef68ea30e3440b83f5229a378c6f6865f0b361d4426384c5087a3bec8c88de7181238e277dc4c509ee378c6f6865f19361f0422983d709ce14d43398c1487af020c1eb90dc981347dc2b8802f100e1f3c8e04751839a37ac29881411c7243448c882930ea2302240bcf0b1bd23b5c772909b0b3a46cc31f88050b8e47dc2b68eff0f823c323e8c057071a01dc06b87d10386379477d8ef71dc2012c32f859b223e1f1487d87d5100a10942e391f7079215ac1b68ef48fa30e3440b8f031e4242e486b87d0a1733c8476991e304ee434486b90b89e0714c40a08bff232238e240bcf0b1bd23b5c772909b0b3a012410387d1229605ec8c647c980ae0e341ee807723e6070c06b838d01d63c0c1c691ed23e220ec3e483f51e163b5c1d291b30b3a3bfc31f8817100a3c442b785c48f930e348f691f10f920e7c0258edb0b5241ee103914b02ea46323e4cf0b1dae47bc8d9859d0092081c1e48771229646343ea874182f6109a013ced3004e478c71c827721a1009e8ec834d1bc63b4c6d081852242478c03d80270f92) (ReplayFast.packedGroup 6 0x35c8158f9f0752197c05d40479c6201f422180d72056011c29887d7102e40dc6e98bff073a1f125ffc53102c2043c5ff4dd387ea1f1240bc44301ae01f47188047205614c43eb8161021e3e7c1d4876d202e016c5ff87e787ee1f223ebcf9f072a0eb41dc9017206e1db61fa91e88ed3043c8159017093a11dc1ce8ac881b3136c29d407d9ffa110c81580d91ba203a4718807d0e8305147e846b7806215fc6f282570f7e1d0c0ca407d9ffa40ac1d1807d03863d7203ecf9f00fa118e0e5903681b33e7c018857f03c243e43b487bd01b20e8c8154443a0563e7c35b90171bb23cbc2318025007200d40198ffd1cee37441cc844303c2205a231d02b0d6e405c1ce902b0fce1adc80b8dd908c640dc79780570e8215fc3b6474188c640dc79787411ba6378c7fe80ef006239dc6f287bf0e86065412b87d68e83118c81b8f2f04a61d026f2c44323811d0602b8f9f00ee07141dc8f5d1ffa01442d48245006238c40ca87410ec1378e02b8de30ede1f0c0e28f5d00a216a48b991150701378e02b87cf1bc61db63b68ffc9bc700c48e0843d0886043473b4dd380ae1db61dc807688c73cbc02b8f9f0b82166c1d085730eda374c7e885c9039a201c40281890f9e1d8c87d90f11cee03bc1f68ffd06a6008c6f1825304b2043423190429bc706440ca81e10002374488f807f1bc30fd4718476d9f3e009401c803500663ff473b8dd1088607843b64dd38386374c7ae4dd98d6e405c3f3902b039240dc6e981c11eb9374e1d080510b36015c7cf865f048a151471888050e8343ec08b847107011ade3f3805720563e7c35b8025007200dc01a80331ffa3cbc73b8dd1088607843a081e11ba61db61d388168e830e5440b46b78fce40ac3a08e3106aa015c7cf86b71eba1db41ca83ad07663ff481b85710b3a197c2e38205100e37443e7807f0f361f8c7978e77030e41523b6c0570eda374e86190368edb3e7c1d480e714451ade02b85bd217a06241aa80571f3e0e541d683b31ffa40dc32f8545100e1f3c3f1802b1cee1adc6e847418fce40ac7cf80af21ee0e541d683b31ffa40dc2b8876d0cbe3d742a288070f9e1d8c3f18e7701de07043a04d978c9e1f223b6c3950ed932668ac9016992f00cc03b4c09a17a405a50fc5ab23a1211e0e28f5c902f15fc87c909523811f9e764813b20551f5e0e58fd08edb0eb43b647c9a33641023e2d1a9202d1e8e3b181948f3f016c8c9479b806215cc2e388070f9e1d8c87f90f9079207748a7476d9ffa38c403e8f9e8e833cbc1f6c0312382065421e91ce80fb167403e43e78f2a0a12151c3e709ae0fb208bc63f0da645cc00c82a2800b16a40288185069a18fc87d86d322e60e0403c811700091b762d4805104120fcc72146d38b5201442f2c63f0ba746040d544598ae246bc01543618b360e7c88f87c521f61f544028816856316dc85a429781de0d8486642058f9200aa06ec4592359009e414802680f7013c8dc4027804e037403d81c31bc901ee06e807b0272376203dc0dd0dba37a4013805900f60e540e281c300e601d46f68de51bc6197c1988545100e202440587cf0f0e1e6c11f81ff028a37ac1db8de70ae200ac6cb85d30b6e42d413b8297056204fc1298dd301de0534086833d040a28422e9d14d146107b60f685e508510b1e32f864d1dd908161ca843d097a0d741ff8a3a81bb037403d820507ea01d451842958aae1842102c07b0ba608143a086d3058e009c0e18cf30cbe037c02c83951dee1514198880710121f3c3c3802b047e09046d381ff0416077478785b7216a04e409f8e811c7e0a5c14a814d05ba1d462f484298102076a163c02700b201ec1d882c7076210a40e18ef88853197c06f83950662151440487870faa08fc212842904160f2c2998f1b1e323c7c03a86651481174e01386dd0386174a05ec04701791d063a08f0b07763c223a0c3b107663c5a369c6d3004d1c6e84885c28dbb471401346d380b2429c77246d1863a0d0a367c31b0685177e232810c8ba7051477b40bd82c202f22e5c3cb21e508162e583b10409172e78483ad1e01108e890910d084514be20b8a4088e713e429c444586460b721fcc4fb0dc10fc6166815a87df015c866428d851a04ba1eec04d22dd0b1e1fb90a90b6a3c6a100c5b52151009e03d839500e601d4036802707760ecc2ec85d3039608046f08ed31dae037c85c4201840237946f58de9058e04f46ec42c79bd646146fa8de3058e09dc8f1914d07ba20a452043dd8cb219846f7912d1bed0b1e6f5812f01de050c6e942018402037c103824510ee21cc4f88ef71e12455c09e8e8101de4334097802306424692100cee51dce3b841fa8e7d23c639ec13b812f01de050c71c402780f6009c1ca8ded1db63ba412282011e1509160249116840301b403a8ded0fae3ba406f8a30804f01ec1008026840b0edc77f4201872a08141008de11bc637a4026859d0cbe151440290fb1cf21db2100c04704023b4c76b865f07ea1b72100c0470b963b941fa880123ba0fe48f1820121f63bb413b8805239a0f742a2420580da0e541d883ad048a37846f18deb1bce01342ce87e70ae243bc6f8917d035a202c2da8df504ee1fb486291cd1be637dc2208204848b287c023859d0b963b9c771857121de45f40d6880510163bc413b863f0fda16e40d590c5041e)) (q (ReplayFast.packedGroup 6 0x242821c51b062a3c3a820c6210ddd02460488022a06f13741f4502b8b120dba0dbc1b70535405e19b90650db13ff627083e89fa344ec3764f9f8e4607c27aec5210e3e14f2797c2431e470ba473e86d69db713ec76d4f1f8b1a0db276cc2fb1db13c6e41c86ee81f310cc07c4edb8e523b6a78bc72903e13c3e30f86ee9e17146c05b81629e030c74177872106853bfe21784989df3027c8494b8f8c562e3a77bc7b907d13bd602a80d49db7182c84e4ec982ee0bec76d8ec89dbb18340fcc0a303f13b6e6098ed989fa37aa76bc2670d313b260b98a229cef1b0c35182431ced3a161798e449bef0c946fb4e818c561bba73fc6a318c139f684582609cf3042c0ac4e778f661bc2722c3190685390e18c82229c7f13f49014e398d461bb2718c4db08c937ce28f8df29bef03148944df58e4e0c748524df3896e14f26f8c0c504451fae3f588429bdf16e41c74ded878e139a6f5c09f02b537a618b82b32099379e0d8821c9bcb13f484b4de389fa056a6f0c57f0bc90ece1d990d69bb300c4012909522b5374e02e90549ba316a40d54d9780c2466a53cc44714f12986238827714c1361e2ce90ee9b0b0bc419e4c998ab2465a022c59100890fb62bf83ec9813149c0b74bff8cbe151241dc3ab1075124e24990a8959715cc2f24847810643723f3c1db05b91f262f481da8f8b157c2a7869a808b01141b7476988ba437a3a9c5970c9a0fcc3b444638086417a1e0c471215109162d1915c804b096401240bd80ca430a023c57f21fd00962be8194800b00140198047048a405c02d83b100ee03a471887e7008e0014122901700b600cc0128fd1076201dc0e590371f3e070c7ae80e91c6246cc3b88753040e035c05e8846848b00947e882450b36118a122c0251fa2118c7cf87c9048a016402a8f5d1c6246cc31f880514bd09160028033004a3f447cf83c100ee070c0748f5d1c620e7c12243c18f9200140238f9f072a0edc7fe8a5f078220147ae863f00a209140d58e3103fe03a42954005804a3f440238f9f1ba21f1476481c70396070c79790371eba0784014859d009a1fec3b0863f22e238c402a8acb072a0ec403a8005202d2b2e0128fd103863d747cf87c51d9201340e590370b3a071c7978dd1005207843fd87610c7e45c47188055035608248208763100e1f248cd901714bf197c1cf85c68f8b37440128fd1008e3e7c0e381cb03863cbc81b8f5d0ae607842ce85e50eca1d8c3c388070cbe03942e3823d072a0e7c10490172082123c8ed47a3809219048b8476f82c2297a3b4d1c9223d1c6e38d90fe8e7b0154074807f0da50f061d2873d1f3d0ebe02a81ad81d201da012c04707823d740d69037077600942d487c4804b0ebc01245e58052078487c43af808e0ebc797857d0afe1e8a1d7c1ad039240da012c02502723b22012c1ad206e3e7c1e08f5d008e0ebc80b8051004a38c48b8876f0ec617947fe81c91e5e1da40188e77032a00d4077825304b2043422f90428ed300bc12b81948bcb06b481b804722a60ed48218e770392096c797802d032900960d69037008e0ebc80b83bb07823d740128acb076a1da2012c05100ae3e7c03b8009004a00dc0198f2f1ba2078487c85e50ec12b2e7fe8047077603a46e882a3079a0e5c5fb435f809a09ec8c341ad9f3e0f047ae80470b3a06b480b805b0762365c3e485c5100a18fc1af804d108f3b243ebc48f21cd1f2602385710ade1e8e7fe915320850d7e2ce81ab04121f220d6c39f008e0d7c7fe9153208615bc1e08f5d00a206b413d8ec900ae434c0778769827e39da1afc3c11eba01442ce8047094636146c38571073605440d6827b1d920d7c02b90d301de39da1e0c0471f3e071481b83c1072a0ec41db90171ffa166c39ec65f08b237443b48e4500961cf23b4cf9f0cbe166c1fa873d9c621e6c3eb43c1838a40dc3b48047094636146c381c11e5e060c2b987a304b2095c8218e7722a600d422f8ffd021a00c407680ef1d9232641a5859b0736013c0a88e45100e20143e7873d21f643fc8e083c1070213c42168513089a13463ef84d08f47071481b81c11e5e15cc02c88470f4639da423c1c11e5e3e7c0e290370ae601648788763100e211c32f85c50b363022423c5950b6e171432790408ed31da40e290368ed3011c42391531ffa094c3b487d783823cba3b4c57100b202ec3b487d6908f094c02c82a72086070479782710afa071481b87690f471e8c3ebd0b7202d1e8e02c8f2f038a40dc3b49195073e166c0a88807100a1d8c87d8195000200a488f8dd101d2378205dc031073602ec0ca4769808e0e541d883b7202e3ff40a880310f46201a3a0c787233d110e123831f053d063e85e85b50cd9011e0238f2f2056071c3a0407d8632413a023c44320563e7c0c7807d008e03a46e881f7005207843eb9017073a1da41dc90370ae6197c3fd859b102f1d8c40385c68ed340ac221804700fa03a40c781f71f3e37440f087d7202e0e74298805500720d4c3b488bf15963b240a08e77052e423c889836a8faf01541d6919b21863e7c8208651206e19b41d48acc81771d8c4038150808f011c7648e3100fa40ac2988057017601240258f5d202e16f48ea40bb80ae110c06b87d701760fd41fb87c9202d02ee22180d70fae015c8158f9f017640dc8619017073a091442340bb8886) (ReplayFast.packedGroup 6 0x99c8a552a98a12452c13386e88b9f173c33652778d8a486487585290b6649da953c55b0ac218e2952c1cd0cd20d12951c24705354a860b6805d02dd4a7e17a8107014a055294ec82d107238e2295c52b02d14a6e34a826ca53317442b452978b5a1c0a94ac5ad0d694a4e00480caa5230154295528f80ae04ba946c00b025d4a2e18d904e8c8f3e347c486471f154a263648568837b073402c81bc856301641585287a0a239da0dbc121036d4a1628a9040a50702940f95067894e419a940c111050949fe60984b118b148e62819238850f04543518286a4fb048c0b5523da47a31aa40ac52906522052139c2d704e549ee35887028b870e542e152798e1e31a293bd069068d06760ce826aa1c318248704e818a323a0293ac18d24b149ce31b90eaa06f134c81b52578156495a534c329015e29a292ec0c924b9029e08380a6a4e3017c067526f82de01fc922526d98ba129c62c526b810a4912934c69504dd499e0808107004549961568baca4c713fc9205261a39205b292fc3c52489205640a805f14d149760638022a4b705b4835812e9357092c33e49a9935226ac2b452598492008a92bc50702b948de3579236a4ab06cc06482209cf3141c17b8e790fe605643f8861b24a7040401152518072474a927c15902b600ec056524d82b6056401d8542a497092c16e524986a60d541de52478aa2153435c524582da05bc02e80cea487006409751d3a3a60ef2920c36507c548fe04281daa47b1c54634523b8a520ca438152398216057291bc6ab0ad148962819224a46b18dc2ec866ca4670c8416e523183aa0892917c2f71cf1097e2f9825ea45b0bdc0ac522b83a607d2910c3192441483e1cf920e8edb037c3b64753873e1d4a05dc57f017511661cf845894bf166c52f461b8012186a8c9c58d232541061899040a437143490d52298ade47a2909c57d242546b628c91ac851b03d41465171809245c2376c51d0dd938e61878e38808f00c40234dd180a2374282ac4f320a90d06179834094f300bc53c44938b6a124a6f5c2fb1bd539e62818e789ebb13ec7ae483b808620ea168c04f05a1489e18d912897f30bcc5fc516f8a1245ba71ac3b91c6920c60338830a44b05640ad807f215d1bb618a86eca1b706c486d4e398a2a38e28c9c3690a0e464a911c1b50c6a4222644cc8909cd4886839833ea1471cac851521f8a464876397853ea43712948334de7863e379a90cc52906521bfa84dc16f14490f6e283815a87ab0ca484d42c187aa0f6c27342898b0e47aa143c28905820a1a1f6c7cf0ec60fb290bc05721a14856089811514cd484e12e8194a423094c34c520f80a21d4a906c7cf21fd0dfe1bf81aaa41700c42bf90f8a247005c89150ff8ae243fa40ec81d0d0d48262d9863ca40f168c3268205874a0812902c00701a91db61cf876ca4032b2c8ffc8170479469e10491a7048947ce018857f23e637828fec441133947ce84a90fea3e30eb46cb51ef87ea081c55044258ca20fcc21251ed83e6185a855d0ab0c2510fe028843ea25b19942d9912ca3d7178488c51e98b3217228f1c27722e547662ab8618a1930e542a248178ec61e12349c2092191181640b87fa8a03140417c86928bff17fc3028568a3ab16242c38464a3a306d42df51cf8d96179c27351cd8a06021c03f84e7059e056a8e5d0930076452a8e4c11d0246008a8e2c49d094210bc26451bb86a60d5c1f151b98c0617f42b4468b8d161a442b451ad83a202d48d641258642149c092816ca35f15642a6869aa35b08a48d2c3130c562c628cbc321024205a28c9c58d08c60dbc053c0a702b929f62ac855b0aba1a6c37a8022944b29f40ba8a24a30311741f2517d8bc60f1a8b7c2ff0dc928965128bbaa1eb0c5487a50a78a12429a8a5c50922950896171822722dd088611282d3044145be0e881eaa2cf18241f151638e46457631b915ca2c31104603515d864e1c028abc0a12125453627d85210e3e14fa8a5c2ff02b144ee050815697f313ec5fc511585e64272845c2f30e5a0d0a832c51d062a1a8c88a421383a202dc1094ec9a0ca20ca73bc3150a3a1bba1a0c31d0e420d02512ca7d1d9239dc178817302ee304c5118acf09fa37943c88df502b228945fb8c1b2116306417584f50e0e1b6441688392086300a5fcc72d2139289627e82f10bea17dc512872d17f1097e27a86d883bf077c12f511785da0d0288ac1190de243d682881629cef3b2453e90f505e213f40ac8e7721171cb484586e49cef39dc60a51138e4e468273bc2f109fa05643978e45068607c48d1853f06020c5c285851f098a042c60d8acf029230645928b931806302c5b182eb03a218ac73b50f582ee304a512c5ed0bea17dc84e8a2501422fe286ec4f9234537ce27b8df2a19f06c410f50cd859a0b2416581b1043e1bcc14e50c58e560d123d3c58f0b161ba23c8c0a12131133e04590c4889b09843c587910f3a1e9c267844ca18b074411581eaa14f0bfc84e47f989ea1fe23c7c2e3214e1eac19b82c305821dee0f582610f1e1dea853c7790f1a429a85cc0fb089542de28f853ea14f07ac1628260a11714fc0f8851f20db117c26250658fbe1132300c6070c0215a282fc3090dd93c3e28c8f0ea0ab0ba434186d69d933b2453e44818fd61202826c2b706793b6e17e8eda813713e429d40918136)))) (q (q (q (ReplayFast.packedGroup 6 0x34742ba91531a4246143268d1f0b6a349a0c2c8050f6a071c0e081c905aa0b645ff8d351a1a06146af80510dba1a844009127053a337c3ba87c7223a11c490b9351998604fc69a46dd839207044028bff1a1a1ed40c28d5f0b5201446be935103561dd43e3911d08e21b749abc5b326a91b7668686dd1af14d5636486c70d654d4e2a686b2a6a307246be81c11a1a1b2c36381ff041235e49a7c5b30c8515d636586c9030e0d4c2c88568878315d41e04185839207040e386cb09ca137c26c818706aa4d246a681851afa19e46d9856b0b16163c6b58d771af60f0622083cb06b906160e481c1038e4d246a6834b06aa343469a86cb0d920b5436382d9030e1a842d3827d053a4d2c2b4856b0b16163c6bb8d7b0cea06146bc83c1269b07fc32143c19a1a09f42d3805b03521dcc3f783c10d4d061610485dd03094d2e686827d05b60b542da821f1af20824580838507622c1c6b584790286337c90b8cc2a6930d546868d350d960b6c27286c909be0b5426c82d9030e16441d686790ad235f414e85b504fa087c6bc820916014d1e2cd859d1a114cae179932aa68b01441bf534383c643e29a0c80f23654cfe024820706fd36a60f18da8902f205c12050538b1a414a99ec57107360542421c2f102a90dfe2ce837e8ebf18ac3af8842a0fb0c940b6907d02dd4cee0b68a24a673148c18d816ca66f4cdc7f283a32011443e0288209048a443c11d5337873a0e5c7f8533581420a8a999c05500ed44762d4911c86c700c41b153319bee18f2997c2f125f5425605181f686c742541b1532d89b614f2930c31b24c14cae39686e4a0a713dc25b9052a653090c8555327846a0cda992c2f30e5643823d9c6c303a21ecc8204ec9a0aa1a0c7645321862a058a95ec709257949e638892788edb012c3b65305861a4c12740c3131d01484e01692128927019424950d380a2434a53ec54d14f9045e02e8116852f017414b4f51891e4c82799c309060a0c0c5874dfb9dce37ec71482091c013b9e7a88ee71e651b5e17586d6a64716341b8432b86560b72990c06507214c7e24784c6a63b15341c8531b89c2135c2345313830e4c4a98cc5090dd148e604282dc88630bdc91c410588660412125c24b08614c5e9338158a62b1ad42505313831607d2988c58506dd4c3e15c87349fa31a8c5ef428b9fa20a2a79dcea11f920a0479d530d85f21a2c374530b8a0a0f8a951c2f724ea09bc136818724cd092628383e2845b08b442c88e3045222e2116c22d10a2089c426422d846608b445b409d813a008a082c249020947662aa85630c311a362a691d888631a34218529b8b1219b24abc2c90e0512b64ab84ad13310f461e88ac2888b1b1c1238444a4b34c2c5ef405f80ba017c951524b85c60b9446c4f8d85ee41e492c82dc9ea3082c1038f509dcf083c7c645598ab2153434a4db1830e06346d843db81420f6a6d8c5670aaa4a6a458cdb103ce3b9a44bc2f70abe48fc9254885912e22143fc88b09ecb3d9479d82091f894c2e2528bd8a56f1b7c0bb818113b149a695b9268a61312a42578c56a487004492153078a0637aa982c5170232058a981c5650aa61a6a980d0810db14bfe12192eca11b160484652fd863a445a235c36d08d54bee281815aa52701549498076a5eb162c0d05283a5ea4ac20cdc19b250549de19486c705fe41e493b52f985260aea97bc01f025d4b0600492c0819b002400380cca5eb006400980ca9caf096412b8e56a5e74bcc8a1505d8b0e1a7282cd05d1c71084682c8210a5e74ba437c51178572445a930c52724c1495e17d92568de30c3c37852f18116424a401c20f1e7106160c28803035139f617286d88db739f436d52efa59a325a33cc5b90cf1497e26e925ea5db0744173873aa503090c15592808db70ba436d52eb8a9a162c9594255a296472c08641e98ef21cec12a81e8a5c342342f092e0a5d30bc436752e785fa0b7294cc5d525314b9600d801501954b4600c8013019d0a16155828485532f9c1548baca5134b445d641d9864a076494482dc849f1b2412782dc9e471a0c27980fd1e45413618b904c8de3145437852e3830e06240e640a9833602a40fb52e18a9a18ea855c11521554b7e18d82ef06850aa61548b7aa5bb0c0c1848baea5b70c64826527b864649ea96cc317056e0cfa86dc31b21450b5e6f382d721b51f2610b87c8a5af0adc1a2513d843e0b3419e50ab861e1a8c89e8e3885871c9493942158b0e42aa108c2150586084296ac5830d2d4b4e5d68c6d25a31a8c62e52cf86123c3a946d2cd251a02b2966c011000e02b27ebc4611fad49969328be6a5970bb48924f0383ae025c78152c98abe155c35c52c78316062410f4dab9ece3b840f38daaa263015489846f18d461bc20ecc6cb03b14b162ab86128243048408d8022a4971b24925523da47a2f9a961c2ed23394b0600380cea5574aac8b747c9810a1f2295fd2bf18d549de28490a724ee178487540a78a0e0bdc05352bf98da4af63858be6a57710dc273525385ee0676083819c92d348bc17b85070fe6186c929922c92cb25944b48022a57314543518e39094e10b408a8480a56f09ac2c7826ea56b0c8414e41b7864206da919c2472465210e42186f0a567073402c90b4a563017409452af863605ba956c5b90d6919ae2c385830cd54a5e2d59296a557) (ReplayFast.packedGroup 6 0x35e2001c18521f618fc0e381c10d960b5436382d900062ffc40387cf00a60a6c03c859d2366069407086c909be1b1c2718cd7192a337402a81d919ce07bc66d849900a21af412285b319c507be36584e509be13640c383550b7219e42ba858b0b1e336467083c119c9076666e84df09c61a8413e9185093606a466d82090402338a0d2d1b30b3a069466b8c9503b2339c13e91730352336c10483b11b2e338a0ecc6c71b66336c0288dd1223a09140ff84710916338a0d2c59d0d961b1c070c04d06be45440d582451a7234fc0ff934e80f3070416c82d5038e014c14d818521f61b243638ccf00f24d1c684804f05a20e0488f8d1508e21af42d980e0833f05b4068407980a6070466781c71a0a01e426f82d507624cea03cc13d1a15014e0e081c7030a000c5ff88070f9e014c2ca859d033e4d1a029c1c1038e0614001863f0d921b1c0298079230e09dc05c81a50b72125435e41a5a1f618fc122918704ee06ac0ff86c708c21b2c3638471070208ea05cc277030a18fc12290fb038e0b3c26c80b91a722e54698911d08e2485c0ac40b9830a18fc12290fb224e36345ca8d67223a11c490b813f199101e602981c1038e06140018bff100e1f3c87d86cb05b60b3c16a86c705b2061c03c8d090702447c23881a526ae0a7490b80b9196e15d43218d0714f24a3c0968d130042163c0ec41a59a1203861f98d108173070490b8cb71a12071c682818500062ffc403881b0f9e43ec01b8d1522da342c92180b900ea0edc683802f0056172c87f8c7f1a1e0f240f780ac81731b1405c8d070ae229e40178d13238210f42ac40b9808a454c21e8d130ade19d412d868680f307040e38d0500a606140018bff100e1f3c3a7803705aa0b640c380e1053a067c03c8cb70172341c1d687d1091e050c68540b983fa09a468540798b6a34441aa8057242e42cc8e4838502be01e403b80d7017e327410580b8833f0b6416a81c1038e038414e8355006e1b2c36484d909c6061c2ba85691a0e163c0cf8d1314f232dc90b80ef091e177a070c3550d96139426f84d9030e16e46d986790aea342c2c5858f1a0e343c1e08d1280a7014c1c98053000207040e3818500062ffc40387cf0c7e1b2c36380e100a2080c0d2820904774d3c6b141a580a206940d48277028a04fc6ae8cbf0922485a101c2db0d920b5436381ff043e06a42d982770aea1af46a284910ae247046ae843d0fc6456c65f876b1ac903860e081c7034a014c000818500062ffc4048787100e1f3c01b86cb05b60b5436381871a12012c64e820303fe087c2d985751a0e43fc1e4833123ae08fc11d80e103ba453c63f4203840634240258c9d034a015c16782d5067a0cc413c8a25124a01dc05f812084f3012c64e807501a20cc409284df05aa49bc63f80e1142a0dec50842039a12012c64e81a5059e0b5419e833104f1014e0e081c7030a000c31f8037030e014c101832f1a12012c64e432fa36601446524203834a080c0ff832f00a206a413e8d66865f080c0d282d905aa0a7402b82cf09be0cf4198813f196e42cc49f907c8407069416c82d5053a0b3c19e8331040609e602b8145027e342c65b9217216609e44928077017e472213cc4df05aa136403a84b924de059a101c0511ace09f45c541a59a620144682405385aa07040e3810f030a000c16786bf06e6151436e80af04d22e5458081a50616341463c8d1500a634444f4827904061d2c197833d17752c0616a82db043e09a45808b2513d3342c68282cf09be0b5426c89e8972b0b540e3826906aa072436586c9059e137c26c86c7030e16d431c85690b1619cc19e8b8f8a761502580c26916022c9469984df09b201d429d853101ce27b2580c269059e137c16a84d904fa35cc59289e980ea0cf429d85310662039c50b46dd8a8a07040e3818500062ffc40487870c7e0b6c16a821d0dba27a48d98caf04fa32824f4cd05193a197c06f919e8dbb06944f4454585b20b540e081c7053a0614001863f0d960b6c3638545043a1b744f491b30412204465649e98d961b1c64e820b1022344236ec1a91602327403a80df13d115160e081c7030a18fc2a281a90db915160e081c7030a000c36586c703fe151468a82091b1a20462da86428a8b07040e385450dbb341413481451a1515160e081c7030a000c10481ff05b20b5414e8057103e151403a83550d961b243638187019e490c23883850d4e15a432186750b1e362a2a2c1c1038e0b6416a829d1725000e31f82d505b2340c68d859d07ba33542a288070f9e1b7414e8d2b04fa449c8b981a90092347c64f800304d30ec43eb40038d8e34840018d1d075a47c45ca8b8f1a4d000e000803703fa000c8ad8cb9087a34a4134833a8dbb18fc68d8545100e1f3c1ee8cd521f61b2c27284df09b2061c4088d210dba347c1aa85b90cf215d42c5858f1a3a34941e08d288dbb1b1c6e89173224244740ff827708e21b72408d0fb0c7e1b1c6d984911a3e37448b9912103fe09dc36ec48b07e6349a2a2c3dd19aa1b1c0c386dd1a5615146908db30922347c8f18460830b071c0e081c90d8a061c3da8805030a348c6818d1b0b3a46fc694858f0dba34ac2a28d2122a634748508571087a470422f802f197115162ce91bf1a521b2c6c38d1d0a8a20442d993598c9a349a36ec59d237e34a42a285c90ae2)) (q (ReplayFast.packedGroup 6 0x30061cb827297ff0e5c7d7493383c6482a316c52309cd16862d0862c914324cc0ba88a084e70d541a98fd904e63d240e28bfe84e70d541a98fd904e63edc0e58bfe84e7305c1aa8c0104e63dec15383551e12068c0e680e7054e0d541a98fd90afe00c463c900906660d1442e4273854e305c322835506a63f646008f090afe00c40d1856501ae3dec0e68c7920120ccc63f87850ec606540128de104a640146e192d50142431478b8273125d31fe06b8241047e07841038dc301d2387263cc6450cce19a480190010412078c8ff9342982f0d541a98fd9072a156c2a983a50bb63ffa600c35506a63f640e48bff874a3ffa5cac3971ee12e3e177919c96ab07846e64b3b873e0e5c7f34b27872e3faa580c32502dd29e627c91ba94c349244ad462d80a20824316824492cb0e542ad85530bb509ce0108017001e00741fe840512c9066617a819904e641ba50bc32502d9285629b853520d128461948725222d27a64f48961082e261a4f4c3ff081625b24b9c97307fe26324efc84b081a226a40ec6c70a4241a240dcf8f08f63a522fdc54d0aae18522a3d1710a8e17ea408c27d041206a23fec5730b8d1f8e1788e448eeb0bac2fa84ef0db11dae17892248e9f0f348f9457d8afa09641988817032111a62338f1f08d11d2e27b853a8e8300c48e046df89f64caa36ec07b19ad1afe1fa83f31959106620c8c368d0f137c26c8b8e8cf30fdc652427983fe09e232ed15b212243ba2f7c5f30bea2b6a2dbc6cb05b60b54363863901a616dc10e45df8b6e190a2e5c1e515b5012e02583f523f116462f787fc8b1f11942c5d1611af50a4636486c70b760a4435a457589be0b5499d45458a8a188c3158c168a8b30143108c00892b4adc36f8a1702ea277a245c3f501be27aa220cd5f072e35321e0c67510390e163278049234d0e0e32f935885331b2436385bb05321af2197c6c90d8e0cba1bdc6cb0d8e190a1afc6c90d8e4ab2197c5b9091a1aca13cc6cb0d8e204211dc5b51abd080e82b8bba83df147487a41c189221aca0d3c5a900a21b2436386b314c21ad2070cb270c3e2c8a05cc4f1236901e616782d50d8a1b1c19e873280a71b243639294800707040e38003072a014c03c80e11bde02e20c2c3a9074a352a05cc0b905b20b5414d84df0d8e138c24c846081730e546d980b9008a11741cf8d31034e336a05cc2d905aa0a6c0c2839b19b2341c697827b1a3a341c16d86c905aa1b1c841821f017235420c2d34705b20b5414d8d311a3e342466d8d4507ba15c431f8805030a17120ecc45f0d290616364865d0c9e35a489b8d6281c301e40298003072a071c0e080e1030a069401b82cf05b21644022836d22a6117413792570341069e09b8cbe830b137c27184a105b20b5414d839f1aba34c46848cdb1ace09ec23c8baa81c301e4001839509be138c070849b21cd038603c80530006071c16784d9074a06140708158830b336409c8d2e81c3164441d407980060e5403c87d700060e5403c91ab00ae014c0e381c101c2076432281851a1616748cd81a6830b0b6416a829d059e0e9c6ab8d071a5e347413e818483b30e540f783a7233607620f7c2d905aa0a741ca8d0b1a4234cc6b9827d1762193c8de8d6e83b30b6c16a821f05b20a746ab8d071a5e34746a8827d0c9e082458541a79a1634846998d731ade352c13e82090ae2203c0d440e185b20b540e081c700060e5403c91ab053a0b6c2ba85b5043e069c6858d211a6635cc0708d6e834f000c1d4805281c309f405cc209161901e60298003038e070405c8395006e01e40d2804521ee124422e80e080f30e5401b82d505b201e414e9217017243dc07081a5873e0e946a240e1872a00dc16d82cf05b216441b6915304de068476e839f059e0b6413782d5053a34c468f8d091ace32fc6b2827d04b6197c5aa40b9873e0ea46ae4079a68e0e5401b86c721ee035c1cf8d311a3e34249aa85b31ac6193c104846104ee06a43a0877080a7000c0e381c103921b1c69a8d0d1a46014c6af80510b5201e4070827704fa35f405c85b31af209143ba87c708c211c41f9838281731b24363857501721af2070cd231a6a0b3c16a80e1030b0cf41988b8a81c334346af82db05aa0b6414e80e10b66087c6bc8d23041234d416782d5067a0cc458d40e18d921b1c2ba86b30173353424883991ad501e60e481c719be04e469a40538392348c0e08d0d00060e540e3805300f208241038d791b2e329a03ccd0d1a6a337c13d82d905aa0a6c1ca82db0172365c10f80788173343469a8cdf04f60b6416a829b05b6087403ccd231a6a0b3c16a807880a7014c0e481c11a1a071c69a8003072a46ac6be827d05b20b5414e8d2305b60b3c5ca821f00f30cf41988afe80a7072469181c11a1a08245ca8d788007071c0e081c905aa0b640c2863f000634d46868d2300a6337c05c8d5f00f236cc1d88d7d053a4d2c7a840b9800607240c2863f038e34d40e08d0d1a46014c66f90fb0d8e01446e89173223a09140ff8277017211c42458d7880f307240e081c70006348c9a48355030a18fc69a8d0d00a6337c36582db09ca137c16a84d9030e2e5410f8d790b4608240d4807904fa19e46be40799af235346b58d2309b2138c2c5858f1aee35ec23284410c9619b459d40538d961b1c026835f04f609142ca81a7269a) (ReplayFast.packedGroup 6 0xc648444853813e07ca425c72121c51ece38487f88d7f0c646c24685851a0b72316c3130f650d4e3168353196e26c2316c7910c5919e63e780468c5b0d4c4b989b08ac31cc41a1435589be0b5484d4353801e15842a9835504e60d4c397872d0a6e14d4316861314f223148348d611b020fcc4c386511a4918b6177827306a614d429b872d0e5e15842a9868520d217c616d8cac86a713f41a945a5801e0d5482283f320390d5e35f800f06aa19e46b141d984e6154c2b281d886a715842a982f102b20d4c1ab85a514c218422d2c2730aa6159436f826506890d5e1788e4506ae2fe42d283530be2261c4388b27080625b22f8c01d002e033c913800f21ca17c444088f3132a234c31188648be3005c00e80cf244e17c431688651096214c059888690cb003c32b8e32909702dc05a884a8c5b17c400e8017019e003c4c888e710ca226c38380b11c6517c6310861f11cd16961a987911db215842a9861517f223141abc00f21ca156c2b290a505aa0c5c834851f0d7a09bc0024353801e305c338426f923e274c35189a4801f15842ad85f106ae26c459d800f0e5e21ea007c357136213f42d2800f0e0a14fa007c35713622cec316894b09fa1694834800305b60b3c13785f10c3a0d4c332800f03ea29e444888bd125639dc84087f886a718b41ab89b109fa1694834826f0d9a09cc2a983550aca0d4c0cb8d591ad20e5c44289248c5b0d5c4d884fd0b4a41a413786cd0c5a222c385800f133a065a007c357136213f4167815b1676251400182db0be2003c00e866503ea29e4056488b86ae26c43168b3b128a05f44404885897a1a52316c175115916961ab89b11676148c13786cd12a624fc285861d02ea169445a882d06123c6a2d2c3571362148c13786cd02ea2e544258ed90c4e2212221c4f3085a03f4764426f939a0d5c4d884fd167609cc2f885610ab6154c01080170aca18b413782ff0e52147c0ac86e50c8604ac359826508be4c0c221893f0ab6159435988a102ea22d42d2888a832f065c63f495392a630244a549538e1624fa4a7cc09127d25161ab89b10ac2156c6fb8642882325144b0841112a525161ff8405129d0d5e1ab897291930764135487b8fc6190a42ec1e30af91a062b880310e350d5e1ab83530d020922427c0c516011a06313884f0be21a0442e870910f521762f88c9512f1213e42e85f10c1a17b43408c950c4e25e443d8945107a20bc27786d905d6213c20688c8928b187473b89de91b74c0473b485d8c4e17c43328681192a4ba442e88db13ae1c5c4a548db8e221c244a2485d8be21a042f6860d0cca4ba442e887b09de236c36c485d8be219949748c95105a20e442e8979910210344ca485d8c3a1444377830910b9236e17282eb117917c69538b3b254e15842a989b111b625e42f88c7892f326c41ab8353261627a246dc9b10ac2154c46d86131942184246dc35706a609244f446d185e61b42462c8c5138a236c2fb8978996f05fc43b4cafa2de117c8a5498d931a2732656c00303e932861ab83530a0e02ac1f24c9d818a29ea63ccc9518f2102c20f8864992b060449f8c0185e2467243dc991081a21ea42ec92f081a21720aec45f02b926762a985650d2e48bc34a43c187b63be41e0490f813e03aa3dec10f028d1eee17e860b0dc51a062828c008c4f0d5c1a9850701420f922f8cef922ae18522d2c021002e09dc15686a3022a04bc753457b8e56152e3059114888f0ae41a243c18c2a429a1cdc2ff02b906be17681ae86b3141c89d43498e6e4bca137c6c50a1241a20d7c247056609ba0cbd06906b206bc21e81970a7e130a0cbc471059e000c16c81af087a008400783531ab2111c665810d04da32541ac857b06aa35a43628c9d072a12ec4d889cd0d020e6c6ca85a5032e1f0c88e81c31a2d065e1a98d590006340401881830d8a15842a983490f9e1d8c3ff8047032e17c41e481dd0c3236221cdc6c70ab6159435a82b3030224fa0d7c359133a0d4c6ac80031a0215ec16786c705b2156c2b281af04a609b4168839509721d0435987bb07823652168c95b06aa35a41a98d5907360a3e0e58d7e835f243c0018d0103060d4c6ac857b06aa35a436385610ab60d2401080170aca09646a08c9d072a12e43a086b30f6a1ef46ca863f21f6169433a82d10a9633a4097828f04ee345c02881af224207fc31386431b1d32764ad83551ad20d4c1cb8d58992b000c6808021001e094c12e810d19950d661a98d5906b211948fe8d7498ff0d5c1ac8d9309cd31e6438840d130d30264e9870b139930061ab835322cd09ce27e821b115a07c4139872f02ea24fa4c6c715127d09ce4c682730ab6154c5ffc0750bb518b627d86c506ae0d643164b9582e605f4448498d937e21dc207898c967713f440e4b278ac2154c53c8a61a092184a469c8b5016223ca462c8c512da17e446948c58be617d4462427384e6298240dc81b1ef5126628f849892cb0c6c60445dd9efe3b940f38dae86670c64885427384e617741d183328bbb09cc1d183550bba0d4c0e58fad028a09ca2eec39d04e516862bc934286670d541a9839d07523f6a139c35506a609cc59d81c503962e545ff8c011e8a25942d09337066631e22d0c6451676199c3348b271fd20fcc2ee85a098f324fc1a982731676305e0e5834492cb09cc1a989651675))) (q (q (ReplayFast.packedGroup 6 0x33fc1488cea851f000c16d82cf03ea072c1478cf686bb0e9432a8577087e0f2c00186c50b8e1c6c403802f0f9e32d41ae8267087a1a6221fc6550aee00c40f1860487a3000c3628cf91aee197c018857f074a0f4421f91f7100e1f3c3b18741032a10f4908443f8b32167400282911a1d0f460078d7700061b2c36485931b060f442ca859d0ad2062468743d1800633e42bf86c523ee201c0d3c1a718310cfe0f28c7c851f078c1e58ada83f707ec1478b3f0c3e2d0a147c62b0c46318a0fdcc4b165e188462240e18a8a038458f41bd800633ec0f18d80817b02f40fd8d7e834f00c43e787630e821a0c0ca40bd817a35a426f84e3034e35d41d083d1037a0a4468b80bd1ad20cfc6c781a71aea0e840018d010ae60a3a19fc0bd1ad2069c6ba86c909be1b1c271833f1a2e208c05e8d69034e35d41d084df09c60f466ca8497238d0cfe1d080031a0215cc028833f1b2a47a48af916c867f0e841e841a7817a35a41cf81a6848b082455241a7837a09141488d17000634042b980bd1ad2069c2d98d8f051f10fc69642459b2a06f412281c3017a35a468b859b1a5a0a3c24d833f1ab1126e02b80031a0215cc8a98d932452434c40380ef0ec6126c665428f817a0e7c6b442459b2a02f46b48ce9048a345c1cf8800848b070c0de40bd837a0a3c1228def1b2a000c68085730b3202f4665849b0ec6201c2e2865f1a5902f612280bd1aea20ec2a9c54d071d126e0018d01005a1b2436281952426094c89c8d92848b09146ac8def1b2a07ec6bf85991a5a0cfe0018d0109be0b5432f874f192609e63cd909a848b35640fd83a51afd07ee0e581bc817b37bc6ca84df05aa0b6427184a3048a356405e8ce9093611e44188d17054a0a045c883a7076635fa05ec2451bde36540fd80bd1afd07ee0018d011ab215fc01881bd0d921b142cc83a70cba07f48778d931996201c13380ef0f9e0fb43a0803b087a41740fd4245848a16bc6bf83a91bde09142de85af04f2000c6808d7f0ae60cfc6ca42799b2a345c25184df05aa0b642718ce909360a9423c8281175509162518def1b2a000c68084df09c609146bf857304f247a4402863f0aa633a424d91511062345a2a9cdef1b2a09146bf80031a0215cc13c833fa3d2201431f88070ec601940de80031a0200e40e18d1700ee34b48d98acb196603a46494279848a0ea46bf42458d961b242c29123217906f66a082db09be0b5416c84e31a5a091402a805900b6015c659821d1a2e35a4674829b040e09ec0de8d95094211ec58342459a82091413c8553067e07140e0c6c905aa1b1c16c829d053616b40e0435f80061b2416786c505b20d7a2a9c0031a021b24362825304b24b546c9433f84f2091400182cf0d921b1416c833f06bf160c46492d4867f014c6ca8d4100060b3c16c826d038a345c144c27d16ad09e600181cd001e35fc16782d5067e34b436491591ad209e432f839f164a30545dd82270ce619c4567860723d509e60078d7f0006350469682cf05aa0cfc36482d90cbe0e7c60a8bbb0ce619c40d89057051209b2122c2451a2e456436484df0d8e138c13c8823092d09e66ba8d6904f215d414c91c71b2909e600781890d961b241d083991afe35642d885850ad109166ba8d41048a33a413c8d69073a206213cc2d505b2068c14d835f0346000c26f84e30936209c0e642458346000c6a08d2d059e0b5419f82d9048a1dcc3f782792356365414e85a704fa073400786cb0d92209c2d784710d4e19d46c985830ad20cc448a42799a8234b46ba81a3059e0b5419f82db1ad2154c13c8d8f043e08241ce8331162106f600186c90d8e4a540de4553834635d46a084df05aa0b64271829d092e485c0a18cca84f316cc1ce81a6848b1b2c36382791ad201446e88245224e07fc6c7934f1b2909e68d58d950b4e09f440881a904f2363a1f5c03521ed0f462d981a683f735646c480031a020b6c27282cf09b2324c0fd83eb03ce0f42208c0f320d60b240ac4357885e12dc232435383c24802195c6c50d8e1cca04ec00f01260272168c00f01324662139c00f006a46620cbd259032d09be005914684a330f43888bc483b307641e783cb1b7907666e683cd1fd1065e5eb84a717b9003e007887706a605f449f4021864a37c200ec527109d005e29086fa801f01d44ad8017136209cc03a800f0d8a2854195400f801e0d4c00e898d137d007600780750aa6005c4d8819704e6159400e84c50d2a147c010419784e60d4c29b881d0e65008627e8196803b005c4d88075001e0d4c27b881d0e6600742918887080e189c1fe896c803b13dc2a98565032e41a434b81d905b20b3c00182d104d5003e00789b1002f01d43138410801f005c1398535001e285416a82cf1bc603a40b78356802f01d40078671039607140108251002e14841958884802f003c00b801d0a7e13ec442915d21d60352010c4fd0ab6008400b8565234614fc28f85230d6604ac44385a5054209ba195c27309f614fc28f914b20da45ba128c00f00ea005c33780eb0ce2071411081ed0396222c13983530ab600842b284fd234614fc442851f0a461314359812b0a020a8417f825106550d5e1ab88869117136426f853e910f0d4c4978175113522161a9894e910314a4425487b89a64912145c243051521c628890409007382c4018fa490cb) (ReplayFast.packedGroup 6 0x33b40d3859d07060ea41d285730b8a348468e8807100a0cbc8a987630c7e34ac694921322a232e466a848f236d06f626f82d505b2348c68181bd034e0ea46cb85b51a42327c1978f5102de34ac1528cd502c20a0453341bd9a46000c67685731a0616743638c1b0b92201431f90fb037a46f468f41bd8d9201441c0917308e21a8c3db8d2a834b069422041a79a460e7c68f418599160e7c6434031806206143e0818f859e13640ad41858062063c0d381bd0072137c16a807702de003c01c81830d96139436484df05aa136436380c501d202fc1f4818502da0db445f8ad3153e2b14090854d239218ac55c864315921af43518d8c837b063c51241a7831e137c16a80572675063e0e58031034e060c16d84df05aa063c02c805b00ae01541228171043a01a40d68207037a078c2458d60837b2a844f280b3148d06b613a8ca6831f02f40e58031034e00e40c182db05aa063c0e181ad00ee09140de82791aee357c0f18579047608748f78ca684f302f40e580310306069c0c781c3035a00e403b8245037a0b6c16a85730476087413a8207154e078c1cf8d6084eb0e7c652423b81ae454c01c86cb09ca136436380e907d206141b6836b0a9a117411d87650f0e0dec0ff91d7047908ee2f281911922097463d41bd85b60b5436286c70cda087c399832d04ea06f41c180e9047509d66bb8d5f1af2078c32c910e848b34341cf8d08835b00e403b81c309be136436286c70a761cc433684d9059e056c16a80390d960b6c36380e9043a190c2a680a106d9063e0d3818305b60b540e181ad1aee34340f18659031e365c3368d79043e09120c7cd770cb2078c68682db05aa329c10e8207031e2a920d6c1c3034e00e40c184df05aa15cc0d68d0f03c619641d48d0b065e01dc68a80d70b32171457788090cda1e1c6cb824102de05d452741ad834e070c01c818305b60b540d6821d233606f6336838304d22a9459981bd03c60fdc655426989ca137c26c84e3040e1a4a0d6c2db05aa365c336821f035a0e0c11dc4e509b20fa40c28ad9154a08246c083cf191d069e0c1800309ca137c26c84e31c0633dc67c856d04763bec0d383a919ea0cbc67f81c30b3233ac2e288050c7e45441348ccc834f138c272800309be136467b823b1df633e42b68e0305b60b540e18ceb267e326c6cb81a70cda06f410f8209164508ee001839f19f215b452f880521f6012c64d8055034e0614074807f03861b4c67541a780aa000c67c84e509b209e41f48c7d079e2b0a0c2c003030a0cfc67c418583c60784646418380060b6c16781f30f8217c2018c1cb030a35340c182db059e000c0f981dd19ee15fc01881c31a1a43e43b0863f0476069c6af423ba1f60e5c8ee873d194d069e01984df05aa016c03b80e9194e426c8b883a30b4e35ac1978d7c8307072c0c28d4d030602f416784df05aa136436286c704760e5c1d18d5f1ad6016c0d38275051e0a447a8816d252603a40ad429189ca1364362868d04f20f92147cd7901ce0b3c3628ca707ee082c85e89eb07b61a3213ac66525c1069e16d82d504ea088c33281a684eb0b6c16a8d97043e16f413a423b839606146a6800319ee15fc0188183017a1b2c36484d90d8a138c11d8d6b051e18641e480470f7e1d0c0ca82530d2e163a147c1cb1ad61364271858723aa162a11dc6cb0d8a1b1c11d86450ca2184c8428d7884770b5426f933b21362894073800319ee1d3c64586c50d8e0a3c6bc914f04760f2433c87d2851f1994970884f144108ee8a783c908561094296931f1abd069e11d800305b6139416784d90d8a0a3a0c2c183017a000c16d84e5059e13643628185034e199411d828f87ca47b211dc23b0b6e09e601981ac847701542db41a7874a069c13c823a834f069c2cb83a50cbe000c1028c7d04f300cc26f82d5075e426a0d3c597074a197c36584df05aa1b143a786810ffa0f2440387632416077430c858704f215c436281a7192108ee0018cfb0e9e323a0c2c65f000633c40c281e1190a070c683800319e215cc019823b267e0ebc651423b8066341c2ce800319e215cc0d2805b00ee03a49a08ca2830b0b6c1678003030a07cc67885730cbe00cc11d8d510386341c9078d4500b601dc06b80e9070a328a11dc66517ca070c683800319e215cc16d82d503fe08746cb8d45034a4d120c2c65f0d960b6c16a86c7030a0694073823b0b6a19946cb863b0386087211dd1591aa2000c67882db05aa341c10f8209070a27941a98ca301d232120c2c2db05aa2b3433281c31aa2341c10f8209153d060e0e580bd00060b6c16781f5047633c46a781e3159e060c2a68d4d071e06920c1cd4d000633c46a781e30af2197c26c84e507c60b6c16781f50d921b14363828f034a06140c18d5500b61a5434b80e704a606443b2878704820cb42a08733096e47d4336428f801e35340018cf11a9e078c2bc865f09b213941f182db059e07d436586c915862b341e7866d190a44648a78d07267e328a0c1c00319e215e40c186c5034a06141978d570b3219d42e288d715e2164456d423b89b213941f181cb00060f44147859304760f2c1d28bf68477003c00182db059e07d436586c919ee078c1e5865915862b6446183970cda08ec2b4428f83960f4426c84e507c6000c16d82cf03ea0a3c1ae85990b3a0e941e58ac303c6)) (q (ReplayFast.packedGroup 6 0xa2e007930c84eb003c93a4273801e3e32134c00f24cd0486007812084b7003c4b44245801e39e2107c00f24b9080e007923683fb003c91241f5801e18020f9c00f239106e600791b8836b003c2ff41ad801e1a2a0d3c00f215d02460078090834b003c14b419f801e43620cac00f2255063e0078688830b003c37340bd801e0d1a03dc00f0ad1008e007802280970e7c8f3804a80f301e471483f5200501e61f983f71c39014e3948caf1e2d00c6139803106aa063c01983ae8063065405e803100a601ec2e09159034a454c0d380790c8a000c0d6819f01ae03a40c2839f1a6233cc6b281e10af9067e01c84df05aa43dc0cf41ad807201640d6866d0f8203ac03b41ad8d961b1c2ef4195817a00c403d805322b2000c16782d505b201640ca833d0a8206b48ca826b00b201dc0d880390066080c6978d3108b2320a0d6cdf71449065600785c122b2069403c81890d961b240ca82190cda16240da8568832b456416a85c1034a454c0d380790c8a0b6c11181ad0cca036c1cf80031a6233cc6b2885d1ac1064e216815189e63b2205dc03906d501ee139915904e607d403d84e309ca000c26f84d91df602ec13a81510d42083a0a8c27300f6138c00184df0d921b1c4118cfe8177000c238847508ee33fc14c8ccc80f7003c018805304e602ec13a818900061b2c36482cf09be1b1c16c84e30ae601ec2c684630ad209ac2ca85bb0b92125c403876302a22d945b08195037200b45a886a31991054600780530ae600c413982750d921b2c0c480bb00f616342b485950b92202c3f6880521f6201c3b186c500060b64167846304d61a7421e84e309be16ec24b867f03ea1b1c0a8819322da11d40008c0f181a0df425a87fb036a13bc36b8b21105a070641c8e80832734c412b8cbe82a307cc69f407b801e014c2b9803104e607d405d82750312068c00186cb0d920b3c26f86c705b2138c13681510b1215a42ca85bb0b92125c4028c0b18362d8c87d85150372070403d8b9308ea0c3c145415180060b64167803104da09d40a88d37048a360a0a8c00f0062014c2b9827303ea02ec13a818909be0b540fe81c104b6166c0a88043100e20143b190fb032601ec1478c8319ae018c077826900450a3e007818904b23244672806301de008c047807683fb000c16c82cf006209b413a8b6283eb02ec13a80530062000c27284df09b2138c67a8d330ae60a446ae8151100e1d8c8788cc108c635c40fa8025032200a464487c1051d02ee13a827300a600c40fe8d4b22b2000c67a85730d921b146ae80bb02a2094c0fa88070f9e1d8c3a0920b087a1a742c3828f9ada078c69041fd801e09d4139818900a600c426f82d505220a7c2b981fd1a5e35142cd8151100e20143b190fb21e201ec65e8cd9006a018c07780231a3a2b2c642826980fe426a0fec2691a62166c2b9815103fa201c4028cbb054a43ec36e42698ae61b2426f86c709c609a4147880723d2208c6b3428f8d6e0cac65f42698d6e37642b986c909b21b1427180bb02a2094c40387cf0e8210f41958cc704d21a742c3828e8657137c16a933b054b03bc01a83ec853f000c0a28cee85234564139428f998a32e46648599087d09d60298273075245641cf8d5c84e700c400180530b820732134c6992282119a0facd3304b235c20e0cd6504b234c20c1c18303822abc2f98ab4838317e42fa8b6883072db455b85f71701014e0c18031017a000c16782d505b20cf4029826d06be1a1a029c00f017a00c40c1805305aa0b3c19e86cb09ca1b2426c86c50d8e09a413a832b0e6a19a40e083e303e9070600780570d961b242c2803906de07142e884b703824bdc2b44269801e137c16a816d0d9202f40188053059e0cf4365832b04d216142e88569111205d447b4269817a0b5401882cf067a0cac029800f0cd2136427283e30d921b2c0fad29911f623f41fe890080a70b54167833d00060b6c27286c909b21b14363825325aa096c1398275076a071419587350382199c3348053043e07d41f18269002201a49274269801e094c12d81c5038209e4322803500061b2c36482cf09b201dc2e885d501ae15a400f810d02b612dc0748027051e335c6828d3f050209a4586428f84b233946898d91066201342d38269231909e601a805701de04bc847810c84eb0b54167833d0d0d09ce0018d1b19da0964694425b800609cc6778cfd04b632d2139cd3b04b2097465d423b8b0219a430941f3800633fc12b8cc8830700c49a882730006073401a805900ee060c6a68d231a6a0cc416a82cf067a000c67b82db09ca136411d80e9191607cc1f281e1079a2af211dcd4d1a6a137c16a82d9194e426c0b781a5074620c46b5848d091e35f414f8cdf04fe1dba0c1cd231a6a0cc416a82cf067a000c67b82d90306118c1368aab031e078c11d4273800634d497181cd00b2000c67b8257198600d403b818f04e603bc09c8cde848b09645b1423b8f8235da107c497181506f60018cec8063091411d80bd039600c40e181bd04ea000c6818ced1a4e327c1c18573041e01241bf427585aa137c99d8055000609d40748d0319da349c6408573240e483c68e8d1f007228940078055017e439c85e811d230509d603b8d031a4e00e40198d1d240e3202122c1cb0062348a11dc1cb0062348c0e18031039602f40de80031a06) (ReplayFast.packedGroup 6 0x62479c855d002a007c2b38df3025e1ae474e8fab21520a040948f868b071d2c27b8e3089cb05f40c0886889c7090c79144b98e22273a1f1c8931cee25ea1efc8cd044e23a210fc637043d0e6e0c4818b064a08721aec71f22dd0d5e006801500ed09fe363832920f109b624884c6847748ec3339218847314241cd4237846e08e4426823510d908de42c8939046e22e2094c47b1231046608c88b711c608d44754119823222e411788ce8233089c11589388197032c15c856704760c7418b855d0d6a046418d818904da04a41ab827f06ba3a4213fc28104fe3cc21abcf6b04fe3a6a094c015003e04a2136c18704760b24065818d04d609b42aa856706ae042c34a43578196179411d82c9031a061c1368319063a43141a287050bc60d5c1ef88b7046e21421efc22b046221321abc58310d9046611d83171235032e11d8317123608ec18c88ed06ae0f7c28e80cb02321b0411d830112162354121814925da1d6c3ca811105560a0c103816287bf08ec18e89ce8233032c366811904760c5c18e831b0aba15542b386b50d2e3e9c0c48f35002a007c14081291d310d5e1ab823a819708ec0658357863622a2065c23b063a032c4ea823b063a0c6447888dd03a2244c173811906ae0c7418c88f111ba08ac4e3801f02ee26d4029825486af0c7418b89230556044400f8015063604a412181490602334c3ce878b04c203ec8a540cb84760f7c1ab801f04760c5c00a831b02520c6400d80cb063a15742b386b507c605cc42b43e3831221cc05883e3045223521f1cdf91c120a046ed435784760d5c1efc31911d90d5e1ef875b06ad0f7e361814904760c5c18083e309720f7c2b385550dbe1cb434d8df312361b0c0a4824325da231c23288ca897315542b3891111ea1b7c396869b1be6240448284658c5602dc83243e387c605dc48343e3829208ec18b830112361b0c12192ed11a90f7e46c92ff12410d5e11d83170ac615542b3835707be248436f8bf90d36014c3c8861487bf14740889321016e26221abc177135904ce30e8803041608246fe41198cfe046411d82c9263219fc08c86df04760c6c45489ad02f221cc2b1855522de1e443958614823308ec46a83e323b227241f1831d062e0c6418d88a90292246c17586c10b6e159c2ae86b50cfe0c040c48015003e242c4e788ed0486074497683df0eb6171c4d683570266268408c86a3260a3a341038e9a86af13fc16a842f06ae147c16043e3863a0c5c18c831b07c626ec4e482eb1152246c0a4890b139e23b412187070a3a18b21f1c31b063a0c5c18c89c9115211944d6891b07c6273a232c5630aba1cbc321866e87c70c742e382eb0632052448588ed03a20f7e360830104861e944228e8113110b3e0bf8872847715542b385410d8e1b1426c82cf09ca413c34b88d507c60d0c3828731006219144d6823b0b6e17c41ef924112ea0ffc4c743dfa09e150436285f112221b1c4ea85550ace1a5c46a82cf06860f8c3988645047616dc3828031067a0a9c27284d909c6476487483df08ca12e415b89a7265224822f8c5410d8a413c2aa85670d2e235416783430d8e0f8c3988645047616dc4d68705006213940c4818b05d613bc2f885ed23b2199436c90e9043e20d404588ed03aa07443c881eb0bff039c43945f18a821b1482785550ace1a5c46a82cf06861b1c1f187310c8a08ec2db89ad0e0a00c427284d9248225bc1ff898884771c1401883950d8a158c0c4818719fa344c69481e103c632446c191d904760f241ef8d7b1aaa17ae2ce86808b8f1c244e743e38a820b3c1a188d5209e15542b385410d8a1a5c27284d90ac61c1439780310c2617c42e385eb13820f8c1b286590b6e34a22f8c5550ace1b1434b84df09b2360c34f85b68bd717d44dd45e585724b8a2f1c55d00ea41822e4c5230a7d171e2e389c10bee25d22e3c5f90bea25aa2dbc9c90b6e242a10ec0c5043917061d2871a8b773bf47b381e11b7116de34189988b5b0c6c17990788b4b062400a801f031a04ac95a812e8b333a0482591008b2f0b3c0ac45938a46005400d910302da0c94067459185f602b22c7c4f91ded162e2b1855520920bec3089312847308cc11c88ce8b07233c4e38985235a23aa2bfce81130915f63518284860f0c1c18488b28aeb003400d8edb21c202b214dc2c9053a124414d45698d8a0bfc83c45658aba06242b3818d05360a8419186b28ab7262430f89ba8a8b0c5c2a0c2f120f10a161218284896b17f425a870109a6137484e82cd0bd512d616482d3213a135c2f5449b84061bf21bec6ad06f9125e31b8702891b088c963820e89170c6c84544638d8213cc3a644418a460a9221fc3252251109618483051766327458543ed864a03140b443e9844e440205ec0bd0dfd0f4605f800e87070bc427e8de3070605621d7c16f254207f21c2c6ad0d5201ea1c1d339068e489a1bfc5230fe10df629286fa86f7148c894800f02d9009601286750ec2207c353435f8a42034a13fc27f04f63cda1aece9b04fa3a221aac39f084244348fc434780fe00ec007433f82de0cbe164815a865713ec29182ff02b2378c8e5912902da01fc00740bd8b6642742f080bc85b701841c642d9885a143423f42a589f214fa14fc5e301060f1a007c00f1ba50a66007876a852f003c9304291801e4c5a147c00f2545))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c2407b801a01ea011c00d004501360269174808f134c0b6401f89fa468a006c00d0196060449d401b86262c62006c1290196011c0068935003608cc434401b8316061c112839b07bd0036094800d01960e6c1f1893b044e23b200ac0dd0989003627e800d002a006c31680768037032c1f181dd046e003400a801b0bb201da00dc55d0252032c27e85230a7e0f8c0ee821f0ace1acc11b8645225e04642aa8189001a062c00a801f030e006c9718077076e0e546cd90630d2a02b41e48593025e0ad4190810d0b6e49142468665028e06347968f071e4a3b7c2bb802f022d06360f180051ff63d6c81a85a70d01051e0c481871ce2391c72485eb1cc1011e4d680470196150208bc59d0b81011e0948119008e148c27e80cb234644bc251811705920b7c17b913302da043c2f880d7060e03a48aa80fb04f2063415381470eae1eb419b893a822f04a408c84fd0316061c112815b07b605641338321022e08b413c80e92205099e8a79128822f032c0948119008e13f48d185f101ae0c1c0c58187044a0e6c0ad808b07b6115c92582a7066e1eb43ab815901f644bc25180e90f7a440a023c1290232032c29184fd0a7e1ccc13f916b05ee011c1e0860505261a2a023c5550232159c09480cb09fa148c29f873304fe0bdc34b916b14f61b1c2ae8189002a007c0c38357072a18b43378d9b087645542c885b722f60f247bc8eef1e6a011c85487b5022e3e0a08cc129019606240068015030e15a417f909322960464190832504ce429c2a286130e5207342ec866700ee11bc07489ad01960a6c2b283e285370b3c29881890b49099e08c81290ad20c9419083292296424c19c80cb0312003400d8609015a1a2425c829b25c6099c15d807501d245bc91786650992162c4d684ad059e16967738e008b170ce408c81290ad20c9434480cb07c615941efc3df12691596167822712750b3e0c088e285370ce400d9093001a046430480ad2296032c0c486690cc617648b7846f04ce03a414d813311c60604474429b9eda3e442989264845b48bc32e421f846e087c116418d89fa06240c682cf211e147c2b2829b0a751596006801f02b236c408642cf8aba159c35985a50ac904a6065893b02ea22a208cc1190ad1032e094870525d2062c0c380cb044a21cc0b988a88253155406583390ace162c34982b90d2e0adc0c58187044a07741f182cf1f5216dc4398129227d0b3e0c581870196089439782cf13591a4e06582ef262606240c392a48d170aec1e0461189ee1312183c68b06120c1c308839b10f91a2e42c8947062a0c4c446839b11c51a26291877c846708cc1f14687877607c233cc2f707b512e649d84b9135919be006801f1b36043222bc8e31172250449381d105d617e422b87f88be317c449d465d8aaa003400a856700361a54147459189fa003400d81590b22455231dc0b71461178633885e10ce518b625d8dd48c4f00dc0e6416580ba059494146198a9a0db20b2c0cf02ca48e22d0c5a103c647fa309c2ff26310cbe0b5816909a60cba005c00b000e04ba2c5c3390b150b6625282d88c1f0aac994460b8e1a21c225ac71d0969125e331908c865715a41954327864e125a2ffc70f259d16b628e9320853f0f6414f457f8e261dd20f4c2e703d115d6950925a8ac7490c946429185ee0a422adc58125d5152e186928089cb14941c286fe87a30c5c85140bd8a4a0bcc18e8721017a212a17ed0ad07a229ea0fcc2fd0c1e07e219cc4e50671150649d817d10e5139617e854a87c70f8c46a43398316063408c833887c7061c0c582250bfd04ce0998e33040e3d7a19cc6c525cd08c619382dc844b0bec4294119867224ec16483390462158c2aa82251df20f6c08c8615063e1502112c2c909ca089418f83390462158c2aa83e28a8315142a044e585920ce411885630aaa0c8c1f1cef907b618542a283c0844b150415382311df20b2411883c107b60ce42b182c90ab613942aa861511aa0b8c112910112d625ec3d492a90c4220e415d832107c5089627282e322021ea43d588390ef208942fb857f138d089697882248ab7139411885630aaa23ac284909322963be41ed808b01f60f0445b861511ca0a9c37492a90bee19fc3c788de8a8b4aa415d454184620f062ae85550a890ce61e082310aba15542a083390a8b2ffc97145418d8a15021e0c2f3078113964dd854509ca1c14386893b0da2273a2a2c4e5135a151449d85ad115115168a684fb0e0a42dc27287050d8a24ec4e7898913420bcc742855b20f223b418b80b720ca246a272c9bb0e3213944d643c18462158c2aa83c089cb1c3c8a689ce846321cc118893b0a8a035c272454b8c164c4a10fc1890316087a118c0d7003608c4395932505e614242a5924e846315142d6856902fe035c18c92e50ac6157418e863b0aaa159c47488a3135226d405882310c4238122a2c17d0a8a1cb449d426784ce0aea2a2d16f0ad20bfc06b86c50aaa159c849857512764ba42a2834506320c74955869b1be6184c4c4855b123622a44d088ed016a4192309c17311651846184830511e116b636285ac8aeb1ca42ba421f864e087a303c723243117c62f889ce80970fd402546058ac6157490c923b0e464cc2300c52302d917c638589c88bcb13e410d45c78a42171a2f1c52122c5171e39184728253) (ReplayFast.packedGroup 6 0x26dc49b89b322961c8407d916f0cfe09aa065c35d02260524029839b02ee05cc27889b310d6455c4b3405380a60fc439783f1019625644de841d0826104443a405383e2014c21e8383042910c61a8834f0d8614543d0405380a624f4218899b13a21c9c27b91a088630e0c4d183f108a210c44cd80cb08ae1b0c4ac84ab1156052408982fd09ea25c40b9844e88af3794065834b08ae272c3968bf9195e1f047f884ab1449115e4e58705195e07c2228c20307e110c61c185150a3a080c44f439b8d86145417e438387e20e6c1c184118f2225c21cdc43110e90e0e21883f10a3e032c1c1839b09fa4874437438387e2104425b84a30a3e032c27e8de524063b6429f808b01f61c14396872f07062554209899687070d2c1a8834f09e2112c3f087df0f9a20cc1e984510be60e0a228c9c30ff22342227c79110e910c6065844f08a210c44a64451889e1054204895e889f104425b899b09f20fc428f80cb089e14fc396872f12ba10744e1444f87e213e490180fb20921044251834b06a213cc22587df106613cc1f8851f019614fc382872f089e0bac36c85f51379113e468841d118110c6201895087870f0c03d44118a3e10e21f8c05312790bf61a8834d05f90f961ac80a123010f8e94b85da82a302fc0a3835880a7014c4b884f907ca2744290853b07ca274429083e300a625c427c853f0e0a45344e584a306a20d641ed80fb05920bdc4868151133604240ba823711550f961f1805312e213e41a883f1094602841ac915707b603ec4e582c905ee1c2c48681511336042422e817507ca22ac1e2821e87e3014c4b884f904360fc210ac0cb098902061c5838d0a9a001c1b64053842a26f404080531f3d020604083f182ea22aa040c5230102014c3a5435786960d4482a8683221102060408053225d0206040899b019612c44ac408193a21b0c10a8081132e229c28e834b09e20d441a781490f421f6c22580fb089213f4916914b12121a0c4e14081933613c44e886c300a60d2c1a8834f1156052428e87a10fb620b422580fb09fa02044e5870b20aa48b448640818292032c1a58351069e1ca417f916f0cfe464c2248d490fb60d5c3d04053842a26f4029801f13a1014e029808107c705f443a4081842a26f428f8ed909fa0c243be81750a7e1c1445589cb11ae04946fb82e50ff224744778837055a089c3d840538196131410a89bd061205d40be88ab010221d491780531bee3b644e588ef05c2235c385822720e21fe21efc4d108950ebe01c805b00ed0e6e209841b10bd0e0e065841312b90856065841308022542065c0cb11560e6c10a8645075e0e0c19683df0882455c39943df87be08521cdc0cb11560ebc2908d9b229a08541c1832914f64a8405f839b07c6128c4e5899b13461c5422184fd03ba24321f1c21501360f7e4c5840112e10e6e25d912e842b26f400f898b075e0f7c10a8523109e366c1c180cb06960d444e589d111de266c3858e8109e620f43ee882f20aa24341cd82f7094613f485c815887bf085434489bc878313f417d90b1046605621d7c87502fa0e0a1cdd12f1155020615682af11562434040891c85fb0bf43f2847e87070e0c49e4385906a1f341e943838196080c455437b8a4613f429f42159156032e1bd8215019621d48ab897086f708541bd87291316103c4de40cb819607c410a8729131610044de4215842a0dee06581f086bb145c0a48351069e129c2318384842b272c1c18357070627441cd80cb0e5e0cb436087050292262c1ae89bd2086085441e837b12e10e6e0ba893c870b1f9419c43838a42032c21c437b89ea0bf210ad04901361374917836524c608542c1435d8e0a05241a8834f133624f44c5872f0e4e146c4de89d108c620f482143578a3614744c943478e4e14f2065c4bb09460d1c3ee89a306f60e0c1ab89d1019605d41a5835106ba19fc22484f102e60e121abc51702ea1f740a4834b06a20d3c361874d02e613c41c286df0cfe0d5c13543859252455c42d4383897a266a1bdc4bb097a0d1c4d184a30a2e05d41bd899b02920d441a7846309e2250c4bb879102e621e21bdc51702ea1f740a4834b06a20bf4360899f1286112c1abc0fb1c7d0d1e25d83470a36145c4c043478fca128c4d1833986a20d34089847e860f149c77f42b585da446a135c44f09961142082d2bf020a1c5c3888c76820b4afc1838bf0810310c4085824705ee0ad4929826b000648cc04081b702420412183c70917e506de12382b524a606dc01142fd869e0d443a642df85f6027c83b42d185560ab45ae42cf89f61ba214dc1fd07e2022214ccb7b18b21a0c63542978a4604840b64293843201fc938429185c64c9a145c41109cd09fe1f680e084d311e423a8e9e84cf008c086809525f5096e0628220817b3a7c75384751d41003600680bc848b00342724237801a0bf2119c00d068d08b6006849a844b00341c2421f801a0dea107c00d075d080e006838283fb0034168409d801a0272007c00d001d07d6006829883e7003414b41dd801a0a420dcc00d051506d600682688243003409041ad801a096a0d3c00d04890696006820e833f0034101418f801a07f20c6c00d03e9062e00681f2831300340dc4187801a06d20c2c00d0359051e00681a6812300340484129801a069208cc00d033d045e006818e8197)) (q (ReplayFast.packedGroup 6 0x6e2109c525042513b62768a96892312448b5455d980e41545b1455580723902118c6c703a608c22a2c2fb02b115063e286128a7b179c168c087078d049e09382d11715049e168853c823f049c08f80228a7b0abc5ab453196ba2fc43418bd88a5f199491d45179d0228c2289c3ff1461107e51b8a430d0627fa20cc41f08310e2626b808883770e240dd85be8a1f006421b8dec8973025425c44f18a4e0c940b7816d023a06920cdc19b09a2066c29686f889db2a343418a5c89d72a5c3898a9489cb2a643848a9689c705dc4f044dd82ee276a268c17713c5099e2978a288337149c17d8267064a074c0b7816d018e066c0c5426789a2149c18d816d023a259413384dd0919099e18d92a105f6033c937800904ce210a26ec527063605b408e92a1253e065493790971086136413144d182fe060450c44cd8556138a108c62b04223a02265c013000e0432078c01901e21f9a260c325065512e60528022896b188c0a744b3863e433a258c55123bd12be7408c46895b13cc27a8c2489531c143f1449b89362de222bc30908ad006e310801a893f1cc4852449b8d06315a246c31b1b09120e269924c88ff17cc2fa8ad688fb0abc5bc446f97560444547404380861ffa231c46302fa28e2231ca3908c605cc547440d85ee1032231c44904062f7a0f4c82f0d8239f436a84cd03d1115e1828b428893112462e44518192063a227d0990fe61bd404b812107bd112e1b284c7263511260bf8a3888630bc418c8560881b13f46f1815900760c8414b807f22510fee8a5823321250f4e18b82b71b090e6e284857a870f1cac1c2d2ab06890da627c921e86a31c9497443398b720ce21a7c58d06d10d2e3828342867342a41c9830780c20f5216cc3f102dd0b5619186ab0e0509ae31784b484271ac419340538c460c44109404380a6010c4d742378e724bca0b8c31b0a4e0ce44b241098a4e062c0b8404380860e6c11b85030946480c25984a912b2268c0848350846f12bc4cd41c1865208da084c527085e040c084817b239a062c0118387060d05ee293842f0a0605ac0b7833f03160b548d8412383a2006a065d0990466480a021c0cb008609ac091817a82f3149c1f8816b02f20cfa091c9a307361c240bb817f02462124293831b25420d7443383d310aa06b42068860824713bc1a5834f0f22048c421808b013e02640e041238f2213bc1a5834f0246022c01d809f0383023c0f98895110617e41c287b2824703ec3c88709212e134c28181c1112a258c18d8965003a048c95080bf0369070684b82d90a06134c07d87090636259400e92a1017e06d41fd812387a6048c48188e103821f6a0bdc0cb134609ac0bd89cb06ae0d460bb88aa82f70e6c135412386960d44279844a808709ac06580430246272c4e8817b042a22aa0bdc509001a05ec49e437d8c660df21abc52712ca0c6c849914b067308cc0b64179811e062a091c0cb1345010e4d189d104d6010c0bd817910ea24f46008791137a105c4b8404384d610c445588750d9a1b041a5916b0246047453d81fd017e0fc41c1899b1316143c1ab80fb0086041c19c890d0d321a0c6a9435789de210c0aa893d05ee1c5c1ab890c886305fc1354411886e047408091e0881b0ffc431432f865e0fc606180bf00450f7e19281a502d10f4e279835686730d2c1a8834f09d60f7a14dc2fd0642140c0b4816f023613740fe829b07050bf6061919681970bf413580cb06720e6e0c0893c8673044c1cd87910672043c8fd805503ea266a1cdc10f02260e6c8fd817f10910e6e02a81f502fe219a1a6c70525d10bf617e853304d50bf6065826b02ee0d341a8850d08fe1f9441787cb02fe06041f8893d089e0d341a8850d08fe1d1441f82fd12c6225443090932296023c0a382150186465c1cd42fda126022c8e5914b05fe14241a683510a1a11fc3f287cb08e2014c1a5834f09da0f4c2f686e90dee42fc6a48d4705f90fc61a5834f07e22274457888f1092140c2778791260e425c44a8883011617e41e943f187e224c44a1885b245e13bc98388f911760ba43fc86d9125217b41ed80a102a20b2481b816e87e30fc4433879112c60fee1ff897e87e3140c84b920305e20c6c37a847110ea07f40618169232e485a1cdc97d1c72245a1c1c147231d0546061815086bb0bc418d820e8197032c135428f8242485a065c0cb087a11c4029834b069a0a3c1ae8d471a860ec4260435d81960a3c21e847100a60d341c184c106ba356a1c1c0cb051e0d341d683b71ab50d7602d931d093d0a3e27585150d860d2c1a8843105fa1f6c14741af8636011c90140cb8196014c0d788a502fe0604424888f0f220ce644a8053114a0b661ff8898835f014c0d782d9136e0604974894885b34ba48b5810f069a0d4490c86a109061fa43a390eb0c3a0ce453d80af069a0d3c286818107f624b20d7c26b02fe06040d7887f12921e444be83ff13250a3e09a844a835f13ac0c0847106960d441a6916b14f6043c16c87e50fba112c22480fb01fa19fc1ae87251086480c28381af1212105c47f41af80fe01740d7800b05720a3a1aec92d081a0ffc42d835912510ce6875861d24321a840298351069a0d3c4c1851308fa1fa43a38a6907f509ae02989ae842b45ac849914b046629ea065c1750a2e0ce41ae87e50fba032c029834b02ee) (ReplayFast.packedGroup 6 0xbbe09982ef16d605fc0bb81330c1e2a1c5148b9f026603e461d82f58ac230a2177c00d185d0b7e099835682cb4b7c0b2429b84de0cea133c6b921d618bc939921906521b1c33b867b0f760b740ed923f04cd063e08a86a320cd03e617e829b017e063c1c18147059602640fe812101f104ce2998132813f0bec04f81950d2904a617d809f025104ce0c0813284cf490c1ea42258a520ca49358a7a826705fc16f81330be2089400682ef06a2099c294816506524a8453d86c7193a02fc17a81b5108602643508273041e10a217ac52906ba0d441ff841718822dcc2b08c5085df0894006835107fe1ab216fc66f044a05dc60082de841f1f2435a41658a520ca4950916b14f61b1c179888106821f2434241338266059450c822502ee4a7c17a809f02aa070453a4165826605dc112800d05f6059423189f513b20ca42948215041e286c2b08a1282cb0bec112800d013e4c1c77c815502ca08c601a81c082cb295c5388a6f0ac229da099c225001a0c741e9904f171e0bbc18e81770d8e1a5c099852914f645ac950812f01ea08c40b246979e021aa434b4133882e04ca34bca8f260e1a5a094d16b14f6002c09481548d6b4b2491d46ad882e31122e0c09f05f645ac983800b0b811a86090916a8d2b4a7c6f5815509a604041f88694832b027c17d929f208e055417e84d902020654919422583020892233c17f14890896112846689031a8c2404225844a1a8420b8c728d431a8411285e68d43089400683d3082e1a82286c4d30a191aa618d809f1bd6210c26992a121a205b2350cbb118c238e4351860f022a20fc3a2921b07fe31049178b728d3f0314257449f862e3be424f469d9bd22bea34dc6c501e3424c8e580f1011e04841f64225844a17c234ad21702d51a4e7e88b8a895f0c840b7816909a61a52112c00d095e0894062884f07da134c34a850da42e480a257c177095e08941e9850d07fe3152286d0db0a1a0ffc629450d8d261a6c917850d0d3a045471c86a3107a20fc41787450ff2419c572469d87fe2e9234dc4cf07fe2dd42b08c428d2f2a5c546856114b912be54790db0d26319c257883d105e0ffc56e87f918911a5617e829b023607f483185fd806a055a078d093011e452c17f850906420bf40fe814703ba03c42fe85408d270c6c04f8deb1086134c957816d017e00d400744af895e2d02271c70d186d003600684e302fe1a4c00e8a288d2705dc2718a868d1717dc5f74643855a282a271c46709c608922f5d2bb04a91416296850524f21c6463942df882e2a520d9c3191b0a429417882df03661994432451385e24cbc37a81fc899f0bc4349932e801b003427285eb0d2e133a275c40b1841133e1ab800d801a119e0bf8512822f05dc0bf89e2801b17ac08b869b001a097e0bb8a54801b045c2f5825f0a12003212fc177152e17ac08b8177180213ac18e83d3209e300454a85f314ce297417484cd04be2a3441a9307265e07542678a4e822f045c23384e582fe28a226ec17f09b9119e23384e38d2e17aa233c11706af05dc54341338a5a2a4427141178bd6045c099834d02fe0ffc1ab8417145d0d5e1ff852706ba04941ab832f082e1a2a15ad14b0d8a0bc418b82b521820952099c417022e05dc54a4117822e04cc0cdc17f13e104ce2f5869702ee295408bc5eb0336436c0bf84d10bd6066c39590a3068a0c5c853916f2296424c95585fd011e1a548d781170996190c06a85330265066e2f5819b0d3a4ba20cdc177153205dc272819b08cd1a762f5817f0d3a144c34bc31b0a4e1a5a34ec17703362a640bb870508cf2a5c0bb8a4f0ff2119c416419b833617ac6f5809f260e134c421822506360cbc0b6806f067508960bb82248d37149418e869782da259408e806f07e10c4e18986c325fd1a5617890930d271bd4348c06903f9079e0f38ada8b830cec0aa426384c63612233c8391d022a2a20cc2fb08cd099e20c8266856b0c5c15a429786420a5a2b0c4a7088510961878424875f158491e43ad875a0eba2bec5710b81109608a857c86070c0c21241858e3a09ac0c2422587fe2a2a0c2c2f90c0a061426a86e30c06062411289aa8d172ec46288b73099a31022f5c1810bd519be0bb865d94d60ffc536463b80e2062a302c2f9030a1b922f8c3ff17a517ae5e983ff1789179e2f38bc307fe2f422f3c40b082e2ef22dfc52d02090fa617c86910dc50cfe0c5816c85c70b8c1f4417b8a06149c0bd8099067d0cbe2938411065e026404783f1031605aa226c6c10d060aac12180fd08990cbe2938411020e0cbc0c583f1008116e60bb8a74820f0bdc08381548517149c36290a70a12424c8e5829f051605e22dbc29f0a810e260bf8a18847328bc4f58621146501060b782d307120cfa01ec1a1008200f411c45a5839a00dc03b459393c6093e31d89f0837f00e41b84117a16a045c26541b3a446074c0df81b3219648ac25c824f031904ce09988028b23313c5a4862b18e502d605a8b35016629522c6cb4b0e262d222c5c5250de612822c1c4d322c915ee292927a8aef15442a6931488cf1bd425c442f885e119c2bb807688cf00e401a84668aef015c02d8efe8ad31c2461c42958a9a0a522b3c6710bc2190a05ac0b501622a2a2b2cbc70e122f222b0c5610e321c5c638456197da1c4c5f8450597e61c345f641b98a0a))) (q (q (ReplayFast.packedGroup 6 0x1634094413382662c4a131c05f04c609d45088afa84c7017c0cd826315f5066e02f819a84eb017c0c08b1a82a308ac25a405f82a2017c22582b3088a003416f827502cb1c840b242df893e1c4c16f449f82662da2222c44b0f221112236ca7b017e0ca4037830e85670544600844a851b14a419486c709fe0acc2ba4151888a0a34225410381f20544081928f02d1112e02f818116b9111602f817f13fd0cee19d84cb0a550d369609332851f0a3c176d29123f508960e6862725e9083e19c82012475017e02f8225013e0cbc10a8a7b017e0ca429492a1041d0ace27084ff089611b2112c05f0a520ca453d916b2542089417b81ad25a21114006812e80bf098c02f428d8f220942131c67904a1017e0c0805f069a060402f828d030216fc02fc05f071105c60b8800c80bf0bb418d852d0252119c9179049035a141c901815b02e24c2426192a108c6137c02f8461056618ac0bf8263090240b2131c75104c50ace0bf8a3080bf0c6c159805f232d12063518a0a82e3141c901817102b50be65c28125179908c6118835884eb04cc5b6420f820e06d42948329254245ac005827514f60bdc9178897041e49a2146c7050a0a0be4870828c87cf455c09443d1a2ee3152146d27704a1083e363828d041e0b721e1c24306164bb41f343878e0a49cc0824351814203aa17dc3111e15010e3128629008505ee0a8817a85530a8c86a8367078507a60f487aa85170b2c76a4261a4a24c8a038c009240901ae038806b0045091e1a88c5c831f04c43f586f080f716cc03d418580de062a01ecef9007904c628a818e807b00f4098838705f504c61e8803d055204c40c292650a023164375828b08c24a2462e84c32556129c7e4418584c20f42098c03d05520f4417d813118da0be487581850c66091a154c3d1007a0bec382871d18da09845d6832f245e317495c8c5884c31a6c17d413185f600f40988c6c813b4aec04e40f18cd608b201ecaeb01e20bec01e872b21b63004852850924061f8c8b78345060203ec33f82a718da2dec173824304c21e2c5a286c303a21e740a48a9281e303c45d641df85ce1e340ef873a807b2bac078914b23960f4401e84f1242e0fb201ec03d05522dea01ec2fb01e200f41e882152126023c8a582bb24ca45bc145849f08c242fc8d792b30bb249fc63692891f910aa65f383d10e0a03c410a82bb24ca31b45a282271a320aa21e8c48117cd03c617d83d101e11246037802281e303c4248449f80d2051a248c2ff07b62f045e783fd00ea2ee2078c2fb01e212060ba8a9288931bb441f87970a950df621682ee86a312ac60942d599320b5217dc2ff07b630cc2248c68807b0bfc28487a700790aa612982a9175a0b8c18987aa830b1c741be8184826309ac38e835102621abc17d444988023132184c30920b110c630f88da882f13ec396853e87ff074411391a487d3181c2488f9e86af17e41ab87f887ab4a743fc4357a46220d21a4c62111b50cfe38086ff193216cc90486b9090e473a18ec1a304410c3e293833e846f0d2410a823685eb0adc71e40cd819a4cca133c2670715040617b922d02020b6e0fe815a813f0cbc04f426785b616d48ac8220848f099c90c4129810a04cc2724085826606045e2817705be02141288133001a0c745438529025245ac42792a12486002c13a81b5048d083e10781da85bf0c3c16f82510266085426e42df82660c3c16f818102fe283a16fc00d061e118c128813305be14a41ae82f4861f0214128800d05be0ca429485c122d6213c9509243001604bc0e080f503020944099800d178a091e19486c705e2210c16e81db0ea21ad20cec5750a7a1ad41e3408584a21b1c099830f030205fc53d835705ee091c9198107010a283c35082b303390d5e128830f042a05fc0c08529026600342968357089227dc5078a2b0ac20d745134357861e09440068133042a03e461782f598760bd45b54107a2d60bf453d811b03fa041c1f843518e3a09ac30282b58a9a0ad2187c133030205dc1e98a6a85f71aac0cf818907d10ad6319822c84a30bec12882b50302179a15ac30f04a204cc00682df056a30bc0bf85110266138c21881332126023c284835103ba030c02b91fa856b0b7c187813302fe28a428490931df203e417e869f011e0ad40f6842903ba1502187c2510302179c0bf813304a20d5c288800d07aa0f4c20b830f08620ffc2754431940638e430781150d4620fc4fb8745245e419c51343ff8d520ffc71c840b172d0c3e2318c3117321aa41878c1d15ae3c3c840857e882f30b45ce8e390c1e0454351883f16d21d149179067184d0ffe41e882f0afe102c56a43d582ee04cc12883570a22003426e8a8107aa298c71c860f022a1a8c41f8a590e8a48bc8338a7e87ab2a24542852d093e29242bf882d1072182c2188a5086af1c342b4435196d6183c5cf42ef9c720454240425185f60bbc09987110e1205dc1a8825105bd0d46382856525d22a22128d0db04a10bbe0998c3d05de04cc0c0817706a20d5c1c38a6a86a30034099818102ee0d440bf83d521b6283c5ac80f10c1e2e0a1eac177030204cc5358a590c1e428c18b8a6286a30d4454040f18d8a3be40784357a1b62f121a8d0db177d0bbe0c0813305de30f217dc13318790bbe17d82ee868320fc3a2906685f704cc5e2928b05bd) (ReplayFast.packedGroup 6 0x130c64b83c901c61f241ca82b51ea640b47c78f1d204a3fbc2d1864f0d01056e0ad82dd09a64a820fac18f0c8d07b634a85b90c1e138a0d7c3d3001e480c0d785070ac5076e17892da801f0f4c0ed800f23f5076e007850d255d003e00786a9018a026404783f101ea1d440ed80c303ea080c26182b5259248ec0f6400f86360bc40aa815b09a64abc0b680bf0016003a0f6c51306361e4406b820305e205ec23082dd013207f404780f503da076c3a880050a9e155c8168371216a42a47f78f53200e0f2c1cb83f308450b760aa815b21a2011a123c0d7012a0c6c43d920281eb0c6c1788247255e05b407a800f05ba1364901424786360bc426984df2182480a0cac117055e02cc350817d02ea0cd40948181032a1a7c08384af032614440bf8247012d1a9e32c86510cbe40ca051c0a30546011484a43b9877200e41b7402584fa19d401286a7000220943bb9126848f02bc28c83fe801b0034123403d801a00f214cc00d05310d5600683548097003402546ab801a4b72350c00d24c91a6e006876c884700342114697801a2ea234ac00d140d1a2e00689ec8d0b0034529467b801a30ca215c00d085519be0068b088cd700345a9465d801a2e6a32ac00d170d192e0068bae8c8f003451a4629801a2e9a312c00d17ad18460068b388c1b0034573460b801a30aa303c00d17b918160068c5e8be7003454145f1801a29922f5c00d14b5179e0068a728b8300345f445bf801a2aca2ddc00d16cd16e600689fa8b4b00345bb4593801a2d6a2c6c00d16f915fe0068aba8ad300345264565801a2b8a213c00d084d108600684208a83003461f4533801a2e8a297c00d145914b60068a3c8a5700346344517801a2dc2288c00d189914160068bea89df003461a44eb801a31ba271c00d147d13760068b4689a3003457644cb801a304225ac0c7052d119e50c844f82ea278a205c17314e910163998e3f0e610f9e29081f10c2214fa035c0bf023601aa1e0c3c122d502a630680a8871316ec0f181e51b450cee27e922c85233c3c4228749052102b604180ac866745640e642f9801a1a6414c8fd484a700346094251801a2eb20cbc19704a21c543858c7284a32fb43838bf2832f31c463b870f17e1064e0068aea8303003454940b3801a2dea058c00d016602c4598417f801a2d120bdc00d25a505de2fa85f3157905c60068c588253003451d4117801a2f9a065c00d18d5025e636800d83020032042c0af07fd003604b8533001a032c271817f032e27fc04282510a0e480c07d817f02ee138c299811702e2118c0c981290c1e113c505406380c60cca065c08504a205fc00684b50b71003604b808504a6032c271825102fe045c18d800d0676497c174817b13e2138c27785330a2e20f441786d90bda498c5188405144505ee065812989c60214233411789c6045a065c0970a6616e400683890252032c265810317b213340bd8aff024a2c5a0bdd055099a20b441c8e8105f1032e2998389025216e406b800d012e02142758be302f604945ed84cd0a21025e0bf8097019614140658533143604a426583db09ba0d645f082c902f6186c01a830e819714cc29593250251025e1f380970a0a025c5f7840b17a9025e29980cb0a5613440b88463012e065c29689fd0c1e2822296c5331416183c20589f8812f0bfc96d81710196472c8a590930a5a025c147452d8a6604a2268c0cb09a114ae0658a1887cf05fc1f34511810a2e342718a0c87cf02141f380cb09c62fd2284c6c50bd5113e4f1844f146d14162718a42896b12d450c444f85e2113a280c6a314cd13fe861866c820705ec08144eb810a14cc265818114390cee18d850705e2426490187f306750f9e0428a4481e703cc08640cb8a660f9a042c0850a6604a40c0817702fe29d41188a18810b14cc04281170a6604a453d8507019645aa272c2b7219a4132271c533010902d605a8592893f16c4150448189022912116c057025505a624f8bf280c30e343e8806102d103c6191826b0e0203c411684d30c061b82270c4d302b5132e26584e1025205dc0c087910cf2295a270c129099612d400644cb89961584094847102ee06043c88a7502521e440818bcb080a01d45db410387b60b24081835889bb05dc0c08a76899704a43c8818107ce2fc225ac0c506a1129602a8350875f15342a7913482671c1c0994387870e0eba177c51505dd127e238869282e30bc40b842b5a61249b212fc5570569017e02f8af884a7094c12f444d85d2113213fd16b04fd112e22588b103ca36a2225cf1916aa3e2a222c5f90d150df6297921885bf08e4315861f13dd064e2528192832f11142258129245e094c12f92b70a5a069c16f80a70a1614a4064919708c606040cb817f143a28041be8a12889719e4094444584a601f412f441188a60b020ebc65f06a502260eb80c1078a024c04443498226278a16fc5070c360772159c4d51ff909d632382750c96193c80f4275a05219548104263a2b21692084ce2b07ea4022032c065041d029e1928411014e0694781810884bf003412f41b5836a055212fc25f04c6094212fc25f04ea1c1497e42758252098e12f8791022d097e0c08177256e19e432e40858f2202120cdc5f511b5059677a80ea826717d4175834880bf097c006c05f0302098c0cd8afb0cf204cc006825102ca)) (q (ReplayFast.packedGroup 6 0xab652082ad14310ae660c870b18350ab63878a44804b169c01242978c862862148c2ad055e19aa147c5930b821894266865484ff00f409442698d861b042754255820a1cd417c403b81fa00ea0f4c30503a207a4171421d83460872123c4010cf5080e2888645080e01d410142118d8e065c01842038036132a0fcc4ed02ea14c20fac3b121cd04ee09d814502723af209dcfc502763a8a06cc4d501b107ce815858e83db3d247a9847b1d15074e1348fbe82c711d423b8ec4816f0c4428d80b702c618ac94341c1966a187c5a641a589ae3c820cec4d70f7102160428175152905568e783c6810b29042958155010a0c841954085948214ac0aa8085176204541568a41229a37dc1968ed908e211845a48c5b18e62bbc91786c30d462dfc15d8d3d07850556295808508e20cb462d80f9245e2ec40aa8b7f18e6065c3074155a2d6002c0e08a7b017e0ca4363852309fa0d640ce40858a56021421e8471065a37dc29181a506421804894811b03a61b1c16a843b229a13f4083815509ce2dfc29e90eb0e0a158463841d3864210341958b7f032e158463a41a5810a129c5d883030a4637dc6398b49065213f476c821525422bbc638810103a213cc2268b7e810b1bac28a852b1bee02145d88591031d02162958df716923b6457786eb065a0c841959129189e065c04241798a420d1a0b4c2f71bc60cec53d823322d5053e01e80ca824716fc268860d0c1e15fa090cfa10ca63e6a07ad01d20620e8481e40e18c420f42048c69302d22f8a00dc00f1776094c00d8a7b017e148c19492a122d6024408d81d3024102465c982ad00360ca41298df70a46191407a825300d60c14117801b14f602bc60c8c030e2a0b9431191010f521dfc0a78ed9159d006e129806b03e608bc00d8c1b0e1e02445c982ad18160c2415e90aa8123094c04884fb034a047407040e390723a0460140e1a39605e2048c253001e1914399844101c5006e129806b03e60c1411781a51bee1914190811b22520384057801b180a0244569814f0f021ebc2008bfb08821c1417182af081a2d92048ced904a5006e1298321225202bc17e812500d608bc007870f03da2ff428a92850036048c42282bf158a1d24880809116bd07b63878253064244a4057806b0a3210041ff81ed024a3b6407c9157081a2b1c5688ac90ac22ab20f6ced91585069660d8c0308022fdc129806b0a4605b4180832103e6300c0d281ed02d60b4c322827f21da003c2208733015e17fc28c8211108a0ffc00d8749057e0cdc74b81f904f62ae20f9c00f177507b6129800f00d608bc5dd41af909e134c6f541a58e1e306a0adc0e3080e104c60f40e3980610045fb406b9bee01ac0f681a5166901ae03584411bee038a035cdf700d6038e0d7815a80d737dc59a84f900d61c9c6fb8b4d01c62d0431681a481c701ac6fb848b01c61c143838441166e100459540e381c610b425382ef00d6122c6fb8b4b161a158434e41a5880e2c92035c06b03da37dc0d28b2483db148c6cd41a59bee101c59a406b80d6038e6fb8b3c80d7038c03581a503da049421e8df70c8a3b6419781f3032e07d415682af15e507d679981f5161e2c141488a9c83eb07d42668afd15ea0a4454d41f5969e2cdc1488aa883e70cbc27e85230d8a455c12a8509212616dc28741ed9bee2d0c22b870f1db22a8c0f68291165d07b615682af160e103457b41a580d60694291832914f602fc187916b023a4a840e9c4fd03fa17f20d2cdf7168101ae035815b9bee2cd2035c06b0802056a035d16b14f6148c19492a108e210f46fb8407034a06bc03590d106b106be2008b28834b37dc0d284011639069626285e482b706940ad9128834b37dc1648321034a0f6c59641a58c3e063c1ed8b0282b702fc6fb8b4d1bee191430f818f165237dc2208b0d0e66472c14b4155864244a4291816d024a179403584c481eb13ec38f833f1eb9038e6fb8b1a814b14541a0905e812b003c0c040638a9a4b1202fce751d8e04dc7e6403b8556090c34186da801f003c293835d12ca0bc401d81f300fe1aec0aa403b806a00cc421400f80be0c6c01d800f07a6490c92284d324060254071828f212d017e04a803b07a6003c231831b040645ac031848d054e017c26e864b09a208a408a8cd119a6413c2c6817b0785017e101803b012a018c974870507a6017c299866f235a15fa02fc05f001e118c08a8063063605b4285809504061a8c3078e39107e1d1483380a5245e145c8d685be814b15948d6854080bf003c2318115063605b4285916b0076080c26e86a30c1e38e402f883f245e1d14833861080c70c6c8b583d3001e080c17886950696018a04ac3d306360bc404a800b014a13840b6409586360bc419e800f00760f4c18d82f102b60bb4178831b07a6056c04a800f08c600ec10181a504660fec02e9203048e14b425c841909d21a5434580f50c8e0c2c0e784a7089a0ae42dc41a585e20c6c1e9815b012a003c01d92af09a60a3c901406380760f4c0078463040614bc34581ed09c618ac91781f480770f4c18d82f10076074c0ad80a5012a03d41ef84b9034a018a071c3d3001e0c6c178800b0fe647ec241816c80770f4c00784630636080c178848d25d21c140ad81af0076485c0e1904f0396071c8fd916b07be031c22880c90a8605ec23081ed01ea) (ReplayFast.packedGroup 6 0x2d0462382fb0eb60c4c2238b78816f37d413b8461001e04b408881230fc63b443518b41016e311a091c79109fa37ac6fa827708c238fc196872d0e5e185c0c18239021601f409980050496048a099c6a315d2319425681331681092e2f782d4847331c45778c3707aa31820c1c61704ee118411c84490306001211cc6a318ca2de426684cf18ad088e0b984711c7e08e471c860f107e1d140988222847312a411c8173049d08e611c81731bea291211cc463260a1d743a28797084a04c40b98e3f044727fc0858a3684331a9c16e864d0ca63e72033c5bd00ce147c8544217855e27fa0e0c2df0472188c4f9412b80ae4a3c8bf812a83731f141e341af810e03aa070c59101c207020c3c6590ca23f3a06ac019002603520b7c03d0e5a0d120afc413003505765bf82af17d9052e32c83cb186d048e2f78ac10e5a2bc2064c589220d031e281815c81830dd400d40a9863e44f2053c42106aa1f4c000920c8123466c27f4021890228e2001c01d0042000c29182e6800702a400183d907c20c940b7816d0aea08cc2cb402182be048a001c00f014e0244001802100360dfc06440a7800602440638645014e0302048c0210122006a091c3690129030606280c0819308042e790a8818f14a419c8326818303041a340a9806613c2001c0210036000c048c07309e1000e010801b0bb219b491a8645003a07fc2308463014e02a427c921f087e086400182970902052a001c0210036029c05484f9243e19142ec92350cda11840ff80c9018e086410b8627039a000c0918127029605f4048414b800a3f2c79f856d268a3efa091c32504e502a6322801b0bb248d43368461003a07fc094812302f63dac7df8fcb000a037c2b68e13268a086479f40a78042006c2ec866d0c6a18c43399235001e0aec0dc930f0a46069a010c01d072a008406480a90296178c27c921f057606bc053838d08c213141258223030e325c15442238c6a17448e8421d8bba08746d381e31b8908760f081e51e19029e0a580a909f2487c05382ba835f17940a5c0a90042032412981ad057502a60548021018e032409184f9243e07740934123832a4b2c087c251055602ca054c64502460234366801d02520084064839500ee325c05480390546052c08781af038a19a424b922101820c2a0d7c0e51b6e0e7c6da414ba186098a091c02101920e5400e91950611043e7b183971ec103d65218a450e162862062c6cd0119030604686cd070d00861929129003a0a1c0108463072a099c322808d0d9a0e1c53d86cd02f6118439a901d06ea1442010c287072a099c00e922702520b0c231817b08c214441ba8e2301b63e1200ec0211bee03d4060801d018a29ec230817b07da01d400d87d1098e072c08740219bee03d4060801d018a29ec101852b08c205ec192816f07da0cf41a282cd0042124c33380750036131c087c00d05dd03d66fb80f50d3e37dc101808d003a031453d810f0a0a4af417c410f9bee00f41c38df70522080c04682e5018a007453d8351035e048c0a580c514f637dc00e81af0246080c1a88291011a1aac192816f0a160fb4087821d0cd6197434b85610ff218a441688390dde187492a8223025e0b3437a421d843a182c2d287f9048620b441c87930dde0a0c30e831c843b183c1ea85ba8297031453d8df70d56080c046803d04d20fb4087801d01ae057c2c686050c9613bc12182f30bf21fe44168793050a087414186a50f3a068c0a5825b104232c41698ca885f3164c30382f90a0903d601e8387003a031453d83ed1bee00f403a869f00361f441a3930f0396131c0bd846101e90d1e39a86a102f63f5a1a0d0bd2389094e0af809483d317d40f440e38ab619ca00dc01b1836094c0718bba84a7003c512401b84a6006c6fa8bba8037289412983470e46305400d8340868f0d045128253003630541f483e68573148439382a481c70ae41298a25068237dc59280e317ee300c740883d105e094c1a08a25003630543448c190cf2040c2ae40e384a60d04512801b182a1a2460c8df7164a0ae476c8acf0ff2038c416434182fa288a15cc2530dd61c1415c84fb0b92289219fc4d52659098613091d28677197c81c433786da414c1b543358cb63e4a188c80f07b90c2e7e083971f690c2627e915502b2325c02a913286072dfc638868318b50b1617b832f0d8e45ac194805d193a002c9218273036a10a42f486b4843b073c16281d109ba0a0c192821c85e713d43559017061217e426842e7a28604a202ed16b00ba29ea058c0b103010236065827f011a450a143c527160104760988799050d0106061852702d604740fe8041030908a60c584a08187149c061927c811b14ac18180cb061614ac01e8129070a0e6c1798e45264a1b3c2b485eb0be217cc34281d10452023417390a722de452c12182ab0bda19fc07d877a8617053c0b9812886071cac0654301810e037217cc60f0ca90bbe812839f200d0bb66398e7f17610b8e0348490858f2a643838a96853b15449a941a1858e3ba2060d2d709ca0adc0d8803d053a37a418c833d20fe46241668de7219e03042d982e3039a189c0d0811f23150b8e333873085bb3e4c3248f94853b0adc14e42cb871236aa14ec31f224a0b2c0d8829c85ab17dc61d42d38cca185a15fc3cd0056173421542118d8a084215ec5a32385)))) (q (q (q (ReplayFast.packedGroup 6 0x3a92071c09f0d9a0a6434c8e07025215ec31980e300e20354086835900ea13246cb815081c71ac4094852501d601d4034806f011e047c1a0409f807a04a40be81b4807b45ac0839219007a003c0718195013e130c15a82990d324be47e340e3a1d618bc00e8329024a0914197815b0576038a0dac00f022d041e53d80e90462041c11d837d037e06d403a80ba837f29ec05f916b05ba18ec03241b594f602fc02e81b4820f29ec05f805d22d60e4c3798107036b00f40da807505321a6426482f6820f38d494d81be813f027c08382c48627056c50f4307880229020b1c1751431048e0b1812282070f6c08183590592186c01a821e85b7140c37a82da860b0c140e082871fb90c167f4827320010b962d582e182b6176a16ecd970cda086429542cf859e0aac139900a859f3fcc1488fdc855f0abc1698c3684df0d8c499426584de43da107d22714f644cc167873282f30c640bc833d0fee41ca0a6c14d059d07ee38f83f882b7056c2ea85d703f630dc15e8c4e83f717540ad85d703f629041618c4e82b716142c0820f266a056a115c6590c9207a20adc5d702b5083e2eb82af057e28c20fdc5850b024cd20f4cf7704e63e020b7c705182d01ae27e8deb00d607a4322822f044e003c0b7820f03f648bc6f48c6718ca0bac23f8707095a2a3c05b82dc841f2b742008ad682df13f49018deb0e5a2fe436f816f0b0e18542af826503e107ee0f4822f0c8a01ac27e8deb0c2e083c06981fb18ca11fc7ce822b1681083e27e8deb03d208bc1078227240603ec00784cf0d7e1f8c1e982a70e0a31941758b7908fe12b424d8f2f151e0b762188ba0844f089c5ef422f844e1e445ef422783d2191403584fd065a089c05091570e66054c0d283e5213e0edc2624227985e07a42008c46841f01ac63341e998c201ac27e81e917be319c397921f05e20d0c5478317016e2eaa0f4c1e908fa01a411941e983d231946308313060e13f46f58ae9003a2d046238227041d07a663081ef060d054605d82f680d70b740358df5060e2f7a035ca7b015e05a46fa914d09fa37ac5ef847d05ca01ac182822f05c244043d4877f063a2ba4182822f02a207a4624431d96de05445584313803e319a183c175151d0b9638a8c6485bb007c63042d582ea2a2a140d0930c2d08ce27e8100841f0b943858598840b15845ae41f586ca12f48c841d38a9e0d9c1e3417797e205dc55f85f5088a30da0dec3ab0ed20cdc1c841b1a0a23a020d5c4cd0be101960328307041d068632c833a81ef0d64252814681530fcc1fa8e0e80db3a7423b8f8680a3428c065404f856e06c4054404d809a04cc1438e1e809b38741488e26805f0cfc24c40018056013400084bb06263ba41db83b1004e3b8c77280550ae2166c01782050b863684403880501d201fc3e7863f03863b4c02785d2805f013400084bb004e01541d88ee5076e3b8c1898ee9037a068432d86531de63bac29a853700ea01cc23184591b4201fc011912d1de211ec73d80f709ce0f6429e402b86263ba402683b71dc60ec477280010976009c03a81cd0ae24cf422c88071b421f3c027875305263bb2000c04d00020ec4772400183ea3b8c000802700aa0c4c774859b0ae2013403a8073005e201c40287cf0c7e00ac6d0807f0046013c3a98eed25a20a4c0ff81ab1da5013e0158da1009e014473d8ed30466070c0e98e3a805f0c4c99e8ee8800307d41898ee3009a3ba4238807500da01cc094828100021f0c3e7802b1b4201fc011873f005d00062cd82dd05aa0004201840f0af900be21b804d06263ba42cd83730ae21f0c3e387cf101a170c0d0865308364bcc77590f3005e38ec077912d09410a06414812883eb0edc026c31d1dc20c4c77482ab05223b8c7729153038636cc7778ed31de219d40fa83131dd21674238848f1cf601341409178863b0c4c77482a705220ccc77243138f3e3b941dd82731dc60ed471d81cb03a704fc77040bd817a074c7db847b1f91074e23b81d28623148404d430d857a28a2131c17304c50c2e08b82fb82ea060203dc67700f50be601c833685ef0bdc14382731fd90bde80281c11fc10bce27b846885df3fdc0e0902283e707cc8c842df872a10aa16ec39507010b561ca90fc80370e9c00d42d3882a006a161c40900350afe203801a857b0ff400d42af883a006a155c3a500350aa6255801a85230e7c00d4287873a006a142c399003509ce1cb801a84d30de400d426786ee006a099c3a90035042e099810a814f0e7c05341a1a3ca0682131c0952285096e2ce8310846f003c11b424f874a0afa0dac2f70369092e25a843e81e31c7407840538456014a11ec049057908e63be803c844716141dc406b80d6080a0f7c6890079077e27e9155006a418a0e0c3a30035060e0f78e76818b1cdc39a86450189058e40d847708ea3a6a099c1631d7611ec812413183c615e4103823d0f0a1e0c409863f0a8d048e749881b08f23e12085ceb51ffe11e480840b98382290205bc0b70446118a05bcdf509fa38fc6f580b70e0a1f8c3c8827708c21474361800f025a0c34088814901f6048c099818316522a9c59a83bf03be042c59e8131085a02e20efc30d0222052457d82430a960aac3ca81df1d35060e361811102921194570844716ea0aac1e141338a3a2d04623875f05f5048e0a486a315d2) (ReplayFast.packedGroup 6 0x54243843503be06ec0c692cc853706842a292ee8503003401b817b013e1c1401881af05364aec3488280853700dc0d7817b0e0a00c400a829a835f0a7c0d7917c853706cc8a5861683333dcc3288ff4806f0b6c00682db0aaa19a4097866502a2016c1638077192e465401b838f22b21a342ac82e7053606641a68d99083d0b6e2aa82db0cd204bc0a8838f03661a3216dc55500fa0b6c177c38f02a10a060d9828085d301bc72042e7a1960b2484442dd9b860a446e542db8cd201f417042cd855201e215fc2c306190abe0bf8149085d054615f815085330abc14c42c7832a439a13ec09b017509ee79d827b04fa3b02162c65f0cb2407a08bc1f7022d0afe099828703823f6a15cc1c102663fcc1e78dbe856b0afc1618a408563025483a429b85de04cc1558fec811b0a6c143808c855f0a1c0e08f6e854b0a94099829120050a968108287201901460288f8885373edc1398fae85333dec1398f7082a305447ec82911fcd054613982ab1ffd002e0a8800a852b1a1c00541fb83f6002a0dec1bd001508be117800a841f083c005414d829a002a0fac1f50015089e113800a80d701ac00541038206002a119c233001505e60bc800a851f0be4005402f805e002a146c2f300150a0e188800a80cf019c00540b7816e002a0efc1df001504ae095800a83e707cc005427f8572002a13cc337001509b6184800a84d7122c0054263a16e002a130c40d0015097e21c800a84ab464400541a5834a002a06cc0d9001506760ce800a82d305a4005424b8496002a129c3e7001509462f2800a849b0bd40054247882e002a122cdf50015090e260800a84770dec0054017802e002a00fc01f0015026e04d800a846f18b400542318b1e002a10fc5c70015086e1af800a84270cac005420d843e002a105c2a50015080e13c800a84031d2c00541f19c7e002a0f7c473001507ae90f800a83ab444c00541d19db6002a0e7cde3001506fe6f2800a836f437400541b59be6002a0a9c153001506ce76c800a8363440c00541ab9c7a002a0d0d1550015067e897800a832b423c00541938436002a0c4c77d001506166cd800a8303427c005417f8a3e002a0bdc535001505c625b800a82df12f4005414f8976002a0a4c4f7001504be394800a82531c8c00541218a42002a088c5230015043e397800a820b1c9c00540f383e2002a062c53f0015030e29d800a816714e4005409f8a6e002a04cc4fd0015025e27d800a812b13e4005408d83823eb203ec5fb1df20a5203dc1a102410186208902a80bb3adc74d869b1bb9011e8a6800a8087139c06e80f28083002c0188705111500f602d8200801b0abc0a78a288017003413181290f22144400582470a5500ee02187d5084d002e0058705001a111c01e800d00161c1413181290c8a02343c8867b09ea02cc1748251008219cc2f680690a2600ec0b84041801a05bc005c00b18020032005c00b030200f4322808d001a025c02082510222098c09487910cf61fe40c981b3121e05fc0578511036216b2020c03d04a2025c01e800d008220d40ea882d10721d6413181290f22191404680950cf639dc08885ad015e243c075819301160bac2fc804700fa05fa023c1d1041607aa020c82d0f2620e43ac8097007a0034322808d0d82043c04a82510166052418a8e7702220ba4121861d0b5a0a0c3ce80af041a073c721817e807b0f4c006c30b0017094c1318129001a030c005804704fe0cbc02082bb013e02fc16d838305920264187400d808e002c230817b04c609fc01e80c5020a0174263800d206101761318075025100f6131812900ea011c18d904f021e002c230817b098e018400690071f920a440e590248017098c0948a7b017e45ac0c28263025201940058047003a20540ca805d007a05fc15d8075098e00347b28313020d00f61318129040614ac917803c80bb45ac023805d025e03bc131812914f60ca429482030a5600f4363921921d64b24923807b051a14f42818574801745ac02e804704c604a4101852b007a09fc961846d033e491c03a90d1001609b48a28188833f1c9490c419187e607a20c4c28d08d50026004800700660e0a0afc2cd0965056e1638a9482a30f0453d414f82be0abc52041178896076456d410d81f2127c2ed41079f860a447db40fd93fe0b0c5ba40f982b6421a078ceb908f24072071cfc1027e04e473683eb1d71032e0ad83e280e315cc0c84051838204cc7b9404784a60b9c07c80470a56080c11b8128808f0c8400782e7095e0bf405f8051020206dc08d804680a3003c09280510d9a01c434c81050e6a0a6415a84c3205d02c6815903721bd027e0ca825480a3027c06b82e70642014204fc12903de032a038c0e3258602c46008071013e1b3414c869909860ad417d85e70c4a181c2c9811301fa3afc14d8e6e81631914046814f020e1fd4065832304be04a4038809f04d603c431b80d10162043408b86730c12180c0c4819f049a1bfc26d867d0986098208bc38b097e0132086c663214d041e04f832d092902067b880811ef501c63228071011a1a3c38e80ca80e301c4071c117013e0bea038d2c31802027c366852500e245741098705051e05d454681ab0bd501c604f86cd05321a640ca80e305763da40388e1102fe081c1058f3d05623f4a038c07101aa04349588e59026a)) (q (ReplayFast.packedGroup 6 0xb602d8039037900ae1b98e55050e00b40e581c91ca6454c0158e4d04e2395c07e407180e20a441558e5c80e339a41398e5e805b393c1398e508037022400d82ab05223f8a00dc089003600b41489006805b00e40449153005a0114883902b0ad6001406190191e26194c0468fbf04b202f406b8f8503c60cc440b8070817b43dc03b8eb700b2096c7a5408d807240ac05d804503863c4c7a58f85000a194c1e480e7011a388c99980e9206e02f46e440c38522022205ec2b310560d4c17184c503fe08a406a408d81b604c2016c08908ba02340b8843d22a600e409a813f0522406475b8fbf21ee071c08d8f1301da097401692130ece1d5407f408d852239aa044d0111afa006c8128089011a09cc7fc80390aaa40ac03080b182f60a7a046c089202202341398ff8811b006c8128039205643dc22e8ec5026a39ca044d01104e63fe401c80891d8a023403b933300b238b47aa83f50b5205847418f98811b40440448ec504e63fe401c80050036409406b8f990cb20234739845d0ed201141e48f2702723f2c0e18f55026238b407480b1056612848db408d811204d47624089803640941398ff90072001402b90f71f32196404680891ce5023608c876881133e6406b800501f604fc7e581c3038e3d54793802d0b42081c71680e90341006e044801b02660a1c808401b8112128c028805b075a46540a08e730036398a044c1cb011a1e7c044408d89460144154805700b6127423140898946014403b9195007202241428fbf028639aa044cfb3027a050c75783eb1cc501e614f8051013201e2040c699060606ba03cc26309890146028803901120db403c806b017605240c980d9051a0fbc061812121ce02340408291053a042a040c051007202242aa807900d606cc05d80d9051a03ec07081490326431c873835b0102400478480bd03c6044c56d82bd056d022604480e180f20aa403540898142014401c81f3099e01e48738251011a014401c80890386041c09f8139017a025406b835922ae08bc1f7815304d2030475d864506c102f673383ef1d650226028803903e6133c04480eb00aa08c4046807904a206cc1ac81ad07b60fbc057c22505160aea044c051007207cc0758055015e02241c140af80f20944028803903e60a0c23084cf04ee439c04680f3046244b415282dd01c21914057822f01820b52057c07921ce023406b8f491ef63ffc104859d03520d4c3b88f090f0e071c11f8331020d024616b934f05ae177c150408d81220234172409180a2071471a8091022e088403c83b3028a02440578079044d02460288e3504a201e404883ef039604ec0358051038a03e471a825100f202441f781cb054202541d982a9024607b405e8651041209ec0bc8b0a828b0aa41668dfb166902f60e282a100f20ecc15480bd024607b4198865104f62e2208bc0e901e619a411840af821e03ca048c05106b238d2046c66701e501e6028817f032a09f2028c0f3011a024403c80e904aa00540ec8c3700a20a6432c830480a346a40284079811a014403c879f022d023602880af0b5e0232057c09105c2014603c809102a201440e081331c3203a46cb80f304aa066400a82b9186d014603c809100a2051407480f304aa02ba0a2ce270556385a057c015058a067203cc07902a2097c873817f0492068c057807902a216d4110814500a2081c048809b00fa09d45a4425f80f20bba0cec1d9186d01e604882e1028a09240d180af012216bc2d58299044237ec03c8b330ca2400c1398fea828b06743cf808d83960514046419d82a202640ce42498492097c0e08133050e3d1c3cf8f4284bf07148ac81508493092412f82ab05b245647a742d98f3e092212fc24922b23d12124c09102a2092416c8f4484930544048827305b23d2208bce1704e63872028c05105563dc2048c09101e619a412f817f00d60aa408b409182a202440cec0c302fe439a048c0f302a2016c04a80150121045e0ce824901e6043c333879f05ce072408b42e781d20a640e281cb044237ec046833116260af458a42d98b620b8215bc1b314950a7e0da806b036a03cc0b7829f056e2a2c15b81b501e60b640b782530226315496b8461174a1a8c0da80f302de0a7c16c82c721ce3adc079816f052206d4079816f053e0b64163834503963b1215bc1b501e605bc16c825305ce0af43f18345056e1e445948c3d08ca2e7a173c0f302de03040da829f05b20b1c12990e715320b9c230921514ce1a8c75b42e7a5ae0b660da80f302de0b6414f82d5057a03cc0a481a507ca2f1216dc2731d610b66079829f029206940ba8a8b057a0f9454342d585aa2f4a163d2d702590a7e08880f3053703140a484c48373023c04b86c508be13140bf806905c608cc0dc92ba845b0f1c02141bd8c3206f20acc17b013e10144ab8158831b10cc262411b82560fc4116403787de485c01a80238642046c16c4015802a1c1401b809f02f6008c0c641af835e0aac139900e835f3f841488ff6804705c403480230033006404781de80673dcc1488f6e804700c40d792bb004600d401981a0831b1c14018803702f6131404f8015031a03a40ddc05503750a0675582911d5906ee0d0830107050636262803101d60a7c27384330d21005614086650cd200dc0bd809f0e0a00c414d91950022004c8be84e701ba) (ReplayFast.packedGroup 6 0xf4758803b1d8e0a440998eb9005a3b0a01dc007007a38d47584007807a3ac4025803b0b0a001c75c82871d860ed488381c522a638dc0da8e8f00d6072c0e480f91d52043474382711da2095c14440078076012c01e8eb12186435c00381b5262100ee02583c9007a3ac4763829102663ae4761803922a6016c6d991bd01563b3c76880771d9a15bc2cf867501ae19342e28671100e20244dc803b18e5012e01e8eb100870edc079403d807a0a5401e835b019900f602580430079012e7638d9f01aa3a72021cec70cbe3a7201ec13b1d8e00f406380d91bbe012c75c83b101e500f609d80dd0086035c763857106b601540f783bd23a60444033803d0b2a44c47478ecd1bbe08f488885c280ab03741e480d71d8e15c409d83b11d72029c1f983f51d9a377c149805500fe033c7478e9d03fe297c8888dd081bb035c09d80f30762048c00e8eb907ea377c06cc23b2261035632f80e5049d031e079835b018e04ec066c79f022d031e74e80d707620eec75c8ec70d36197c6ef824f01d2367a055c1211b6646f437d40578e0a0a7c02b80750289021615e801c80af1c14024c17f008d010e0bf814f03dd00fe26280130e0a094c65781968027004c004806f098a02c40a4821108ba114c1ac918f09ce0db404781d280271314108800908ba114c231803702f6099401f80c1002605cc518403f9cda04d475c4037a31e45ec01f403382e6058a004c0090065004e4ee817d14d90026008800902a202ac382803102f6131400680e714821964167803703020f141c1801100120ad40738463000e015c00980ad021500de0068151192e0f6402b818e80230544055801102f600dc06c8015059e002401986590109004605580d9002a0b3c004815100661c14018817b098a01c432c814b186e0f3c00880e901a9004603480eb01ba020c0a34009801203640664009802200d4004401181560054167815100d6191438284c5087a035c01980ef033202f40c881c3038e009c2bc80111fb60f2c137401185563d0c2ce804902620af483d4009815600540a88705006205ec262814904ca48bc004807100ee1154021801102aa19b2055c151098a0674055819304ca042c083806b08c6063408d8113018e29d454b801f0231041e0ce800d015705442628149020e02ac0ce80cd02a213140d282530302118c64b8057021601c4089845f22de056a055c19d019a05442628149023603140d282530b0606042318c9700ae042c65780ab08f6018c25886b3003506760a8829f098903660a880d9098906660668151098a00c4035811b01d205ec0dd419382220a6c0a841919c3e0aac70a40cd803a0b0c0668c9700ae00d4085834908c5063e06e8070819b06340664127824e0aec05e40cd806a03346cc8466831b0544262814908c6043c0f582c702164b5c90a40c783a245bc17f92ef018d01ae00e80c100d505de0bb83d701d5061e044917281df01bc09c80ef021505e613983f307ea386a0bbc0151c6a14f4336416d853e0512011c11100450596050801902c903fe0c880fe819303241d7910682d700847d1412fa1ae476c09f406d80da3e42078c0f12011005e07c82e5002d047604a8262817f4024045c291204d00760458bd303560a9c00e813d04760bc412287e3188e2a2c1a18c55166a044c0b9831714622e94230812d053e1a8c74d8c43023a08240c7408b803a05d411d8a8a803b1c14087812f18a62f4c0be817514622a2c0d98103017e00745708c1f01160d5c59a40d981b202840fa8050811b02340b98500825706ac091403584da00d41f593330361004e088933300ee05ac009812a82c310dc0c64153817605c41574145898a01420a1c3f71c19050690a846e827f043c33841198e162a6205bc119057e02da05fc0eb0342073c03780bf0592083205bc0b71462026411b82d3183d04f604c810f04c502de091813d001e0bc40878343062e2a2c05b8173140904f65e9817d1461048e09e813f0246313a09fc123083628c209eca29186e103c60f41238802100c520411ba0260aac7f24071821604d403840ef824603bc08d413b85563b1a035c06b08c5042e0858280824704fc0384119857e308c1698a3280470c84011816c822f0b6c75c410b855609cc75a40ad8226277201fc149231e1514273803f0159041e08880c481ff37fc1fb81e881fb05c487340fb908e19b207bc16f005903b61e785ca81c33c141398f0c806700cc13982ab1ef9036e6e082731b8901ee06d807b079e079a06dcdad04e636ba05ec0bd04e60aac7dc40d982920f941e280f681ab36fc1488dba818701bc1b740bd9f620a447d6404781320312012c047017a01d401282cf237a0862012c047017a191403a81cb01f20b9417081c9038a00142d791af098a11c4012807b9efe09cc7ba40258ca2061c81f8f2b004a3d62023c0bd0446011c03d86610669011e111821900ea00e41b7854f0a9a02f432291bd210a18f40828047003a030c111915303f240d2061c2910cbe3dfa05ec0bd0446086403a803906de153c2a691530c8a196432b865300f6030c0fd863881873e5c2a7854d0c8a1314842863d020a13c40fc40bd8c8a01d405e82e505c216bc11540bd8ca6086403a80690cb23dcc139919b1ef9021606b806b03e2452c0d98359010a05da046ca4502e62a62044c6412425))) (q (q (ReplayFast.packedGroup 6 0x29140528a370036080200ac0010006286404c823702ea00d44f1400382fa09dc00180151789000e006817314ea02640628705003e2fcc8248bd3158246b458d81a7142e000c10181568037007c230816f245e01ac15d8fbf0fa23a9a00cc189001b0004011801b022204840128019148a278c8828113001a1c140c1801d01690036012801b001a0bc496c8018803b008c00e804f001900960068111024205fc01283d300090096000800d0036044409083d30119008e000801b02fe00340888121049a008c00c401d801a0bc400e821b00364b6c00c401d8002003400d817f0222048400e8023811a001200ec00d03b6086a00dc00102fe118a00cc001001a05fc088812109020012008c0011461003600680010222004453a401789e6066a002c141000211840968e9b000a039406f8d9d22623772002c461025a3a6c00b83c9000a0064035812f1d6d006674d8005021e191419682df0bb21f6409f8789003207fc11f40058002290432f86510cb23b1476590bb0009005e0968461002e000474d8ec50cbe290409f810f065a02dc00c81ff047e1e1c40490c880330004762856701a216d402e40178002072c095401588060072009c00d14ea0004008c17d13c500360008032800f053c01a400180ea001c382803100a2027c000803d21ce1214273800d05c6021c008400d80a2001c04f870500620004873803d071e155c287800122b201443eb80692186001c04f8db3002606cc0808791266a02bc1ed4001802e000400682e1002a01f40378069012e040484982ff0c26023c53e4017801a072c00b81bf002e01a4037834500a2027c020801500020034170855705ca03e401e8018802f0004013804100a2000400682e1002a155c17280f9007a005c065809f059201bc03481cf00330404047822d02b1005600680010142004c15182e10366455c0314011810603aa006c00d00a2004c003809f00d201bc00881710032077408f820303e2049a006c0510026001c04f8069002205c40008071021604e405e801903ba003476b8081035e009400a87910206006a006c05122ae424c0dc80150299000600680a10026000400680070e0a00c4028809f00d2004401e8023257607f2011c00100260034008800700d203ec382803100a2027c01e801507b20272006c00d00260144000800700220054332810f02e219e41ed810302ca057c093400d80260004028800701d61c14018809f002205c401e866d054614f495d81de800300040e580070cd2199c322801301ae008c074800d003a0af40bc80290af203fc19881e304821e144098763229224cc7ef40299c420fdc80a402380020724003866900260a8c0fb807b0046078c0f080da8047004c151808515b500060e480070cd2004c028800101c2008c0748029054607dc56d80ed07963692014c0e103ca08741398da48047199c5da801c803708cc0fc40138046004c017805100521da4015806f017609e41b6829d01ee006a011c03b005e00a4015806f05d20db48428218802700ec017805100521da4015800700720a3c016870505da008c0f88012807700a4028802b007a001c05d85550e0a027c229866d006205dc273402f805e04a4003402f805e00a4174402f80a200bc229817102921b1c014803b005600f40038039005a04141b6803f0a9e139c168820e805f02ec014c03d00a20104037802902c20184159809305c500a6021804b00a2010401581b7019207fc01e82c10416043c11c8645005e01bc15884c5018601240229153014219e40fc802901ae0a446e38f1103ae3e0a014c0d71f2e3c9481a8dcf00521682025c03d008200bc03780510086131416080a3008a454c10580950f22455c050867902ce1ccc012830302ba162c2bd82bb05963ef47e983f315bd012601e8125031645ac2bb404380a211741ac403d80a205fc0588144805f014407e8553018500ae02883b500de0d642a440278e66001a006c01d0152050c7dd400780ae03cc03a829f000e13140d2803101321222003c079001a001c09a81390056072c017805b232a009a017c049001100ae72d8fb5232a09cc02d80e2804f39941558e74801b00340b6817f036a082c05d400d809600e41d680772666016401381cb008600ac017800d009900be3b4811d236d003602583ad00724ccc03b8059004e072c021802b005e01ac01e800c8087009c0e5803900ee0eb48b4802f0086118a026d01302664022015c02b1e2a39b47a68e252036404c0268f8680570a44015404d811246ca015d03b1c5e3d5c7948e751f36484c2d487a2804f00e403b80590096009c0da82230399009e026803900ee016499983ad0096001c01380f322a6118c08a811300aa375c7368e4b0182099c1488e830055015609b8fc11faa061c7a0404d80720eb402681530a921da407184630552022a026c095009a098c01ec03d075a118c8db8043855202fa01ec03926660eb404a8007076a00bc0598463022201b4021803c809b00e499983ad0096007402683b5005e04241548462809b01dc02c81cc809700e402290c7029206d40e3804d075a4ccc22e84630392012c10f806b0ce21784048846101e101360e483ad000e017c1488e6d026e3f02025d333000e02cc026806d0222010e06f82b5015900f671584771c4900ee22d834e800f00f47588043000e) (ReplayFast.packedGroup 4 0x1a004c00d000600443638329001605c40b7802500ca032c004400b800a0044005821502d2004c0008003065a0aec34c841f1482279c11a82171ed1004e000800d0652186c9228125049601cc2624011800a000422740058002001450c827f000228c40008011001e278a008c00300022904522861f002239dc420878105e241244f3805325b627c2008c00100262912002c005003e000404a81d51489001600180011482001400f826b00221c1c52140118002282c0068001012a004411b818514724ae451b40118022000c00082b4800b004c82480048027000c000800d0dd6290438382ad048e290a002c00113c600340008005048e2862002c0030002279c3758a41003e00140ca8a43220a28dc1758016800b000401080048007003400a800d0002004c00c84630046000c04c80c50e0a2fc400d801d004e2e2a00dc0290035009e130820517b1004e013824d024a004a014c0230815009e0118003027a2e2a012c00d0002114c22e8036804705f400dc0010006006c505401f8002286200dc001049a2864000844f0002008c00c824d024a007c07a84630036067c13084a3146e110c4ff4023801a000400ec1850069006e00080191485000e0068003002b043c02340038002003413b801900060a5c50c801508c6007c010811501ea)) (q (ReplayFast.packedGroup 1 0xc0008005060e28a2002c00d013600340018001000a0cb404a8a410022002482489e7046a001c06287330426090c19080b901a611840b540078002) (ReplayFast.packedGroup 0 0x800320b6000c000800f000a2fb42078bd2800b05f4000c0011462))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27980 : (runProg 6 (evenMask 217) (s27980,get4 s27980 0) p27980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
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
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z7777,(R u1 Z3 1)⟩,⟨Z1149,Z4838,Z1149,Z1149⟩,⟨(R u40 Z2033 40),(R Z5764 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2764,(R Z7111 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1380,Z5279,Z1380,Z1380⟩,⟨Z2212,(R Z6056 u88 88),Z2212,Z2212⟩,⟨Z2952,Z7311,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z491 78),(R Z4438 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6400,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,Z7524,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4627 u103 103),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1789,Z5648,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,(R Z7656 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7819,(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),Z4864,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2051 40),(R Z5794 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2796,Z7140,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z288 78),Z4232,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1410,(R Z5423 u103 103),Z1410,Z1410⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨Z2999,Z7346,Z2999,Z2999⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R u93 Z1591 93),Z5545,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R Z6468 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3294,Z7552,Z3294,Z3294⟩⟩,⟨⟨Z934,(R (R Z4682 u60 60) u124 124),Z934,Z934⟩,⟨Z1826,(R Z5681 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z6947 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3593,(R Z7681 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7844,(R u65 Z69 65)⟩,⟨(R Z1227 u20 20),(R (R Z4898 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,(R Z5819 u103 103),Z2150,Z2150⟩,⟨(R Z2838 u103 103),Z7208,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z329,Z4331,Z329,Z329⟩,⟨(R u29 Z1473 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2290 u76 76),Z6208,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7381,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4546,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5574 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6532,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3327,Z7587,Z3327,Z3327⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4714,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u45 Z1880 45),Z5720,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2628,Z6996,Z2628,Z2628⟩,⟨Z3642,Z7704,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,Z5248,Z1330,Z1330⟩,⟨Z2180,(R (R Z5857 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u40 Z2860 40),Z7254,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R u16 Z367 16),Z4371,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6276,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R Z7501 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z729 16),(R Z4592 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7633 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1107,Z4780,Z1107,Z1107⟩,⟨Z1970,Z5741,Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z7082,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3712,Z7738,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7781,(R u65 Z20 65)⟩,⟨Z1155,Z4845,Z1155,Z1155⟩,⟨(R u40 Z2037 40),Z5774,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2774,(R Z7116 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z244 u77 77),Z4202,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1385,Z5283,Z1385,Z1385⟩,⟨Z2219,Z6076,Z2219,Z2219⟩,⟨Z2978,(R Z7320 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z503 78),Z4455,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1557 29),Z5527,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6416,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3267,Z7532,Z3267,Z3267⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,Z5659,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z6688,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3551,(R Z7667 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7823,(R u1 Z41 1)⟩,⟨Z1204,(R (R Z4873 u60 60) u124 124),Z1204,Z1204⟩,⟨(R u40 Z2055 40),(R (R Z5799 u60 60) u124 124),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2804,Z7154,Z2804,Z2804⟩⟩,⟨⟨Z292,(R (R Z4242 u60 60) u124 124),Z292,Z292⟩,⟨Z1414,Z5429,Z1414,Z1414⟩,⟨(R u12 Z2249 12),Z6149,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3037,Z7352,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z4519,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R Z6484 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3304,Z7556,Z3304,Z3304⟩⟩,⟨⟨(R Z958 u20 20),Z4694,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1835 40),Z5693,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2591 49),Z6952,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R Z7686 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R Z5826 u103 103),Z2157,Z2157⟩,⟨(R u40 Z2843 40),Z7224,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z343,(R Z4340 u103 103),Z343,Z343⟩,⟨(R u93 Z1484 93),Z5467,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6228,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4551,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1659,(R (R Z5581 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2497 49),Z6543,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z7598,Z3339,Z3339⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z4722 u60 60) u124 124),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),Z7007,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3651,Z7716,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4030,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2185,(R (R Z5863 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2877,Z7259,Z2877,Z2877⟩⟩,⟨⟨(R u68 Z380 68),Z4402,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u29 Z1507 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨Z3209,(R Z7506 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4604,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1759,Z5621,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6600,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7640 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1117,Z4814,Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z5745,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3721,Z7749,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,Z7785,(R u65 Z24 65)⟩,⟨Z1171,(R Z4851 u103 103),Z1171,Z1171⟩,⟨(R u40 Z2041 40),Z5779,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2781,Z7125,Z2781,Z2781⟩⟩,⟨⟨Z276,Z4212,Z276,Z276⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨Z2990,(R Z7332 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z518 12),Z4462,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3274,Z7536,Z3274,Z3274⟩⟩,⟨⟨(R Z905 u20 20),(R Z4644 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,(R Z7672 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7832,(R u1 Z45 1)⟩,⟨Z1211,(R (R (R Z4880 u60 60) u103 103) u124 124),Z1211,Z1211⟩,⟨(R u109 Z2115 109),Z5805,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,Z7165,Z2817,Z2817⟩⟩,⟨⟨Z308,Z4248,Z308,Z308⟩,⟨(R (R Z1435 u20 20) u60 60),Z5437,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u12 Z2257 12),Z6165,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3044,Z7361,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),Z4527,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u16 Z1623 16),(R Z5561 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6500,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨(R Z3311 u124 124),(R Z7567 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4700 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u68 Z1853 68),(R (R Z5702 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2605 113),(R Z6975 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,Z7691,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨Z2162,(R Z5833 u103 103),Z2162,Z2162⟩,⟨(R u40 Z2850 40),(R Z7229 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z350 u103 103),Z4355,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1489 93),Z5471,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R Z6245 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3170,Z7397,Z3170,Z3170⟩⟩,⟨⟨(R u78 Z716 78),(R Z4559 u103 103),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,Z7614,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4727 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z5728 u103 103),Z1943,Z1943⟩,⟨(R u84 Z2661 84),Z7029,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3689,Z7725,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4036,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨Z2189,(R (R Z5869 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2891 u88 88) u104 104),Z7280,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5506 u60 60) u124 124),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z7510 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4611 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1763,(R Z5627 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6644,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z7645 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z1141,(R (R Z4823 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u40 Z1982 40),(R (R Z5750 u60 60) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2743,Z7091,Z2743,Z2743⟩,⟨Z3735,Z7753,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7794,(R u65 Z28 65)⟩,⟨Z1193,(R (R Z4856 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u40 Z2045 40),(R (R Z5786 u60 60) u124 124),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2785,Z7131,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z284 78),(R Z4223 u103 103),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1406,(R (R Z5311 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2237,Z6115,Z2237,Z2237⟩,⟨(R Z2995 u124 124),(R Z7340 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,Z4490,Z531,Z531⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2396 45),(R Z6449 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3284,Z7547,Z3284,Z3284⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4662 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z5674,Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R Z6889 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R Z7676 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,Z7836,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1221,(R (R Z4891 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u109 Z2128 109),Z5812,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2834 u103 103),Z7202,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z321,Z4326,Z321,Z321⟩,⟨(R u84 Z1450 84),Z5444,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2270,(R Z6188 u88 88),Z2270,Z2270⟩,⟨(R Z3049 u124 124),Z7369,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4538,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1639,Z5567,Z1639,Z1639⟩,⟨(R Z2482 u104 104),Z6520,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3316 u124 124),(R Z7577 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4709 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u68 Z1860 68),Z5712,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2615 113),Z6987,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,Z7699,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4006,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1322,Z5238,Z1322,Z1322⟩,⟨Z2175,(R (R Z5844 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u40 Z2856 40),Z7245,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 Z357 40),Z4362,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1495 93),Z5477,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3182,Z7494,Z3182,Z3182⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4579 u60 60) u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6568,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z5735 u60 60) u124 124),Z1960,Z1960⟩,⟨(R u84 Z2673 84),Z7054,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3696,Z7734,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,⟨Z1364,(R Z5269 u103 103),Z1364,Z1364⟩,⟨Z2199,Z5902,Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4427,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6384,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3255,Z7515,Z3255,Z3255⟩⟩,⟨⟨(R u16 Z786 16),Z4616,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1774,(R (R Z5640 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6660,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,(R Z7649 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4830 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5759,Z1996,Z1996⟩,⟨Z2754,(R Z7095 u88 88),Z2754,Z2754⟩,⟨Z3756,Z7757,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3774,Z7778,(R u1 Z11 1)⟩,⟨Z1152,Z4840,Z1152,Z1152⟩,⟨(R u40 Z2034 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2771,(R Z7112 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z4195,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z5280,Z1381,Z1381⟩,⟨Z2213,Z6060,Z2213,Z2213⟩,⟨Z2965,Z7313,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z492 78),(R Z4439 u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1554 29),Z5523,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6404 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4631 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,Z5654,Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,(R Z7657 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,Z7820,(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),(R (R Z4865 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2052 40),(R Z5795 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2797,Z7143,Z2797,Z2797⟩⟩,⟨⟨Z289,Z4234,Z289,Z289⟩,⟨Z1411,Z5425,Z1411,Z1411⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨Z3018,Z7349,Z3018,Z3018⟩⟩,⟨⟨Z556,Z4510,Z556,Z556⟩,⟨(R u93 Z1592 93),Z5547,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R Z6472 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3298,Z7553,Z3298,Z3298⟩⟩,⟨⟨Z936,(R (R Z4683 u60 60) u124 124),Z936,Z936⟩,⟨(R u40 Z1829 40),(R Z5682 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2588 49),Z6948,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R Z7683 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7846,(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R (R Z4901 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨(R Z2839 u103 103),Z7209,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z331,Z4334,Z331,Z331⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6212,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7382,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z581 12),Z4547,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5576,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6533,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4715,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z7002,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3644,Z7712,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4019 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,⟨Z2182,Z5859,Z2182,Z2182⟩,⟨Z2867,Z7255,Z2867,Z2867⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4378,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7502 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z750,Z4595,Z750,Z750⟩,⟨Z1737,(R (R Z5614 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7634 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1108,(R (R Z4781 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z5742,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7083 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,Z7739,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,Z7782,(R u65 Z21 65)⟩,⟨Z1158,(R (R Z4846 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u40 Z2038 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2775,(R Z7117 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨Z1386,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1386,Z1386⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨Z2979,Z7325,Z2979,Z2979⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4458 u60 60) u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1564 29),Z5528,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6424,Z2382,Z2382⟩,⟨Z3268,Z7533,Z3268,Z3268⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z5660 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6692,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,(R Z7668 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7825,(R u1 Z42 1)⟩,⟨Z1205,Z4874,Z1205,Z1205⟩,⟨(R u40 Z2056 40),Z5802,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2807,Z7157,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4243 u60 60) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u12 Z1416 12),Z5432,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2251 12),Z6152,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3038,Z7353,Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),Z4520,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1604,Z5557,Z1604,Z1604⟩,⟨(R Z2433 u103 103),(R Z6488 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3305,Z7557,Z3305,Z3305⟩⟩,⟨⟨(R Z959 u20 20),Z4696,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1846,(R (R Z5695 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R Z6971 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,(R Z7687 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R Z5827 u103 103),Z2158,Z2158⟩,⟨Z2844,Z7226,Z2844,Z2844⟩⟩,⟨⟨Z347,Z4346,Z347,Z347⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6232,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7393,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4552,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5584 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3343,Z7603,Z3343,Z3343⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z4723 u60 60) u124 124),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u40 Z1936 40),(R Z5725 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7016,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3672,Z7721,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4031,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨Z2186,(R (R Z5866 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2887 u104 104),Z7263,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4406,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z7507 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4606,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1760,(R (R Z5622 u60 60) u124 124),Z1760,Z1760⟩,⟨Z2522,Z6632,Z2522,Z2522⟩,⟨Z3496,(R Z7641 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1119,(R Z4818 u103 103),Z1119,Z1119⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨Z2731,Z7088,Z2731,Z2731⟩,⟨Z3722,Z7750,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,Z7786,(R u65 Z25 65)⟩,⟨Z1172,Z4852,Z1172,Z1172⟩,⟨(R u40 Z2042 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2782,Z7126,Z2782,Z2782⟩⟩,⟨⟨Z277,Z4218,Z277,Z277⟩,⟨Z1396,(R (R Z5304 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2233,Z6100,Z2233,Z2233⟩,⟨Z2991,(R Z7334 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z519 12),Z4466,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2393 45),Z6440,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3278,Z7537,Z3278,Z3278⟩⟩,⟨⟨(R Z906 u20 20),(R Z4647 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5669 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6708,Z2574,Z2574⟩,⟨Z3572,(R Z7673 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,Z7833,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1215,(R Z4882 u103 103),Z1215,Z1215⟩,⟨(R u109 Z2116 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2818,Z7169,Z2818,Z2818⟩⟩,⟨⟨Z309,Z4250,Z309,Z309⟩,⟨Z1440,Z5438,Z1440,Z1440⟩,⟨(R u12 Z2260 12),Z6168,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u124 124),Z7363,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z564,Z4532,Z564,Z564⟩,⟨Z1624,(R Z5562 u103 103),Z1624,Z1624⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6508,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨(R Z3312 u124 124),(R Z7571 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4703,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u68 Z1854 68),Z5704,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2612 113),(R Z6979 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,Z7695,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3996,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2164,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2164,Z2164⟩,⟨(R u40 Z2852 40),(R Z7231 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z351 u103 103),Z4356,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1490 93),Z5472,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6247 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3171,(R Z7489 u88 88),Z3171,Z3171⟩⟩,⟨⟨(R u78 Z717 78),(R Z4560 u103 103),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6557,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z7616,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨(R u84 Z2664 84),Z7039,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3690,Z7727,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4038 u60 60) u124 124),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2191,(R (R Z5870 u60 60) u124 124),Z2191,Z2191⟩,⟨(R (R Z2892 u88 88) u104 104),Z7281,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,(R Z7511 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z4612 u60 60) u124 124),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1765,(R Z5628 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6648,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,(R Z7646 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z1142 u88 88),Z4825,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1983 40),(R (R Z5751 u60 60) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2748,Z7092,Z2748,Z2748⟩,⟨Z3737,Z7754,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3843,Z7795,(R u65 Z29 65)⟩,⟨Z1194,Z4857,Z1194,Z1194⟩,⟨(R u40 Z2046 40),(R (R Z5787 u60 60) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2786,Z7133,Z2786,Z2786⟩⟩,⟨⟨Z285,(R Z4224 u103 103),Z285,Z285⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨Z2238,Z6116,Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R Z7341 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4502 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1582 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R Z6452 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3285 u60 60),Z7548,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4663 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,Z5675,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R Z6920 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3585,(R Z7677 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7841,(R u65 Z66 65)⟩,⟨(R Z1223 u20 20),(R (R Z4895 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2133,(R (R Z5814 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2835,(R Z7203 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z323,Z4327,Z323,Z323⟩,⟨(R (R Z1462 u76 76) u124 124),Z5449,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,Z6192,Z2273,Z2273⟩,⟨(R Z3050 u124 124),Z7377,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4542 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1645,Z5568,Z1645,Z1645⟩,⟨(R (R Z2483 u80 80) u104 104),Z6524,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3317,Z7581,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4710 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u68 Z1864 68),(R (R Z5714 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2616 113),Z6992,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3637,Z7701,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4007,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨Z2176,(R (R Z5847 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u40 Z2857 40),Z7247,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u16 Z361 16),Z4364,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1497 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z7495,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4580 u60 60) u124 124),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6573,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7624,Z3462,Z3462⟩⟩,⟨⟨Z1091,Z4775,Z1091,Z1091⟩,⟨Z1967,Z5737,Z1967,Z1967⟩,⟨(R Z2675 u124 124),(R Z7056 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3707,Z7735,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨Z2209,Z6036,Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R Z7308 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5518 u60 60) u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2358 109),Z6388,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,Z7516,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z787 16),Z4618,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1783,(R (R Z5644 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2530 49),Z6664,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3530,(R Z7653 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z1146,Z4833,Z1146,Z1146⟩,⟨Z2003,Z5760,Z2003,Z2003⟩,⟨Z2757,Z7100,Z2757,Z2757⟩,⟨Z3763,Z7760,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7779,(R u1 Z18 1)⟩,⟨Z1153,(R Z4841 u103 103),Z1153,Z1153⟩,⟨(R u40 Z2035 40),(R Z5767 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2772,(R Z7114 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z5281,Z1383,Z1383⟩,⟨Z2217,Z6064,Z2217,Z2217⟩,⟨(R Z2967 u60 60),Z7314,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z495,Z4446,Z495,Z495⟩,⟨(R u29 Z1555 29),(R Z5524 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6408,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3264,Z7526,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4634 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R Z5655 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6681,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3546,(R Z7658 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3857,Z7821,Z35⟩,⟨(R Z1199 u88 88),Z4866,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2053 40),Z5796,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2801,Z7144,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z290 78),Z4235,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1412,Z5427,Z1412,Z1412⟩,⟨Z2243,Z6136,Z2243,Z2243⟩,⟨Z3019,Z7350,Z3019,Z3019⟩⟩,⟨⟨Z557,Z4516,Z557,Z557⟩,⟨(R u93 Z1593 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),(R Z6476 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3299,Z7554,Z3299,Z3299⟩⟩,⟨⟨Z953,(R (R Z4684 u60 60) u124 124),Z953,Z953⟩,⟨(R u40 Z1830 40),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2589 49),Z6949,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,(R Z7684 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,Z7851,(R u65 Z71 65)⟩,⟨(R u29 Z1267 29),(R (R Z4902 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2154,(R Z5824 u103 103),Z2154,Z2154⟩,⟨Z2840,Z7210,Z2840,Z2840⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨(R u29 Z1477 29),(R Z5465 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6216,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4548,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5578 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7590,Z3333,Z3333⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4716,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u109 Z1906 109),(R (R Z5722 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7004,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3645,Z7714,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4020 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z5253,Z1345,Z1345⟩,⟨Z2183,(R (R Z5860 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2868,Z7256,Z2868,Z2868⟩⟩,⟨⟨(R u40 Z369 40),Z4386,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u29 Z1504 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6284,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R Z7503 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨Z1749,Z5616,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7636 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1111,Z4799,Z1111,Z1111⟩,⟨(R Z1972 u104 104),Z5743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2714 113),Z7084,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,Z7740,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,Z7783,(R u65 Z22 65)⟩,⟨Z1160,Z4848,Z1160,Z1160⟩,⟨(R u40 Z2039 40),Z5777,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2776,Z7119,Z2776,Z2776⟩⟩,⟨⟨Z263,Z4210,Z263,Z263⟩,⟨Z1389,(R (R Z5295 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨Z2982,Z7330,Z2982,Z2982⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4459 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3272,Z7534,Z3272,Z3272⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z5662,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6696,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7669 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z7828,(R u1 Z43 1)⟩,⟨Z1209,(R Z4878 u103 103),Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z5803,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,Z7161,Z2810,Z2810⟩⟩,⟨⟨Z296,(R (R Z4244 u60 60) u124 124),Z296,Z296⟩,⟨(R u12 Z1419 12),Z5433,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2253,Z6156,Z2253,Z2253⟩,⟨Z3042,Z7356,Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),(R Z4523 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨Z2435,(R Z6492 u88 88),Z2435,Z2435⟩,⟨Z3306,Z7558,Z3306,Z3306⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4698 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u68 Z1848 68),(R (R Z5699 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2603 113),(R Z6972 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,Z7688,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2159,Z2159⟩,⟨(R u40 Z2846 40),(R Z7227 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z348 u103 103),Z4350,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6240,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,Z7394,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z714 78),Z4555,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5585 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3366,Z7604,Z3366,Z3366⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4724 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1937 40),(R Z5726 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7017,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3675,Z7722,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4034,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨Z2187,(R (R Z5867 u60 60) u124 124),Z2187,Z2187⟩,⟨(R (R Z2889 u88 88) u104 104),Z7264,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R Z4410 u60 60) u124 124),Z406,Z406⟩,⟨(R u93 Z1527 93),Z5502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R Z6356 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3234,(R Z7508 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4608,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1761,Z5623,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6636,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7642 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1131,Z4821,Z1131,Z1131⟩,⟨(R Z1976 u104 104),(R (R Z5747 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2734,Z7089,Z2734,Z2734⟩,⟨Z3729,Z7751,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7787,(R u65 Z26 65)⟩,⟨Z1173,Z4853,Z1173,Z1173⟩,⟨(R u40 Z2043 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2783,Z7128,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z281 78),Z4219,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,(R (R Z5307 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨(R Z2993 u124 124),(R Z7336 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4470,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1569 29),(R Z5534 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3279,Z7538,Z3279,Z3279⟩⟩,⟨⟨(R Z907 u20 20),(R Z4648 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨Z2575,Z6712,Z2575,Z2575⟩,⟨Z3574,(R Z7674 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,Z7834,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1216,Z4884,Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z5810,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z7174,Z2820,Z2820⟩⟩,⟨⟨Z310,Z4252,Z310,Z310⟩,⟨(R u84 Z1441 84),Z5439,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2263 u60 60),Z6180,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3047 u124 124),Z7364,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4534,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u16 Z1625 16),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2467,Z6512,Z2467,Z2467⟩,⟨(R Z3313 u124 124),(R Z7575 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4706,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1858,(R Z5709 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6983,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,Z7696,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3999,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1316,(R (R Z5232 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2166,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2166,Z2166⟩,⟨Z2853,(R Z7232 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4358 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),(R Z5473 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6248 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3180,Z7490,Z3180,Z3180⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4563,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5594,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z7621,Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1076 93),Z4730,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z5730 u103 103),Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R Z7041 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3691,Z7731,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4039 u60 60) u124 124),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1359,(R (R Z5265 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2197,Z5871,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z7282,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R Z5513 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6376,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,Z7512,Z3245,Z3245⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4614,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1770,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6652,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,(R Z7647 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z1143 u88 88),Z4827,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1984 40),Z5752,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2749,Z7093,Z2749,Z2749⟩,⟨Z3738,Z7755,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,Z7796,(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z4858,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2049 40),(R Z5790 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2787,Z7138,Z2787,Z2787⟩⟩,⟨⟨Z286,Z4227,Z286,Z286⟩,⟨Z1408,Z5419,Z1408,Z1408⟩,⟨Z2239,Z6120,Z2239,Z2239⟩,⟨Z2997,(R Z7342 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z551,(R (R Z4503 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1583 93),Z5542,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R Z6456 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3292,Z7550,Z3292,Z3292⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4664 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1823 40),Z5676,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2579 49),Z6930,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R Z7678 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7842,(R u65 Z67 65)⟩,⟨(R Z1224 u20 20),Z4896,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2136,(R (R Z5815 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z7205,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z325,Z4328,Z325,Z325⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2279,Z6196,Z2279,Z2279⟩,⟨Z3051,Z7379,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4543 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5569 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6525,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩,⟨⟨Z988,(R (R Z4711 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1865 u104 104),(R Z5717 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2617 113),Z6994,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,Z7702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R (R Z5244 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2177,(R (R Z5854 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2858,Z7248,Z2858,Z2858⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4366,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5482 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z6268,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,Z7497,Z3195,Z3195⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4583,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1733,(R (R Z5605 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6576,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7625,Z3463,Z3463⟩⟩,⟨⟨Z1095,(R Z4776 u103 103),Z1095,Z1095⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z7066,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3708,Z7736,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z218,Z4046,Z218,Z218⟩,⟨Z1369,(R (R Z5274 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2210,Z6048,Z2210,Z2210⟩,⟨Z2942,Z7309,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z475 12),Z4434,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1535 93),Z5520,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6392,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3259,Z7517,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4619,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1786,Z5646,Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z6668,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R Z7654 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z1147 u88 88),Z4834,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2031 40),(R Z5762 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2762,Z7106,Z2762,Z2762⟩,⟨Z3765,Z7761,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7780,(R u65 Z19 65)⟩,⟨Z1154,Z4844,Z1154,Z1154⟩,⟨(R u40 Z2036 40),(R (R Z5771 u60 60) u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2773,(R Z7115 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z4200,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1384,(R (R Z5282 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨(R Z2970 u60 60),Z7319,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u78 Z502 78),Z4450,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1556 29),Z5526,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6412,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3266,Z7528,Z3266,Z3266⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4636 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z5658,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6683,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R Z7659 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7822,(R u1 Z40 1)⟩,⟨Z1203,Z4869,Z1203,Z1203⟩,⟨(R u40 Z2054 40),Z5798,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2803,Z7152,Z2803,Z2803⟩⟩,⟨⟨(R u78 Z291 78),Z4239,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1413,(R (R Z5428 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u12 Z2246 12),Z6148,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3023 u60 60),Z7351,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z558,Z4518,Z558,Z558⟩,⟨(R u93 Z1594 93),Z5550,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),(R Z6480 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3300,Z7555,Z3300,Z3300⟩⟩,⟨⟨(R Z957 u20 20),Z4686,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,Z5688,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R Z7685 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3889,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2156,Z2156⟩,⟨Z2841,Z7212,Z2841,Z2841⟩⟩,⟨⟨Z340,(R Z4338 u103 103),Z340,Z340⟩,⟨(R u29 Z1483 29),Z5466,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6224,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7387,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z4550,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5580,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6541,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,Z7591,Z3335,Z3335⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4718,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1920 u103 103),Z5723,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u20 20),Z7006,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3649,Z7715,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,(R (R Z5255 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2184,(R (R Z5861 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2871,Z7258,Z2871,Z2871⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4392 u103 103),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u29 Z1505 29),Z5494,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6288,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3208,(R Z7505 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z768,Z4603,Z768,Z768⟩,⟨Z1755,Z5620,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7638 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z1114,(R (R Z4810 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R (R Z5744 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2719 113),Z7085,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,Z7748,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7784,(R u65 Z23 65)⟩,⟨Z1167,Z4850,Z1167,Z1167⟩,⟨(R u40 Z2040 40),Z5778,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2780,Z7124,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z275 78),Z4211,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1394,(R (R Z5300 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2224,Z6088,Z2224,Z2224⟩,⟨Z2989,Z7331,Z2989,Z2989⟩⟩,⟨⟨Z512,(R (R Z4460 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2384 45),Z6432,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3273,Z7535,Z3273,Z3273⟩⟩,⟨⟨Z883,(R Z4642 u103 103),Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z5664 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6700,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7671 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7831,(R u1 Z44 1)⟩,⟨Z1210,(R Z4879 u103 103),Z1210,Z1210⟩,⟨(R u109 Z2110 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z7162,Z2815,Z2815⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨(R u12 Z1425 12),Z5434,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),Z6164,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3043,Z7360,Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),(R Z4524 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1617,(R Z5560 u103 103),Z1617,Z1617⟩,⟨(R u40 Z2452 40),Z6496,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3310,Z7559,Z3310,Z3310⟩⟩,⟨⟨Z962,(R (R Z4699 u60 60) u124 124),Z962,Z962⟩,⟨Z1852,Z5701,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6973 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,Z7690,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2160,Z2160⟩,⟨Z2847,(R Z7228 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z349 u103 103),Z4354,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z6244,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3169,Z7396,Z3169,Z3169⟩⟩,⟨⟨(R u78 Z715 78),Z4556,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z7612,Z3382,Z3382⟩⟩,⟨⟨Z1042,(R (R Z4726 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u40 Z1940 40),(R Z5727 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2660,Z7024,Z2660,Z2660⟩,⟨Z3684,Z7723,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4035,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2188,Z5868,Z2188,Z2188⟩,⟨(R (R Z2890 u88 88) u104 104),Z7275,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4411 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6360,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3235,(R Z7509 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4610 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1762,(R Z5626 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6640,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7643 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1140,Z4822,Z1140,Z1140⟩,⟨(R u40 Z1978 40),Z5748,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2742,Z7090,Z2742,Z2742⟩,⟨Z3733,Z7752,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,Z7789,(R u65 Z27 65)⟩,⟨Z1190,Z4854,Z1190,Z1190⟩,⟨(R u40 Z2044 40),Z5785,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2784,Z7130,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z282 78),Z4220,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1403,(R (R Z5310 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2236,Z6113,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R Z7339 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z528,Z4479,Z528,Z528⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6448,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3280,Z7546,Z3280,Z3280⟩⟩,⟨⟨Z908,Z4659,Z908,Z908⟩,⟨(R u40 Z1819 40),(R Z5672 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2576 49),Z6887,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R Z7675 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,Z7835,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1217,(R (R Z4886 u60 60) u124 124),Z1217,Z1217⟩,⟨(R u109 Z2122 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,Z7187,Z2822,Z2822⟩⟩,⟨⟨Z320,Z4314,Z320,Z320⟩,⟨(R u84 Z1444 84),Z5441,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,Z6184,Z2269,Z2269⟩,⟨(R Z3048 u124 124),Z7368,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4535,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1628,(R Z5564 u103 103),Z1628,Z1628⟩,⟨Z2473,Z6516,Z2473,Z2473⟩,⟨(R Z3315 u124 124),(R Z7576 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u84 Z970 84),Z4707,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u68 Z1859 68),Z5710,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2614 113),Z6986,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,Z7698,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4002,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨Z2171,(R (R Z5840 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u40 Z2854 40),(R Z7235 u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z353,(R (R Z4359 u60 60) u124 124),Z353,Z353⟩,⟨(R u93 Z1493 93),Z5475,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6252,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3181,Z7492,Z3181,Z3181⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4578 u60 60) u124 124),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7622,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨(R u84 Z2670 84),Z7052,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3694,Z7732,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R Z4040 u60 60) u124 124),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨Z2198,(R (R Z5872 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5515,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2356 109),Z6380,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3246,Z7513,Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4615,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1773,Z5638,Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R Z7648 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z1144 u88 88),Z4829,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1987 40),(R (R Z5758 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2750,Z7094,Z2750,Z2750⟩,⟨Z3739,Z7756,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3850,Z7818,(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),(R Z4860 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2050 40),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2795,Z7139,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z287 78),Z4231,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨Z2240,(R Z6124 u88 88),Z2240,Z2240⟩,⟨(R Z2998 u124 124),Z7344,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z554,(R (R Z4504 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1590 93),(R Z5543 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z6460 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,Z7551,Z3293,Z3293⟩⟩,⟨⟨(R u84 Z924 84),Z4667,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u40 Z1824 40),(R (R Z5677 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2586 49),Z6931,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,(R Z7680 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7843,(R u65 Z68 65)⟩,⟨(R Z1226 u20 20),Z4897,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2145,(R Z5818 u103 103),Z2145,Z2145⟩,⟨(R Z2837 u103 103),Z7206,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z328,Z4330,Z328,Z328⟩,⟨(R u29 Z1470 29),Z5460,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2289 u124 124),Z6200,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3105,Z7380,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4544 u60 60) u124 124),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R Z1654 u88 88),Z5573,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6528,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3320,Z7586,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4712 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1873 45),Z5719,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2626,Z6995,Z2626,Z2626⟩,⟨Z3641,Z7703,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨Z2178,Z5856,Z2178,Z2178⟩,⟨(R u40 Z2859 40),Z7251,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 Z363 40),Z4370,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1500,(R Z5484 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,Z7498,Z3198,Z3198⟩⟩,⟨⟨Z724,(R Z4591 u103 103),Z724,Z724⟩,⟨Z1735,(R Z5609 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z7629,Z3465,Z3465⟩⟩,⟨⟨Z1096,Z4779,Z1096,Z1096⟩,⟨Z1969,(R (R Z5740 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2705,Z7067,Z2705,Z2705⟩,⟨Z3710,Z7737,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4047,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z5278,Z1370,Z1370⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z2946,Z7310,Z2946,Z2946⟩⟩,⟨⟨(R Z484 u14 14),Z4435,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5521,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2360 109),Z6396,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7522,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4623 u103 103),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1788,(R (R Z5647 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6672,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,(R Z7655 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1148,(R (R Z4835 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u40 Z2032 40),(R Z5763 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2763,(R Z7109 u88 88),Z2763,Z2763⟩,⟨Z3767,Z7776,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27980 ok27980)
