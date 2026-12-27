import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s34997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 9076680864566774104072) (lf 57349)) (node (lf 1286173) (lf 11543273516) (lf 8560226107782356140102) (lf 1286173)) (node (lf 135802505322663) (lf 9298059819944828796958) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 1130504670935449612) (lf 7986667591) (lf 7986667591))) (node (node (lf 40134926082057) (lf 3277089) (lf 8781388847497343172622) (lf 40134926082057)) (node (lf 1368103) (lf 688163) (lf 1368103) (lf 1368103)) (node (lf 2056363) (lf 819749695819005996) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1071941933532561430) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3457359) (lf 1044926379994693664) (lf 10671480971)) (node (lf 59926403964941) (lf 810731501447970840) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 140748629696550) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984211) (lf 963859940656201752) (lf 9076689887159191650340) (lf 47832446984211)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1053954476615417994) (lf 1135017065582329928) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040935598) (lf 1108015261108060268) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 1335443) (lf 17248813248) (lf 9003083039456151584776) (lf 1335443)) (node (lf 1302559) (lf 12080930868) (lf 9076870068527682142312) (lf 1302559)) (node (lf 4362543159) (lf 7379472340983537303592) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 738675560569667598) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 11342651529) (lf 3391789) (lf 1153049057485979662) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 5829873772398985314328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 138004279394336) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1712269) (lf 3490145) (lf 1098986069003108384) (lf 1712269)) (node (lf 103915460010125) (lf 9298023787849274884120) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839069255) (lf 123157382692916) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 140749837656120) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532435) (lf 864780749122306076) (lf 1153052357497307172) (lf 118208171532435)) (node (lf 101716973740181) (lf 900805693018800156) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510062301381) (lf 14362001492) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679253) (lf 8559928836122088685576) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 1071933684510359564) (lf 11074084997)) (node (lf 53328528793625) (lf 1008911876090257472) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (node (lf 794649) (lf 1098963530759962638) (lf 794649) (lf 794649))) (node (node (lf 42333143932939) (lf 3473719) (lf 9076861015148939018260) (lf 42333143932939)) (node (lf 10920940896786378424328) (lf 7526983234382605828120) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 516151) (lf 7527091332868290822190) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 891802890870751259) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465171) (lf 3424633) (lf 140753058463776) (lf 29139004465171)) (node (lf 11745452175) (lf 6198817663272125448220) (lf 11745452175) (lf 11745452175)) (node (lf 7047028807) (lf 12214501430) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 1044943975603830854) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143619768329) (lf 756691603313459230) (lf 1153052357631524902) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 7084306415907579953182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449665551) (lf 1130485978969063432) (lf 7449665551) (lf 7449665551)) (node (lf 7986896983) (lf 891787497707929608) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764852231) (lf 3211543) (lf 1153052355886694412) (lf 4764852231)) (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 112161460944936) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 11611119757) (lf 3178821) (lf 8560181045397803286550) (lf 11611119757)) (node (lf 15637881001) (lf 7084324427007554584600) (lf 15637881001) (lf 15637881001)) (node (lf 1441187619047669792) (lf 1008901980485746734) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339658901) (lf 3506559) (lf 1153012775078117412) (lf 99516339658901)) (node (lf 1417385) (lf 7379472334386467536924) (lf 1417385) (lf 1417385)) (node (lf 128107132035271) (lf 963875879145603136) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 140754334384208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094462601) (lf 1008893184392585246) (lf 1153056756886061112) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 974953) (lf 7674593206973476683784) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 9076689871766028861448) (lf 1106053)) (node (lf 33537050976269) (lf 864786790463569966) (lf 1153049061244076102) (lf 33537050976269)) (node (lf 9076653869361651925158) (lf 9298077834343338311710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 1044920335097200652) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 79791760605869319544422404) (lf 3260709) (lf 8781397854696597929998) (lf 79791760605869319544422404)) (node (lf 30239724199943) (lf 1008923970718318659) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575925) (lf 864785692092792876) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 140747891458070) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745353871) (lf 3293523) (lf 882806686598234144) (lf 11745353871)) (node (lf 11068532865973856059404) (lf 9297969744653746339864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 97926681115943860034904130) (lf 7896107282434980642868) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 891813891691561016) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 9002947946860493013028) (lf 84023517546404981246148614)) (node (lf 64324987412517) (lf 7379517370382741323804) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132727140421) (lf 9298167929425630068808) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 872488965) (lf 3195139) (lf 6051171644292049518604) (lf 872488965)) (node (lf 10551816850933027127310) (lf 100066497560630) (lf 1153052362329145452) (lf 10551816850933027127310)) (node (lf 35737953542185) (lf 95668786282536) (lf 35737953542185) (lf 35737953542185)) (node (lf 712789) (lf 1130504671069667342) (lf 712789) (lf 712789))) (node (node (lf 7379454317793297612932) (lf 3408175) (lf 9076870019049658892302) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 7084252369413516525592) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 11543412780) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 134150821412896) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 3195235) (lf 1044943972181000224) (lf 1543675923)) (node (lf 25841409253391) (lf 918817892505059352) (lf 25841409253391) (lf 25841409253391)) (node (lf 963880284776317062) (lf 7527136373262611120182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 1130517868833275972) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782145159) (lf 85767544659996) (lf 8707691956389057855526) (lf 118209782145159)) (node (lf 134702322573461) (lf 8265060165114212745244) (lf 134702322573461) (lf 134702322573461)) (node (lf 130305886822541) (lf 16912449620) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852564533) (lf 6789068426640514777096) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 7674584201973245181964) (lf 13221601413)) (node (lf 53330676293661) (lf 13087801408) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107875993) (lf 7896071247040891846696) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 738675560972320788) (lf 761883) (lf 761883))) (node (node (lf 9887652997285959254020) (lf 3440955) (lf 891795194289324054) (lf 9887652997285959254020)) (node (lf 12416524455) (lf 86871619387416) (lf 12416524455) (lf 12416524455)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 936838892849070116) (lf 1925283) (lf 1925283))) (node (node (lf 46731190542357) (lf 3375485) (lf 140753326932000) (lf 46731190542357)) (node (lf 16040452263) (lf 711654508668895260) (lf 16040452263) (lf 16040452263)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1071965573368102982) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 810734798842003486) (lf 8781587028970692018232) (lf 1677910025)) (node (lf 1499191) (lf 92369580261406) (lf 1499191) (lf 1499191)) (node (lf 1504262753647902734) (lf 747682759421771784) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986667575) (lf 1107960283042938888) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 828740400520101902) (lf 9597689991)) (node (lf 55528894308389) (lf 112163272949836) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564861) (lf 11274977320) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 140754333892628) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112710479093893) (lf 3293509) (lf 9076861016248450646038) (lf 112710479093893)) (node (lf 1400875) (lf 6641611576436974796824) (lf 1400875) (lf 1400875)) (node (lf 12953559225) (lf 123156980039726) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645))) (node (node (lf 702645114753925252) (lf 734173610880778264) (lf 8781478931584518651940) (lf 702645114753925252)) (node (lf 1466419) (lf 94568469331996) (lf 1466419) (lf 1466419)) (node (lf 114912455598217) (lf 8265105220901695832128) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 1130534363923857512) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101165338640532) (lf 13087522846) (lf 8781541999571487998020) (lf 101165338640532)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 1153012773199069192) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1597573) (lf 25636552766) (lf 8707908112678497615880) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 11678277678) (lf 1153052359779008582) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 1134993975838146590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1071941932861472780) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11342520455) (lf 3211559) (lf 8781532962685419290638) (lf 11342520455)) (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 101158828113947) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722761) (lf 3277145) (lf 1062950674377408544) (lf 9597722761)) (node (lf 15906218155) (lf 8264961083723387158552) (lf 15906218155) (lf 15906218155)) (node (lf 125907840344261) (lf 918833285667848244) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1044936279022436408) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879251) (lf 1134996726496591896) (lf 8781695104366632828964) (lf 118207768879251)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928820162573) (lf 13690896460) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 140754334629998) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 8781289767206029213708) (lf 1409392645)) (node (lf 999886538786652302) (lf 1008906378532118582) (lf 9076897093423981297774) (lf 999886538786652302)) (node (lf 3825639465) (lf 7527082322370501181480) (lf 3825639465) (lf 3825639465)) (node (lf 712777) (lf 1130512367651176462) (lf 712777) (lf 712777))) (node (node (lf 9597722763) (lf 3277107) (lf 1098959680723746836) (lf 9597722763)) (node (lf 31338833158153) (lf 7895909108658213191704) (lf 31338833158153) (lf 31338833158153)) (node (lf 9298023808193998979228) (lf 123156845821996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106994141370981130044981282) (lf 17180131355) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 140750776483872) (lf 82814444134824463330082835)) (node (lf 61027123585063) (lf 963853888913047576) (lf 61027123585063) (lf 61027123585063)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1130533261996294212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 8707800042780114944038) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 10469670940) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132620) (lf 138553498501216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461493) (lf 6124994647185017716744) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 9076689873965052117004) (lf 7231862348606289805445)) (node (lf 10625756967207516225560) (lf 109964249694280) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7084382990303170461848) (lf 900812290088566824) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810635) (lf 1130504671472320532) (lf 1810635) (lf 1810635))) (node (node (lf 10537246859) (lf 3350935) (lf 6789140491931134230550) (lf 10537246859)) (node (lf 128105521160359) (lf 7084306412609045069848) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292319) (lf 900815588623450158) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069))) (node (node (lf 83418980732527781374738436) (lf 3473789) (lf 140753863868448) (lf 83418980732527781374738436)) (node (lf 96218744414351) (lf 6641584557038233780252) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 140754334302278) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677893641) (lf 878307491057238046) (lf 9076843020541638803512) (lf 1677893641)) (node (lf 31339772698647) (lf 774706002963824670) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 882790748243132424) (lf 6510223433) (lf 6510223433)) (node (lf 135805928259766) (lf 7674584199774221926408) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 1107963581577822222) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 13690830915) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056381) (lf 9298167911833444024360) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1130494776001740822) (lf 8389402717) (lf 8389402717))) (node (node (lf 25840603750411) (lf 3227975) (lf 891802890870751264) (lf 25840603750411)) (node (lf 11745468587) (lf 7527055291976643887128) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231151800) (lf 7527091336166825705524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 810733705035423876) (lf 783709901133471768) (lf 7674728330355460833316) (lf 810733705035423876)) (node (lf 3691405331) (lf 7527055294175667142684) (lf 3691405331) (lf 3691405331)) (node (lf 936859236700815496) (lf 138551351017536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 909419) (lf 1130538761970434152) (lf 909419) (lf 909419))) (node (node (lf 1269787) (lf 918841537642201128) (lf 8781587035567761784900) (lf 1269787)) (node (lf 105015777091735) (lf 100066161770526) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158293) (lf 140747891343368) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072827) (lf 8781478916191355863048) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597575) (lf 17249042656) (lf 1153049057083326472) (lf 1597575)) (node (lf 990878240020267148) (lf 98966985932852) (lf 9076861048134287851600) (lf 990878240020267148)) (node (lf 31339772813337) (lf 9298167906335885885470) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 1130538755796418572) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 110512261111943) (lf 3375401) (lf 8560226076996030562318) (lf 110512261111943)) (node (lf 6715398561535624495238) (lf 1135030259721961539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389107757) (lf 109962706092076) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323032608) (lf 108862053597216) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 14026924169) (lf 3539291) (lf 140749836845088) (lf 14026924169)) (node (lf 15906218149) (lf 864774696976515096) (lf 15906218149) (lf 15906218149)) (node (lf 8412634141899923931268) (lf 1008905279020630068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615582834823) (lf 756694358065217564) (lf 9003074047650059616292) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 8265006121918684200988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947084) (lf 123158993305676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880243) (lf 5239505895649074839560) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8559955859918876213260) (lf 4630683653)) (node (lf 18144022470681) (lf 1135007169977540662) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362543129) (lf 9297969753449839362088) (lf 4362543129) (lf 4362543129)) (node (lf 6510256153) (lf 1062934733740933134) (lf 6510256153) (lf 6510256153))) (node (node (lf 13624500363) (lf 3473717) (lf 7674584206371291693076) (lf 13624500363)) (node (lf 10920724715757726105608) (lf 6198817661073102192664) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4362592287) (lf 810743596075876398) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3309933) (lf 140751447654432) (lf 12013723795)) (node (lf 11142328842320922066958) (lf 117657945423896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 40136939708425) (lf 918834385179476022) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619768341) (lf 10469531676) (lf 8781713119864653971494) (lf 18143619768341)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449747527) (lf 1130481580922486792) (lf 7449747527) (lf 7449747527)) (node (lf 134706416615604) (lf 738665108095631368) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 8781713105571002810380) (lf 2617319431)) (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 864792845495894168) (lf 9298059825442386935848) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093899) (lf 3473729) (lf 8781478923887937257494) (lf 112710479093899)) (node (lf 101716168319113) (lf 7895963151853741735960) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806208975238779568160) (lf 9298059828740921819182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 1107975678689460260) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657363) (lf 3383707) (lf 7674593222366639472676) (lf 86321931657363)) (node (lf 12953444525) (lf 756690504942682140) (lf 12953444525) (lf 12953444525)) (node (lf 7047028745) (lf 7896125303430559924288) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 1130533262801600592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825475609) (lf 963857187447529502) (lf 9076870042139403075640) (lf 3825475609)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 9002749773083725561864) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 7231862345302922264590) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 117658683621460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2056383) (lf 810742496564248620) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701))) (node (node (lf 2080497671) (lf 3375437) (lf 1107975676205760544) (lf 2080497671)) (node (lf 15771984011) (lf 9297942723055982067736) (lf 15771984011) (lf 15771984011)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1098969578946330662) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 864780748853870616) (lf 8560181053094384680996) (lf 30238650343447)) (node (lf 12148170899) (lf 95667980976156) (lf 12148170899) (lf 12148170899)) (node (lf 1044949476249731208) (lf 9298077857433082495048) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909359) (lf 1130534364192292972) (lf 909359) (lf 909359))) (node (node (lf 1286299) (lf 94568939421740) (lf 9076843027138708570180) (lf 1286299)) (node (lf 135802102669463) (lf 105563719991326) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 1130484879725854732) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436585663037500) (lf 7674728314962298044424) (lf 1711436585663037500) (lf 1711436585663037500)))))) (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 7674737322161552801800) (lf 155653)) (node (lf 18143888187405) (lf 13087637548) (lf 8707908146763358076998) (lf 18143888187405)) (node (lf 135802505322647) (lf 918821191039942686) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839052823) (lf 1130511268005314572) (lf 5839052823) (lf 5839052823))) (node (node (lf 9740061028098481635332) (lf 3178789) (lf 9002749776382260445198) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 1335380) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056347) (lf 7896026213243641315372) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130537656955863062) (lf 16980386013) (lf 16980386013))) (node (node (lf 11745222795) (lf 3539279) (lf 1071947978161569824) (lf 11745222795)) (node (lf 59926403915789) (lf 7896017195049270280216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 105565196386356) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 140754334040102) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832447049751) (lf 963853888912908312) (lf 8560226089090658467876) (lf 47832447049751)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 1130538762238869612) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 1597587) (lf 141304157438144) (lf 9076870015751124008968) (lf 1597587)) (node (lf 18144022421519) (lf 1135006073083625524) (lf 9076897090125446414440) (lf 18144022421519)) (node (lf 31339772715033) (lf 8264916056523206393896) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490135177) (lf 3440941) (lf 8781713106670514438158) (lf 13490135177)) (node (lf 1384489) (lf 6198808653873847435288) (lf 1384489) (lf 1384489)) (node (lf 16980123837) (lf 9298077842039919706156) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 129752774836256) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1712265) (lf 3514795) (lf 1107993268392067104) (lf 1712265)) (node (lf 130303739076749) (lf 900803493995544600) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 9298167918430513791028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 140754334187576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488007) (lf 878307490923020316) (lf 1153055656032239652) (lf 100615985488007)) (node (lf 134702591025331) (lf 8265042150715703230492) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306155323589) (lf 1135024762163740756) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 8781289765007005958152) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 1107962482066194444) (lf 13221568645)) (node (lf 53330676293663) (lf 1008913531800387648) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974297) (lf 7379562412976084877352) (lf 101717107974297) (lf 101717107974297)) (node (lf 598041) (lf 1130537656418992142) (lf 598041) (lf 598041))) (node (node (lf 24740957888517) (lf 3277113) (lf 1153051256911921172) (lf 24740957888517)) (node (lf 11342766245) (lf 711652309645639704) (lf 11342766245) (lf 11342766245)) (node (lf 4228243487) (lf 819750795330633774) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515))) (node (node (lf 46731190509587) (lf 3449251) (lf 1071986461069115424) (lf 46731190509587)) (node (lf 16040452267) (lf 6346391615862070296604) (lf 16040452267) (lf 16040452267)) (node (lf 4899528713) (lf 8265105215404137693238) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 1130531063107223622) (lf 16040943787) (lf 16040943787))) (node (node (lf 31338296188951) (lf 774706001822973982) (lf 8781541992974418231352) (lf 31338296188951)) (node (lf 9002839869819446395028) (lf 7379454321087469649950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1504262754050588742) (lf 85221278220296) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 974935) (lf 1044909887320227848) (lf 974935) (lf 974935)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 6051198666989325418510) (lf 2617434119)) (node (lf 1466531) (lf 112155823800355) (lf 1466531) (lf 1466531)) (node (lf 516139) (lf 9298077839840896450600) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1098963531162615828) (lf 1728667) (lf 1728667))) (node (node (lf 13758603405) (lf 3195205) (lf 8560226081394077073430) (lf 13758603405)) (node (lf 15637749897) (lf 774702704428941336) (lf 15637749897) (lf 15637749897)) (node (lf 1441187618913452064) (lf 11677630510) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7852564517) (lf 882796796832153638) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190661) (lf 3539327) (lf 7305739405685070168100) (lf 99516071190661)) (node (lf 1581229) (lf 774704903452196892) (lf 1581229) (lf 1581229)) (node (lf 114912455614601) (lf 1008911876090396736) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 1062977065811017832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094446217) (lf 1008913529518686238) (lf 7674737355146901635140) (lf 101715094446217)) (node (lf 93696104730989123407855638) (lf 7527082316872943042590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933395) (lf 1130533257969762312) (lf 5704933395) (lf 5704933395)) (node (lf 7986815033) (lf 8560036922513145774088) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 1153030365385375752) (lf 1138821)) (node (lf 51129237020685) (lf 963865983540813870) (lf 8781713137456840015942) (lf 51129237020685)) (node (lf 9076653869361651925142) (lf 963857187447930910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9740205152083657170950) (lf 3309861) (lf 1153022669206519822) (lf 9740205152083657170950)) (node (lf 56628540203047) (lf 14362001443) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 140754333909014) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911371) (lf 3375445) (lf 891813885987192864) (lf 96217938911371)) (node (lf 11068532865973856010252) (lf 7084369463003828371480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 97926090784102505085681668) (lf 8265042163909842763828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 1130512370469748792) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546408279848181766) (lf 10200834072) (lf 9076734923155465437220) (lf 84023517546408279848181766)) (node (lf 33538930286629) (lf 819740899725983772) (lf 33538930286629) (lf 33538930286629)) (node (lf 59928820162629) (lf 138551887888456) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 1108016358136594459) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7674485122781442850828) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 100061195821110) (lf 9076897092324469669996) (lf 10551816850382935736334)) (node (lf 35737953542169) (lf 6715425583125804515368) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272585) (lf 882790748645785614) (lf 6510272585) (lf 6510272585))) (node (node (lf 1138699) (lf 3457327) (lf 828743699054985236) (lf 1138699)) (node (lf 31338833174537) (lf 7379400274593406222360) (lf 31338833174537) (lf 31338833174537)) (node (lf 12684992669) (lf 1135001672419541036) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 135247849324571) (lf 827459) (lf 827459))) (node (node (lf 3422724115) (lf 3309923) (lf 1062958370958917664) (lf 3422724115)) (node (lf 61026049810471) (lf 8265060162915189489688) (lf 61026049810471) (lf 61026049810471)) (node (lf 1035937878814244998) (lf 864791189650931766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 1044942876092203076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6715326495144419672198) (lf 963856087935901724) (lf 8781478932684030279718) (lf 6715326495144419672198)) (node (lf 103916265447589) (lf 112160655638556) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132676) (lf 123159664394326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852433461) (lf 8559955857719852957704) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 7674593209172499939340) (lf 11074183301)) (node (lf 53330676293657) (lf 1135012670153392192) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 8265006128515753967656) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558296054108602394) (lf 747682760227078164) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 9887797112474035109892) (lf 3473723) (lf 1071939182068498454) (lf 9887797112474035109892)) (node (lf 11342766217) (lf 9297870665461944008728) (lf 11342766217) (lf 11342766217)) (node (lf 12953575599) (lf 864786791604420654) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 1130517866685792292) (lf 1990851) (lf 1990851))) (node (node (lf 46732801155093) (lf 3391869) (lf 1108016358136594464) (lf 46732801155093)) (node (lf 12819226767) (lf 8264852999531353325596) (lf 12819226767) (lf 12819226767)) (node (lf 44535120437257) (lf 138550679928886) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 1130534361642156102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18143619751945) (lf 819744752982736926) (lf 9076734934150581715000) (lf 18143619751945)) (node (lf 31339772796967) (lf 9297915704756752678942) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 135805995245751) (lf 140746615422984) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 936826793187606542) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 963882476215304259) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548467) (lf 1134999473396285480) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 85222217744406) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3342661) (lf 1153051257046138902) (lf 112711552966797)) (node (lf 3154485291) (lf 6715398552731947221016) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728441) (lf 9298167915131978907694) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 936839992360697894) (lf 15638241477) (lf 15638241477))) (node (node (lf 810733705035423890) (lf 711652308504789016) (lf 9002839860469435924516) (lf 810733705035423890)) (node (lf 3691421747) (lf 9297933718055750565916) (lf 3691421747) (lf 3691421747)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 1099005862830047336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828746454143238280) (lf 1134996726899245086) (lf 9002902928456405270596) (lf 828746454143238280)) (node (lf 101717107957911) (lf 819741999237611550) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089988771729391762) (lf 1130537656016338952) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 958521) (lf 7674674271766769500168) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1138823) (lf 25636487230) (lf 8781695088973470040072) (lf 1138823)) (node (lf 103914386137229) (lf 1135002771931029550) (lf 9076843033735778336848) (lf 103914386137229)) (node (lf 1515577) (lf 8265105202209998159902) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1130534357749841932) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13490004103) (lf 3260711) (lf 7674737325460087685134) (lf 13490004103)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094074909) (lf 900814489111822380) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 101165472088096) (lf 1843297) (lf 1843297))) (node (node (lf 1171597) (lf 3359067) (lf 1071957873766367264) (lf 1171597)) (node (lf 130303739125901) (lf 100065759117336) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713432342661) (lf 8265060178308352278580) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 87421443301511) (lf 734173611149213724) (lf 9003056033251550101540) (lf 87421443301511)) (node (lf 64324987297813) (lf 7379562406379015110684) (lf 64324987297813) (lf 64324987297813)) (node (lf 59928551661581) (lf 1135019264605585484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 9076437672385918910476) (lf 2483134469)) (node (lf 999903581552459926) (lf 12215148598) (lf 1153055660998295662) (lf 999903581552459926)) (node (lf 3825639449) (lf 810740297540993064) (lf 3825639449) (lf 3825639449)) (node (lf 712729) (lf 1130517865209397262) (lf 712729) (lf 712729))) (node (node (lf 11476770955) (lf 3375413) (lf 1107966880112705556) (lf 11476770955)) (node (lf 57728185999397) (lf 8264843990133075312664) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564735) (lf 138550008840236) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 17181138976) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3309929) (lf 1044949469739221024) (lf 10134659219)) (node (lf 61026049777679) (lf 10201235480) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 7896107283534492270646) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 1130534361507938372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900678) (lf 1008892084880957468) (lf 8707908129171172032550) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 1134992876326518812) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854107422429315212) (lf 698134917183275016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554908754148) (lf 7305586267904576503816) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1105927) (lf 3244303) (lf 8781587004781436207116) (lf 1105927)) (node (lf 10625756967207516209176) (lf 963880282359513160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 864792845495992488) (lf 7896107275837910876200) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413))) (node (node (lf 11610988683) (lf 3375425) (lf 7305649325995941199894) (lf 11610988683)) (node (lf 12416524453) (lf 7379454317788934766616) (lf 12416524453) (lf 12416524453)) (node (lf 12819226783) (lf 7896107279136445759534) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840616371656237074) (lf 3506557) (lf 140753998102560) (lf 83418980840616371656237074)) (node (lf 105015105872015) (lf 7084306414808068325404) (lf 105015105872015) (lf 105015105872015)) (node (lf 7047094345) (lf 109964048269376) (lf 7047094345) (lf 7047094345)) (node (lf 13429788191944845590604) (lf 1044949473161969744) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3825410069) (lf 918821190502998046) (lf 9003074058645175894072) (lf 3825410069)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513262256791060552) (lf 1130511267736879112) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805928128694) (lf 8560027915313891016712) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 140747018076174) (lf 11208351879)) (node (lf 99517413531813) (lf 13691805772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564851) (lf 138549740404776) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1130504671606538262) (lf 6510321693) (lf 6510321693))) (node (node (lf 2080497675) (lf 3260743) (lf 936838887815544864) (lf 2080497675)) (node (lf 11611234443) (lf 783709903683698712) (lf 11611234443) (lf 11611234443)) (node (lf 565315) (lf 819754093865517108) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 810737553325326360) (lf 8560172045895129923620) (lf 1237015)) (node (lf 7717969971) (lf 783712102706954268) (lf 7717969971) (lf 7717969971)) (node (lf 8560226109437932765320) (lf 7896125307828606435400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960495) (lf 140753058881640) (lf 7449960495) (lf 7449960495))) (node (node (lf 237595) (lf 1008898686447255592) (lf 8707908145663846449220) (lf 237595)) (node (lf 135802505339063) (lf 7379562407478526738462) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852433477) (lf 140754333794312) (lf 7852433477) (lf 7852433477)) (node (lf 2056435) (lf 9076626821371245559816) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204363) (lf 17249042624) (lf 8781713103371979554824) (lf 1204363)) (node (lf 990895282651873428) (lf 98961684193332) (lf 8781713156148537688168) (lf 990895282651873428)) (node (lf 3825655861) (lf 138549069316126) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 140754333827084) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10268778629) (lf 3424553) (lf 8707800029585975410702) (lf 10268778629)) (node (lf 8486322024707362447522) (lf 16912769148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 138001997414432) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1712271) (lf 3318163) (lf 891820483057057824) (lf 1712271)) (node (lf 12684992653) (lf 7896071238244798824472) (lf 12684992653) (lf 12684992653)) (node (lf 1026930679425286276) (lf 12080283700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1130534360702631992) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879239) (lf 783715955829489692) (lf 9076861023945032040484) (lf 118207768879239)) (node (lf 93091568007182266614972436) (lf 105563585773596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100344827939107644646129676) (lf 9298167931624653324364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056519836713138) (lf 630578716770140168) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 828739301008474124) (lf 4630814725)) (node (lf 35736342749213) (lf 918841539252813888) (lf 35736342749213) (lf 35736342749213)) (node (lf 3825541145) (lf 7379517376979811090472) (lf 3825541145) (lf 3825541145)) (node (lf 696393) (lf 1130533258372415502) (lf 696393) (lf 696393))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 9002839851673342902292) (lf 7453250302387237781643)) (node (lf 10920940896786378440740) (lf 6715326495137909162008) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 532543) (lf 98967723868206) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 828752501791981604) (lf 1876131) (lf 1876131))) (node (node (lf 14161207443) (lf 3285391) (lf 1071984262045827104) (lf 14161207443)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416071) (lf 112162400469046) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 1134996726765027356) (lf 9076861025044543668262) (lf 13745439023113)) (node (lf 134702322458773) (lf 9298167905236374257692) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436399631) (lf 698139315229851656) (lf 5436399631) (lf 5436399631)) (node (lf 138554908639412) (lf 747672307484590088) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 9076861010750892507148) (lf 4764803079)) (node (lf 417827) (lf 13422362659) (lf 417827) (lf 417827)) (node (lf 864792845361676440) (lf 918826688598081576) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 1130531059751780372) (lf 2056415) (lf 2056415))) (node (node (lf 10537246853) (lf 3506497) (lf 1153022669743390742) (lf 10537246853)) (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047702584) (lf 8265060175009817395246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 140748495478820) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190675) (lf 3408255) (lf 8560036937906308562980) (lf 99516071190675)) (node (lf 1433773) (lf 8264898035527627112476) (lf 1433773) (lf 1433773)) (node (lf 114912455614661) (lf 8265060184905422045248) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 1130534362313244752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 963859941058854942) (lf 1153052358839484472) (lf 3825410057)) (node (lf 34638307581975) (lf 7379481342685233922078) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 7986913385) (lf 1153011673687425032) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 117653516222531) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466539) (lf 7896017206044386557996) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1044920335768289302) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154239495) (lf 3391821) (lf 140748494503968) (lf 3154239495)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1614019) (lf 9297978767246163886132) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 864774695835664408) (lf 8707755005684329529380) (lf 47830836387863)) (node (lf 16308936883) (lf 9297942725255005323292) (lf 16308936883) (lf 16308936883)) (node (lf 630859) (lf 963880277192114248) (lf 630859) (lf 630859)) (node (lf 16040935654) (lf 1099008061853302892) (lf 16040935654) (lf 16040935654))) (node (node (lf 1302683) (lf 963864884028997667) (lf 9003074065242245660740) (lf 1302683)) (node (lf 100617327796375) (lf 900806792530427934) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 85221546655756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711436585662906428) (lf 8560172030501967134728) (lf 1711436585662906428) (lf 1711436585662906428)))))) (node (node (node (node (node (lf 155659) (lf 139104664527037) (lf 8560181037701221892104) (lf 155659)) (node (lf 33537319477261) (lf 1135001675037114412) (lf 8781695123058330501190) (lf 33537319477261)) (node (lf 135801968320663) (lf 8265060166213724373022) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1130512367516958732) (lf 7986667543) (lf 7986667543))) (node (node (lf 9740205143286557491204) (lf 3195173) (lf 9076536752677232869390) (lf 9740205143286557491204)) (node (lf 56628003282983) (lf 688195) (lf 56628003282983) (lf 56628003282983)) (node (lf 9224227824150015983770) (lf 8264961094718503436332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1107970730551590934) (lf 15101304989) (lf 15101304989))) (node (node (lf 10671480967) (lf 3244369) (lf 1107976775717404704) (lf 10671480967)) (node (lf 11068316684945203691532) (lf 8264952076524132401176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 46734412161093) (lf 9298023803242437673012) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 84022336846697872777953286) (lf 1008895936929988632) (lf 8707800041680603316260) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388921925) (lf 117661166649416) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 140753326931995) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1153052355618258952) (lf 7158066364012550996100)) (node (lf 34636696838159) (lf 864791194952532022) (lf 1153055660595642472) (lf 34636696838159)) (node (lf 3825655849) (lf 94569274638376) (lf 3825655849) (lf 3825655849)) (node (lf 6510272597) (lf 1130494775464869902) (lf 6510272597) (lf 6510272597))) (node (node (lf 13490266249) (lf 3457325) (lf 9076861011850404134926) (lf 13490266249)) (node (lf 31338833174565) (lf 6420169582758764707864) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 963864884029325356) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 130852286480416) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 114358739894408) (lf 3539297) (lf 140750642249760) (lf 114358739894408)) (node (lf 8707709974640019669132) (lf 8265042148516679974936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118210990497927) (lf 138550545711156) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 918841536836894748) (lf 7674674288259443916838) (lf 118208171532423)) (node (lf 99517816152213) (lf 109961632350236) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724033677) (lf 15033172052) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 1152999579059339272) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 140746883858444) (lf 10000375941)) (node (lf 35736342732825) (lf 12886237248) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 7527136365566029725736) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792315561036808216) (lf 140754333843470) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 42333143932933) (lf 3359035) (lf 9076870022348193775636) (lf 42333143932933)) (node (lf 101716168335525) (lf 7895918115857467949080) (lf 101716168335525) (lf 101716168335525)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891))) (node (node (lf 46732801122323) (lf 3187075) (lf 1099008059235991584) (lf 46732801122323)) (node (lf 12819226791) (lf 7084261378811794538524) (lf 12819226791) (lf 12819226791)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1062958374113345606) (lf 15772246187) (lf 15772246187))) (node (node (lf 2214797335) (lf 783715955963707422) (lf 9076689898154307928120) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 7527028273677414498334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1504246260973486094) (lf 738675560167014408) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 974903) (lf 1062924286098145288) (lf 974903) (lf 974903)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 6051207674188580175886) (lf 4764917767)) (node (lf 1351717) (lf 112161125466188) (lf 1351717) (lf 1351717)) (node (lf 417835) (lf 963862685006069800) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1130537656821645332) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 3227973) (lf 9076843001849941131286) (lf 13758734477)) (node (lf 128105521160329) (lf 94568200896536) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575609) (lf 8265105211006091182126) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626117) (lf 734172511369134104) (lf 7674674287159932289060) (lf 99516339626117)) (node (lf 1581225) (lf 7895981168451274506268) (lf 1581225) (lf 1581225)) (node (lf 128106595147913) (lf 12885590080) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 1130533264412213352) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 828746454143238280) (lf 10940039198) (lf 8560181070686570725444) (lf 828746454143238280)) (node (lf 93696104703966975552176150) (lf 8264952079822667284510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102158438002440724053245970) (lf 1071941932593037320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974905) (lf 8707610875103090622472) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 8560226073697495678984) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 1008893184392724510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 1062934733606715404) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 9740205152083657170948) (lf 3326245) (lf 7305793436785970806798) (lf 9740205152083657170948)) (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 90170355646496) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911367) (lf 3424597) (lf 936849882931986464) (lf 96217938911367)) (node (lf 11611234469) (lf 7379517368183718068248) (lf 11611234469) (lf 11611234469)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 936849887965347896) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301523) (lf 10939990040) (lf 1153035864822644772) (lf 87421443301523)) (node (lf 31339638464533) (lf 7896026204447548293148) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388872717) (lf 963882476215369804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986896979) (lf 1108016360619688046) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 8559928838321111941132) (lf 2483101701)) (node (lf 105014031999119) (lf 963870386754863158) (lf 1153055660864077932) (lf 105014031999119)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 794711) (lf 1130511268139532302) (lf 794711) (lf 794711))) (node (node (lf 1006739467) (lf 3506479) (lf 882786895388737556) (lf 1006739467)) (node (lf 57728185999399) (lf 7526974227183351070744) (lf 57728185999399) (lf 57728185999399)) (node (lf 16980091053) (lf 117659287601196) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 135250333057056) (lf 827427) (lf 827427))) (node (node (lf 5570207763) (lf 3342691) (lf 1071965570347876384) (lf 5570207763)) (node (lf 61026049810447) (lf 112160387203096) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1130531062973005892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7895918115861830975622) (lf 963859940924637212) (lf 1153022670817132582) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 963856087936303132) (lf 134702859493557) (lf 134702859493557)) (node (lf 8117504253868195217548) (lf 9298167937122211463254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 8781316786604770230280) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 8781478918390379118604) (lf 13221666949)) (node (lf 10625612834976808796184) (lf 918844280247222307) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 101716973658265) (lf 105564391079976) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827037) (lf 1130494775867523092) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121270128132100) (lf 3506491) (lf 1107967979624333334) (lf 9887797121270128132100)) (node (lf 15637749927) (lf 6420223625954293252120) (lf 15637749927) (lf 15637749927)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819))) (node (node (lf 29139004465157) (lf 3416479) (lf 140753461166112) (lf 29139004465157)) (node (lf 16040583343) (lf 86871887822876) (lf 16040583343) (lf 16040583343)) (node (lf 7047028805) (lf 900825484228100160) (lf 7047028805) (lf 7047028805)) (node (lf 68726792429645) (lf 1130537660177088582) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2214797333) (lf 864780749256523806) (lf 8707908139066776682552) (lf 2214797333)) (node (lf 31339772796951) (lf 7084324430306089467934) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436448841) (lf 828747552714588168) (lf 5436448841) (lf 5436448841)) (node (lf 135805189939383) (lf 6125057697579801018376) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1044913185855111182) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 1008918473160097859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548459) (lf 117659019165736) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3162439) (lf 747687700647411744) (lf 7527046286980775231620)) (node (lf 3020251147) (lf 7084333434206809341976) (lf 3020251147) (lf 3020251147)) (node (lf 17248559293) (lf 138550143057966) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 1130517866820010022) (lf 15638241445) (lf 15638241445))) (node (node (lf 810731505810817156) (lf 878288798956634136) (lf 9076626836764408348708) (lf 810731505810817156)) (node (lf 3557187603) (lf 6641611578635998052380) (lf 3557187603) (lf 3557187603)) (node (lf 128107132035209) (lf 123158187999296) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1130537662458789992) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101165338640520) (lf 1134993975838007326) (lf 9076689904751377694788) (lf 101165338640520)) (node (lf 135802102669491) (lf 7896026205547059920926) (lf 135802102669491) (lf 135802102669491)) (node (lf 5704933397) (lf 1107970729612066824) (lf 5704933397) (lf 5704933397)) (node (lf 860217) (lf 8560117987306438590472) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1204359) (lf 210014640652350) (lf 9003056017858387312648) (lf 1204359)) (node (lf 121506572181645) (lf 819754099167117364) (lf 1153049061915164752) (lf 121506572181645)) (node (lf 35737953558581) (lf 117658348077086) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130537656284774412) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 92919001325703) (lf 3309863) (lf 8560181040999756775438) (lf 92919001325703)) (node (lf 100617059377319) (lf 15033172035) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 138001057775648) (lf 6510321745) (lf 6510321745))) (node (node (lf 14026924173) (lf 3391835) (lf 1098979471933243424) (lf 14026924173)) (node (lf 12684992677) (lf 7379562404179991855128) (lf 12684992677) (lf 12684992677)) (node (lf 1026932878649893058) (lf 112162266251316) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1062950677531951160) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 9076843009546522525732) (lf 100615985504407)) (node (lf 93089501971846011145191444) (lf 864776895999770652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114947140) (lf 8265105227498765598796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1152999579327774732) (lf 4630618117)) (node (lf 999903581552459918) (lf 12214362166) (lf 1153056760509939822) (lf 999903581552459918)) (node (lf 35737953443865) (lf 8264952085320225423400) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256201) (lf 1044920335231418382) (lf 6510256201) (lf 6510256201))) (node (node (lf 13624254603) (lf 3391797) (lf 140747420729364) (lf 13624254603)) (node (lf 57727112224777) (lf 85772107743256) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592311) (lf 6715425586424339398702) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 17181925408) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3342697) (lf 1071971067906097184) (lf 12013707411)) (node (lf 11142112669538808283150) (lf 1134990677303263256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 4899528773) (lf 8265042165009354391606) (lf 4899528773) (lf 4899528773)) (node (lf 128108541313192) (lf 1098986071620747332) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7896026205551422750854) (lf 1008913529384468508) (lf 9003056034351061729318) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 8265105201110486532124) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898083468) (lf 1130480481410842632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 8559964864919107715080) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 3490067) (lf 8707908114877520871436) (lf 1006706695)) (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 864792845495992472) (lf 8265042157312772997160) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1130512368053829652) (lf 1810587) (lf 1810587))) (node (node (lf 13758472331) (lf 3408193) (lf 7674584207470803320854) (lf 13758472331)) (node (lf 11342749833) (lf 7527028270378879615000) (lf 11342749833) (lf 11342749833)) (node (lf 864796144030826654) (lf 8265042160611307880494) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 6789149506826970382372) (lf 83418980840614172431630340)) (node (lf 131403384938639) (lf 7379454319987958022172) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416009) (lf 9298059838636526469184) (lf 5436416009) (lf 5436416009)) (node (lf 13429720636300764741676) (lf 1130531063778312272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31338296188937) (lf 89620801552414) (lf 9076861034940148318264) (lf 31338296188937)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 891797947497889800) (lf 123709085556937) (lf 123709085556937)) (node (lf 1112522164304265398) (lf 8707601867903835865096) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 125906229469349) (lf 1135019267223158860) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564843) (lf 95669054717996) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749))) (node (node (lf 3154239499) (lf 3293511) (lf 1044925280483049504) (lf 3154239499)) (node (lf 11745452171) (lf 7895990173451506008088) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 17044108140563) (lf 819744752580083736) (lf 9076680879959936892964) (lf 17044108140563)) (node (lf 92487031301390908245950482) (lf 7895990175650529263644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1044945627757707400) (lf 8265060189303468556360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909415) (lf 140754334580840) (lf 909415) (lf 909415))) (node (node (lf 253979) (lf 11275624488) (lf 8781695121958818873412) (lf 253979)) (node (lf 101717107859607) (lf 7896071241543333707806) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 698136016963354636) (lf 5704818709) (lf 5704818709)) (node (lf 2056427) (lf 1153022668803866632) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335435) (lf 141304157438144) (lf 9076861008551869251592) (lf 1335435)) (node (lf 990895282651873420) (lf 963869287243235380) (lf 9076861061328427384936) (lf 990895282651873420)) (node (lf 35737953558569) (lf 6641602578033813061672) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 698139315632504846) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13490004101) (lf 3457321) (lf 8707908115977032499214) (lf 13490004101)) (node (lf 8486285992611741450374) (lf 16912449603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559221) (lf 918828887621337132) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 114359611818016) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155209) (lf 3375457) (lf 1044942872669356064) (lf 1155209)) (node (lf 15906349229) (lf 8265006119719660945432) (lf 15906349229) (lf 15906349229)) (node (lf 1026932878448541828) (lf 8265105214304626065460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1130537659237564472) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782161559) (lf 810737553593761820) (lf 1153051257985663012) (lf 118209782161559)) (node (lf 93091568025198314593222676) (lf 9298023790048298139676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 8559919828922833928200) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 882782497342226444) (lf 9463472261)) (node (lf 53328528793629) (lf 105558753960000) (lf 53328528793629) (lf 53328528793629)) (node (lf 94298575369917379513745432) (lf 7896026211044618059816) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 696345) (lf 1071941932995690510) (lf 696345) (lf 696345))) (node (node (lf 1155085) (lf 3408183) (lf 1153022669609173012) (lf 1155085)) (node (lf 89464347826474012186542088) (lf 7084261376612771282968) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228309039) (lf 9297969756748374245422) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130504672546062372) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 1099005860212703264) (lf 7748434236364146507923)) (node (lf 11142328850567594819598) (lf 123155503644696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729796874311) (lf 963870381587464246) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 1134992876326379548) (lf 1153051258119880742) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449747471) (lf 1130484879457419272) (lf 7449747471) (lf 7449747471)) (node (lf 2023543) (lf 828737101985218568) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1153051256375050252) (lf 1543626759)) (node (lf 1351843) (lf 13423108168) (lf 1351843) (lf 1351843)) (node (lf 516157) (lf 7896125290236420390952) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971))) (node (node (lf 11610988677) (lf 3522881) (lf 8781532967083465801750) (lf 11610988677)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806208975238779568160) (lf 112161863598126) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 140754334023716) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626131) (lf 3441023) (lf 8707610890496253411364) (lf 99516339626131)) (node (lf 1433769) (lf 92369446043676) (lf 1433769) (lf 1433769)) (node (lf 128106595147973) (lf 112163071557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 1130537660848177232) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84122774184073) (lf 963857187447791646) (lf 9076897063737167347768) (lf 84122774184073)) (node (lf 65424633159703) (lf 7527055295275178770462) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1044920334828765192) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 6789149491433807593480) (lf 974965) (lf 974965)))) (node (node (node (lf 7305658333200028598407) (lf 3211553) (lf 7674584203072756809742) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 117660831105108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154370575) (lf 3457357) (lf 828753594659684384) (lf 3154370575)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 864790090139303988) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1107976778201088038) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 89620398899224) (lf 8781541981979301953572) (lf 47832447000599)) (node (lf 12282388627) (lf 7379508363183486566428) (lf 12282388627) (lf 12282388627)) (node (lf 13758980235) (lf 1008916274136907848) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 9076861041537218084932) (lf 1269907)) (node (lf 135801968418983) (lf 8265042151815214858270) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 8707745983091911983112) (lf 1711436585126035516) (lf 1711436585126035516)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131196) (lf 8707754990291166740488) (lf 77978150488493595035746308)) (node (lf 51129505521677) (lf 819750794189783086) (lf 9076843028238220197958) (lf 51129505521677)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1130517865075179532) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 9740205152082650513412) (lf 3227941) (lf 1153011674090078222) (lf 9740205152082650513412)) (node (lf 56628540153895) (lf 138549404860500) (lf 56628540153895) (lf 56628540153895)) (node (lf 1548349) (lf 100067101294636) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1130538756467507222) (lf 16980353229) (lf 16980353229))) (node (node (lf 11745222791) (lf 3260753) (lf 140748628738080) (lf 11745222791)) (node (lf 11068532865973856059428) (lf 98966247473176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 55531042086981) (lf 900818887158333492) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517438318590189256710) (lf 1008889885857701912) (lf 8781587017975575740452) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 7084369465202851627036) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388921869) (lf 123158724870216) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1153055654153191432) (lf 1089541)) (node (lf 10551816850933027127318) (lf 864791188510081078) (lf 9076870070726705397868) (lf 10551816850933027127318)) (node (lf 3825655833) (lf 7895990182247599030312) (lf 3825655833) (lf 3825655833)) (node (lf 5839167561) (lf 828747553117241358) (lf 5839167561) (lf 5839167561))) (node (node (lf 110512261243017) (lf 3359023) (lf 1153051256509267982) (lf 110512261243017)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058205) (lf 1008900880974118956) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 138004682096672) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1204243) (lf 3162467) (lf 936857579513495584) (lf 1204243)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (node (lf 1035945575462789314) (lf 7379562420672666271798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731139051561) (lf 1130512371275055172) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 118209782210711) (lf 89620667334684) (lf 8560118003799113007142) (lf 118209782210711)) (node (lf 134702322573477) (lf 918820091528314908) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306155323533) (lf 1135030259721961556) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566517) (lf 666607513789169672) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 7305649320498383061004) (lf 11074117765)) (node (lf 53328528777241) (lf 12885450816) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 864783493069537320) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 85222083526676) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3391803) (lf 828744798566613014) (lf 42334217805837)) (node (lf 128104447402149) (lf 8264852997332330070040) (lf 128104447402149) (lf 128104447402149)) (node (lf 516127) (lf 8264961095818015064110) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 936838887815544859) (lf 1925315) (lf 1925315))) (node (node (lf 29139004497941) (lf 3219847) (lf 1108015258624950304) (lf 29139004497941)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 5436416069) (lf 123157516910646) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 1130533262130511942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 810737553727979550) (lf 1153030368606601272) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 756691604454309918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1504262754050588686) (lf 1130493675550572552) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986667575) (lf 1071931485487104008) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 738668406630514702) (lf 4765048839)) (node (lf 29140078370853) (lf 112155823800387) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455200006170) (lf 1008898681950863400) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 1107970730417373204) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3260741) (lf 1153049058022850582) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 9297933715856727310360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17248559295) (lf 117659421818926) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 891803996086911014) (lf 15906709733) (lf 15906709733))) (node (node (lf 6641530511650192507012) (lf 702645109250031640) (lf 8560118002699601379364) (lf 6641530511650192507012)) (node (lf 105564794618024) (lf 8264916049926136627228) (lf 105564794618024) (lf 105564794618024)) (node (lf 128107132035269) (lf 1135012667535818816) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 1071984265065775208) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122707067016) (lf 10603749406) (lf 8707755023276515573828) (lf 84122707067016)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 958569) (lf 9002758780282980319240) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1335429) (lf 210014640652350) (lf 8781587002582412951560) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 1008901980485607470) (lf 9076870049835984470086) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 10603888670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1130533258238197772) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 10268778631) (lf 3162407) (lf 8560172033800502018062) (lf 10268778631)) (node (lf 88859811084653856798556166) (lf 1135024764781297750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 91269867290656) (lf 15101321375) (lf 15101321375))) (node (node (lf 783713206178758790) (lf 3408215) (lf 1044936275599491104) (lf 783713206178758790)) (node (lf 11611234445) (lf 7527091320773662916632) (lf 11611234445) (lf 11611234445)) (node (lf 97926681115941660810297348) (lf 9298059832039456702516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130517868027969592) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834835) (lf 13087473688) (lf 8707908128071660404772) (lf 100615582834835)) (node (lf 64325255864357) (lf 8264961085922410414108) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132727140365) (lf 1008918473160163404) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986896947) (lf 1130538762373087342) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 8707502790911056789516) (lf 4630585349)) (node (lf 855771350710796430) (lf 963870381587324982) (lf 1153056760375722092) (lf 855771350710796430)) (node (lf 31339638497305) (lf 7379508369780556333096) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 891797947900542990) (lf 6510272537) (lf 6510272537))) (node (node (lf 2885804043) (lf 3522863) (lf 1071938082556870676) (lf 2885804043)) (node (lf 57727112241161) (lf 702645110390882328) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091037) (lf 9298122878036193493036) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 138005219033120) (lf 843843) (lf 843843))) (node (node (lf 3422740499) (lf 3178857) (lf 1107994367903711264) (lf 3422740499)) (node (lf 34637770711055) (lf 9298077831044803428376) (lf 34637770711055) (lf 34637770711055)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1062957274601717828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7896026205551489900690) (lf 963856087936163868) (lf 8560172046994641551398) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 1008892084881096732) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707800064226900869260) (lf 138552827412566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 675614713043927048) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 8560172032700990390284) (lf 13221798021)) (node (lf 10625756950164884652056) (lf 109956800512067) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288604825) (lf 7527172394363048755240) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 828747553519894548) (lf 1810643) (lf 1810643))) (node (node (lf 9887797121271134789636) (lf 3522875) (lf 140747554947094) (lf 9887797121271134789636)) (node (lf 101716168335497) (lf 6641584554839210524696) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801187861) (lf 3441021) (lf 1108019656671526944) (lf 46732801187861)) (node (lf 16040452239) (lf 6420223628153316507676) (lf 16040452239) (lf 16040452239)) (node (lf 4899512329) (lf 7896107289032050409536) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429613) (lf 1130538759688732742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 9003056044246666379320) (lf 31337759285257)) (node (lf 34638441930791) (lf 7379472335485979164702) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223437) (lf 1130504670667014152) (lf 6510223437) (lf 6510223437)) (node (lf 135805928259798) (lf 6789140484234552836104) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 1071934784021987342) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 13691543628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548443) (lf 123156577386536) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3211591) (lf 828752495148040224) (lf 1171471)) (node (lf 7181017131) (lf 7379481339386699038744) (lf 7181017131) (lf 7181017131)) (node (lf 17248559289) (lf 7084369478396991160372) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 810733704834072708) (lf 756694357796782104) (lf 7305793448880598712356) (lf 810733704834072708)) (node (lf 7717953587) (lf 6715398554930970476572) (lf 7717953587) (lf 7717953587)) (node (lf 1044949476249747652) (lf 9298167925027583557696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1108013062084804712) (lf 1957999) (lf 1957999))) (node (node (lf 101165338624136) (lf 900812295390167080) (lf 8560226106682844512324) (lf 101165338624136)) (node (lf 105015777091751) (lf 8264961087021922041886) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 1130538755527983112) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693418338862825528) (lf 8707691939896383438856) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 9076842994153359736840) (lf 1335431)) (node (lf 846763051944411276) (lf 864790095440904244) (lf 8781713142954398154832) (lf 846763051944411276)) (node (lf 31339772813353) (lf 123155906297886) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1107970729880502284) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187370119) (lf 3326247) (lf 8781541969884674048014) (lf 110511187370119)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 8265042159511796252716) (lf 4094009373) (lf 4094009373)) (node (lf 6510223393) (lf 107762541953056) (lf 6510223393) (lf 6510223393))) (node (node (lf 1171593) (lf 3490139) (lf 1107986671322202144) (lf 1171593)) (node (lf 11611185293) (lf 7527136356769936703512) (lf 11611185293) (lf 11611185293)) (node (lf 918844288368394372) (lf 963869282075836468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171548823) (lf 878288799225069596) (lf 1153049058962374692) (lf 118208171548823)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344237589254090412032012) (lf 117661435084876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880275) (lf 140754334695542) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 666609712812425228) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1135007172595253302) (lf 1153056760912593012) (lf 8191210140077751713934)) (node (lf 4362543145) (lf 98967321215016) (lf 4362543145) (lf 4362543145)) (node (lf 794709) (lf 1130531059349127182) (lf 794709) (lf 794709))) (node (node (lf 11476787339) (lf 3424565) (lf 7305649324896429572116) (lf 11476787339)) (node (lf 57728185999369) (lf 9297861658262689251352) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592303) (lf 7527082325669036064814) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 14161191059) (lf 3244397) (lf 1107999865461932064) (lf 14161191059)) (node (lf 11142328850567594852390) (lf 8265105198911463276568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108407095464) (lf 1130537660042870852) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1253401) (lf 10940022812) (lf 1153049059096592422) (lf 1253401)) (node (lf 134702859460773) (lf 117658213859356) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436432399) (lf 698136016694919176) (lf 5436432399) (lf 5436432399)) (node (lf 138554908754100) (lf 8781325793804024987656) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 1543577607) (lf 3522835) (lf 8781695091172493295628) (lf 1543577607)) (node (lf 319523) (lf 1008916274136809507) (lf 319523) (lf 319523)) (node (lf 833265998702641304) (lf 109962437656616) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 1130517865612050452) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049483) (lf 3440961) (lf 7305658333195195957270) (lf 95118293049483)) (node (lf 15637749925) (lf 756688305919426584) (lf 15637749925) (lf 15637749925)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 7305658340891777351716) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 7527028272577902870556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729796874249) (lf 918839882737614912) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 1062963871671484496) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2214797321) (lf 86867056287774) (lf 1153051259327840312) (lf 2214797321)) (node (lf 65424633258023) (lf 94568603549726) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 1130512367248523272) (lf 14027432137) (lf 14027432137)) (node (lf 135805122822326) (lf 8781388844198808289288) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 6789140487533087719438) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 117653516222499) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941))) (node (node (lf 25840603750407) (lf 3342663) (lf 1071946878649925664) (lf 25840603750407)) (node (lf 15772016811) (lf 95667712540696) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140551) (lf 819738699561877528) (lf 7674737337554715590692) (lf 17044108140551)) (node (lf 12282405043) (lf 8264925057125391384604) (lf 12282405043) (lf 12282405043)) (node (lf 1044949476249747592) (lf 112163608428616) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 1071986464089030764) (lf 7449927727) (lf 7449927727))) (node (node (lf 221203) (lf 13087604776) (lf 9003056050843736145988) (lf 221203)) (node (lf 135802102669479) (lf 8265006123018195828766) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433429) (lf 1130481581190922252) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 7305793433487435923464) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597579) (lf 141304157438144) (lf 1153051256106614792) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1008905279020490804) (lf 1153051262549065832) (lf 8117414155484147122316)) (node (lf 35737953558553) (lf 7084324435803647606824) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 698140415144149006) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110511187370117) (lf 3375405) (lf 8781695092272004923406) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 127553751547936) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14026907785) (lf 3408225) (lf 1071964470836232224) (lf 14026907785)) (node (lf 15906218125) (lf 105563317338136) (lf 15906218125) (lf 15906218125)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488019) (lf 819744752848519196) (lf 9076870031144286797860) (lf 100615985488019)) (node (lf 101716973740197) (lf 7527172387765978988572) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886871693) (lf 1008923970718318676) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566579) (lf 8781280757807751200776) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 1044912086343483404) (lf 10000343173)) (node (lf 35736342749209) (lf 963875879145463872) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719541) (lf 8264961092519480180776) (lf 106115288719541) (lf 106115288719541)) (node (lf 794697) (lf 1130534357884059662) (lf 794697) (lf 794697))) (node (node (lf 24740957888523) (lf 3424567) (lf 8781532965983954173972) (lf 24740957888523)) (node (lf 10920940896786378440712) (lf 7379409281792660979736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 882795697320525860) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3252619) (lf 1108013059601661984) (lf 1220629)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (node (lf 44535120453641) (lf 1008906378532257846) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1130517868967493702) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 756694358199435294) (lf 9076870032243798425638) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 6715371534432717832222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449698319) (lf 698140414741495816) (lf 7449698319) (lf 7449698319)) (node (lf 974963) (lf 882780298318970888) (lf 974963) (lf 974963)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 9076870017950147264524) (lf 2617368583)) (node (lf 1368227) (lf 13422362691) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 8265060171711282511912) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715))) (node (node (lf 13758472325) (lf 3547567) (lf 7674737329858134196246) (lf 13758472325)) (node (lf 12416524425) (lf 6715389545532692463640) (lf 12416524425) (lf 12416524425)) (node (lf 1441187619047702560) (lf 963865983540953134) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315693605) (lf 828753601303609382) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657349) (lf 3473791) (lf 9002758795676143108132) (lf 86321931657349)) (node (lf 1581231) (lf 7084324429206577840156) (lf 1581231) (lf 1581231)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 1130538760359821392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094462613) (lf 1008895937332641822) (lf 1153055657374416952) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 7986913337) (lf 7305658325498614562824) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1122313) (lf 3244321) (lf 8560027918612425900046) (lf 1122313)) (node (lf 8412526040113556504708) (lf 123151745450051) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885))) (node (node (lf 9961448981879698046982) (lf 3359055) (lf 936839987327189024) (lf 9961448981879698046982)) (node (lf 59926403964965) (lf 7379508360984463310872) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130538757541249062) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650327059) (lf 83568521404440) (lf 9002902910864219226148) (lf 30238650327059)) (node (lf 16308953267) (lf 7527082315773431414812) (lf 16308953267) (lf 16308953267)) (node (lf 15772246155) (lf 13422461000) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 1108015258624950299) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 11544059948) (lf 9076870048736472842308) (lf 1269899)) (node (lf 105015642742935) (lf 109961766567966) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151175) (lf 1130494775330652172) (lf 5839151175) (lf 5839151175)) (node (lf 14020088509751603462204) (lf 8781532959386884407304) (lf 14020088509751603462204) (lf 14020088509751603462204)))))))
set_option maxRecDepth 524288 in
private def p34997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c468891b11ee2254291828f0b821804193918723161c5c3ec93b38d8a1e129d8c3f923154ebe04593ad83ae43ca9d5c76527531b143d9462189e61b842f9850e8c3f187c32b8620a74f01ec96753a58bea143a92ac4fb24a94e8e02b8189000602229d0c1c121e54e7e1ee938ea73b1fb43f39165076646229cdc02d005241220c3c4f50a46061c9ccd38b11e54e5e384860b0a454e5604493939236211a207c71d00de14b2206c40d08e6103a986c25526194e3e12b938ea723095c155828f267202229c7c70100c60a42293c4fd0a4d4e3612b8129037a0f44148818911264e2e49d8862878f01d429543c3878e11ac1e153898d1a1a7a955c07b25554e1e0cb86910c394e162b386eb0e5931de63f8d05093231da63fc48f0912122c63f41b383b6074485541af836600540d75383a7064e1487a82b1221d4e1615a82b721dd4e0e7e18fbd05663ee23ddc25d008e09da3dbc43b086e2bf23b6c7bb0d6e1eda3b4c76d0d6a1da29c0c6810b694dfe4a888a5927a22929bec7a70f56359a9bdc81b0d494de6175833aa6ef1be413f53758e761df29b9c7910dea1ed211ac46f08d21a3c11a53718d06206a1f6c3f307da12129b7c4cf080d4db609981aca6d71acc9b4c6b50ef909b612a8033060609b29b3c13302d94d963f8881c8faf1e443dc47d38fa61afc3eb526d83f649b433442a18e3e0a82353c4fb0d021472352c6a70c9a1a929b1c963119f119c46f88cea6c30f8c9afc95d117f250c45f535d89f61bd428e535b8fa21f3c202861a843b07e410e53598d1e1a7a1d0c3a102cd4d5e13082f300494d56998808aa6a71f746f453518e1e1dea9a7c3d305214d36193877ea697005c367534986921c6c3bf51dd8fce1fb48ee53478e321dea9a2c4f500ce148a9a1c34f0f014d061bb8484a67f0f1422d533d809a05a299dc29126731e0c41f5337810e22164429335928e2102999c783125d4cc64768945107d4cbe3d28e64921b250c48647978d9e1fcc3cb8668a65b1c3c397532b896e136a994c7291899250656e8729164d20d641a8940a64f123c3fc532589e61432991c94511d94c8632a86670b594c7e1e98c3aa63b354c5ff823f164d4c6e12a826ca6332e4c5a3823f15554c3e3f9930ea6231bbc40093110ec94c5e75687e11d3d4c5627986d70a921432989c31109094c4640d83590f014c3e3c98668a61b0e3436c803704dd4c2e0998168a4af134492b417983ea12fc0bc8226a61307d426180fd04514ba625b92e8a60f12643a887fca60b1a6426f93039242248c46d423383f608ca405c6550c9a08d20b8c687101505ae0b5800d02e14c0600280030b1a032a16cc25d00821bdc1d882d904f94bfe026851690572104414c007105620a23a0c7410b0114be03c852ea5fb1a6440992fb90da2472297c4fd0c2e1c7429752f98dd6145297bc25f07ea0b4414f52f58db209b2979c25f0e2a0b3414e52f18dd21cba977c71d0f220fe43ea52ed86ee1022975c04d02d94ba624784dea5cf04cc0d848c39276230a972c4fb04ba013c01252e38aba4b52970c94710b538f671f8e3d0cd14b7e37c804f0a314b7648d88e8a5b7251c44252d98f221f5296bc56125ab1c4c968488d826a1212419c83311194a9601280bb83fe02ea19fc345067e1212488c93b122121c69528870a5a713f429452d189fa14aa967c4fd259d494e00d81b490ef20dc43b4901a4a62402967c7210a554b3638f829ea597097c15052c9827206aa963c13303554b162ea869ea5871c74960c4fd0a5d4afe9538698a57b13f4390852ea54707e495152bb84be1c8415052b991ca213649f884ca54307e495048ff92b223fa95bc8e7256b24ec42e4937927e24da959c6810b594ac634184a9255f1fc440552ad928e238a955c721053d4aa649b893f11c920de41b89009143253445052a79296247a952c95912914a6e0fc929aa5471a24950c4a104394a7e474891b111503ae34480ea90d322dc4a18868a5371a2c94d529d91c6251c498529b895e087294cc7a7092a1fea94bc86d1021255e4ab895911654a56388872ca5271acc3e852918c7a35fa39bc7e70fd6443a39ac7350d661cda88ad1150fda44f2947c6bf0d8a1dea946c6b30d6a1dea945c4e112a54a2638b87d0907b20f44ab8812a50f2044942c86d12914a0e4ad9281929649de249927688bf136c22f83e2a4ff104493ec47b06ad49ee1308263090949e626e84e3102549de33f87a70ff5497625a925ca4eb498c26e527391aa219e4a68866a4e3498c26d526f891e122c64d526d827608ca935c8d5116b253445a526989fe1404334526786ee0bc617884a5090949960f9867f0419498e4a588d4a4c3129c0b0821aa4bf087410c84a702d949761b583e2a4b711240f652598cfe1fea92bc1fb032a08ca92ac6f50a351e0e4a2888e8f031e0435e8782924f258c46ec4db107720ec46e48af907622ba413c827124e1ac2929c93d12bd49462248095033207b2927c813249b0cec925c95f115724f445552498996206a453c959114d491e0998024a48b07ec11a494b929a252a921c8d324832564438523f92c221e6491887890db25644ab483989be138e4ab895911a503ae0fc80eb09560872270c83910d9086e0fc821a88bb138c22e84e0a47b07cc339848d0492083291dc1f50972089a91cc0a703dd) (ReplayFast.packedGroup 6 0x4ff68b293f985c64fc63f287eb231646249f6c71125e14f464a2885ea79f0f4414846ad89f60124356534f84ae4d3a9e6c7390ea94ee639787350dd615c29d6c2e10e694e6e1a392f2900b1b0436180248f0f4ee447a46ad8b521462307c6eb28190ff63078668811b460c04683fd05461b44a0f880523160ff43c391590556459402c82a30da21aa403f91770d5a5094360939a816f0d0418880b705f51ab68c580590da21ab435491850db64624397870f230e4f2c47a88ed1236251444a883f275a462c02c83c907ba505c86a8085005642e41d981df08ad4eb63bc8292900b0ff43c391590556459415186d10d521c44a108733230a1b6c36e918922e21e442ae917728261f423c3c3fd05461b44355c7150e5d143602d93ca87fb1ab4354850d0d560ff48c5878722b201649fe88471236225414883d328151e1e1fe918b0a1a1aac38993f90fca4592200c79509090ff6354850d0d561ab41fe915900b24ff44208847128e246c471889505220f24a0393f122ca185c99d90d487fb097c368850d0d561c4c27e8ecb1d921cb42ae91710dc246243c886cf0e7e1e1c3e883fd080212123c3c6d1100a1eca355c6ab22ee1b449e893ff22c914368c286dd22e213ec286871327d914368bb850d0d571c449e6450d80b6461436d91890d56212446888f72796462c3c8850c8d574eb4000450d8d561aa4424884711a2246c47b88950a464f3c2fe86030f0e4562046d1830a1a02329ddc1c900ae5052286c50d0dce0a8c9dd941f8e261cba9ddc50d2842462c37382a300fe45dc02d8709284a1b0438a9159055645949cdc7350ae24f2c47a88ed1236251444a883f283e4eec22c81b7010a009c9cd85a90a39507e12b83c905260c9c9dd8367063e4e6ca0f5313863a4c4a494c94712521ac2a12c6e728470a8c39754218dce0a8ca0cc7110e5d1f5e12f829e8a1b143438982a30fae462c39786e90fba46223ebc2a3283a45c4017941922b2016415591650fae238c4a38841283f4eb404254198e260a8c12f9419053d5076389855d28371bac399541987ee10148b290d503b6015c9ea86eb0dd245c48c49415805e500631092f7a66a0212286d177230a0a8c286916525ee4564a0086bf0d661c3c38891870e724eb4a0a5417836e503aa0ad18b0e1a095c02d84f5279623bc4768947128a24a441f86b1010a1e240159189217250461d987b8a8034eb4151805b28224bdc8ac870d282650043e85413a75a0f2402d93dd21aa0fe4a08d18b279623b44a2883f010a00bc8b886eb0e5d4f7602d84f50c06148c47688f3128a24ec41f886327b9503e9dd8458a8031adc39752f780b613d412f871525ee0a7c86a83c907ee462c9cb860b11da23cc4a2893b107e218c0e493dd810a000c0c4450da2ee0a8c155915904be1c549ee408da3061434a00808d28174594a03c7130dce4ffa9fcc6e727f14fbe12b8059269f1c2c9a7408da7de1f948c5408b8e761d9a000c08b000202329f7c71309fa502c8ac805927fa21044a388e3280e45943eb93eea81b1574396540b8e26097ca03916505a250261fb829ea80f1b9c3f5918d0faa4622a02c4f3005e143a973c1df25cd500e387877ea803460c28691770dce4f448b293cd0e224ffe170872ea7f71c549fcc2d10e5d4ea69d48762a7cb1b9c9ea47d58f2220043d947878faa101486a450da30646143c393e522b201649fc916527fa21044a388e327f64b542ae917109e600bc287850d0c4217d43eb8593231242e48c5904907660f7402290d503be4d9a3ebc4f30fad4ff627e8087004e00bc8b8855d0dd6146a9fdc05904ae210442389471236238c44a82910d5e1c2c8c592d50aba45c43ebc02f0a1e18842fa87d723120ecc85c53f980b2076c0458841128e238c423891b112a01643f2918b27ee0f241e893f10c2e43529fbc25705220a3438383270f02461a9f2c71304be4f9c8b282d1053e0fdc8c587dd27c94fd64338872a7e70bdc24253f18e2613f429687d50aba1e448b893e923114fbe8b893ed8aba14aa99ad33511c54fae109816ea7d300bc31047d7805e18848c486e90fad4f9e3f593e5a3121ba49ea53e384ae1c2c1ee8290a7c3088c87947878f0e460a9efd28d0e5d4f7614e93c927b70d1c8c393d98b8241f29ebc7910f9d4f5638a82cd0e5d4f4e12b870d05214ebe38a92f6a6ab13d49e28522a677095c0e383d12676022a3c3d17700b646149e891650f0e456412f871505a24bdc14f90d507ee07248c5808b26624f2a3c3d17700b613d438693cd26aa4f448b2805b07f24ebc3888786a7a3016c27a81db0fca1fac045918b2312212442387110dd21e44468891b11ee22549e7915927a2101486a86030a461c148c3872f052a1e029e8c4f50faa4a242fe91870e0a148a9e7c4f504ae1c341488523079217f43ea5355a1aa180c0e493550a451e1e386825709ea21044248847128e234448d892911ee2254291828f0bfa0c9c3c353cda2ee016c8c593cb11da251441f93ae8f0f1f5436287870efe1ac439c9186a79713d438486010a454f261a492f2a78f0f248c593c58bfa1f4a9e1c2af0e02072404493c19092234449a872a86370c6c1878484a77f4ab447753bd876605b29ddc4ef23194ee648d8894a76f06dc0f190b90c0604a40c353b584ae1c342a184f520fa43cc0eb808b1092)) (q (ReplayFast.packedGroup 6 0x14a29dbc03927494a26037918d8e324b421f9c06f259d06e60dc83f3036e02349ce91650fc2462c8c683f925114e763f6808c83730fcc86a81b907e606dc9ccc50f011a1fb49ce916527324632356c6f10d59499e2679266a557248c46643f38a1e023495587ed0fc245948c5918d03c64a241fc83f2a1e701b416787d487e70fcc86a850f1d92045c83e90f3045e088c564489791a2225a9ccc2df09de116a999c2ad279d4b362be85b087d30fa424252ab811a45dc37f850f2172502c2a087e123164634955928903c243549db93e0a55702342a086ff09ea0f241fc90d50c064e5c9cc8522a513143c16f918789de11628c2c20301953f4638b87ce926b4ccc39548ed84be101496648e38596143a422c82911dd143e0468fd10a1e0a8c15b9165108a016ca049176908b143c1518fd1011a0adc8b282af22b24aac422484791da251441f8084908b02347e891770a1e0abc8ac825f056e4594151884707ea01dc4224847811a3f448bb85450dfe13d428782af22b24354423807320fa0724301852311da43cc4a28223107e061c0018084908f02347e8850f055e456415b916505461f54a09429f84be0a7c14e83e9067d211614f82990e364f6a3eac25f27e1143e7e8808d0ab23f44422915900b221148ac850f2816211c7e885fd011a1f843f3918b2312463430b90d50faa42e49fc91710dae00bc9e148458a1e502c16494148fab1e44046802b281e211442088490792251c468928911c624d48c386fd274a45c43ea91850da61caa3eac6f50fa94e9627986d72749143ea0588470bfa3f44046917709ea1bfc02d852311de23b44a3894511c620fc3f39189281e42e404687e123164fe48b886d7005e022431e850ea71f0b24a035373a4e61362423d40b1fa2023439287e10fce462c8c4918d0f2217ac8ac870100b2211c86a83f925b24a2438e918722ee15dc2e0907d00e24b9c85c81d1281e212446889350e561b4c36b918522e2200462b8b27089a4dca423c08d0fc2462c3f391890bd6456402c81c9108e503c04490b9005e4fe48b84847811a17ac8ac87011092211c468891b11ee22549c783c925b21c748bb930f89ea50322f5c71f07ee4b6209dd30f0cd204ec2f55431803605baa17c07b257950b69d987cea857095c199828ea8531b5c39554278bf25096279850e8523095c14853cf84ae1c049e740b78e7e02daa0fc2c907ea1162150c07704be10141505417a8260232a05d40b0119211602b940f108a4e5aa03c25f280d505604692ab84be4aac1fb94138fc2462aa07c02b03a20222a06c6030a45502e3f69164a8130164a04825f22b1502602c805722b24354a03c3f525554ff603a92c0a7f31e449fbc6f528214fc638f9408a7cf4cd40445397825206fc0c4461583c64e5a1fec61507f94f7e27e80790c2e14b29c6c06327194e861718730a3071c4c295c4fd0a5502369d091830e26023429884fd27be14ae037852aa7bf3f449ef808d23061bac2a79170a7bf4e848c18713209202329d0d3df27414f8608b907c90a3251442853dfa30602349d6c53127594f7600d810ea74345dc046918322ca150c9fc8fd0a72f00fc05450498a621cb2447c88f128a20fc041486392b22314233484590c624ec422408da30602349cb93a100de3f4403c90d50e260b84824872ea74301e4037807b1fa2014c8ac9165055643540e383d10c1e45c40178089108e246c44a93f68c1f1c4c307533b85564cea9cbc08d00a6460c8bb84f5272e4e84035806d00d20b9486a915920fa1c349db86030a4623cc49d886321e6088c0e2818b0792503a002c1c500094ed655f93b515dd4f6609481bf0bea00e40aa53b7a7c24eda9d0d183274202329e3c6bd0e5d4eee18d8124a77312941e253a1a74201c483e939722ee17048c3870f05c24f7a9d0cfd121aa4e849dd90d522b24e5c17091770e1a3f449ee83dd23161c449dc53bba72e0b4438a93b8a76b134c1175397a72e45949d8809927e14ec61718734a72f45948bb80531fa2076c9cb915905562c0c86a807122ee1c347e884f500a60004424884711a2246c47b88950a464f4c2fe83c927694e5e9f39164a69b1b9c04550498dd61ba48b893bb23112c0e155870d26750af61e893d2811b02347e89183057a2b6627e87130aca14aa478c25f2555214e0ee80a8857b45dc0468fd123064ff415e885b21aa4ebc8ac93ff0ad645c43868067036e13d404e90f3039a42e409988530a4623bc4a388e3023a412401a8621277a462242dc1c521e506e685c81b921e5214e2fe8601276206c215ed183011a3f448bb93fd27fe15ac8b882e5023a412401a82bd275e456408b93d9230e1c3c39786b50dd24624310934d10a50af68c1808d1fa245dc9fe93ff0ad645c408e9049006a027405182e509ea43540328603057a1c3429188ef11e6251c49d88e310b6218c310918921e60e6c85c83b308ae0f240c4812702d90e6e01a81290bea080c0a842bda2ee43543018065230602347e882e5082613d48ac825f0e2a0a7c1e483f72316187c9cb8ad911e60af43ee893b113a4624431893d031222e40978129073642e41d98b0290a71c3412b907d00c213d447488e11236251444a88ed0526148c9e593c6800b018427a86030446148c0c388f1000a24fc42980fea7ff0b9439a451b89f6146a9ecc11727b1) (q (ReplayFast.packedGroup 6 0x434c878939b04462d1a9cec68f04614e6e82390f1040642da9bbc08d1d8a010c2dd904725de4ddc8bd82190d1235d29ccc0ad10514dde82390f125de42dc1018ba2a6b7023495285bb22f21fb48b152ef8d2e43c2952c06f25a5445688a916d0fc2459a93fc06f125945f6117823108e611d432c813d254925362dd894c9d8b24ec02189598dd6146a49dc08d12b201bc49d4ec18afa02ea5cfcec31d8a19a2563c4cf24fd256604692d31275082e2c69324825725649bb806b158e00340d881ad09a2082c095892d007e0234922868f22fa16ec8334959a6ee2b1c006820b025600fc046806b036206b4268892d248a43c4347917c841701ac095892d158e010c4a1808c82572b1c021800d00d602344ac92ef26b64ddc0d681b109a204ac47683f5041641ec2dbc9471565082e2dd917923021f8c8b1412b844200fc01e8043004e0234095902920f2418c2c6924520ce193432c8203043216b45cf412b8b7616dc8bc8ec1208e45bc85b9157015a13cc97c825700be2384472882510a22134096812b260203fc105820906520cbc9555391904a23829bbc09b158d4bbe03592eea6b701ac969530da53a50a2977d2d325de45e42a4916ea5ff154c2a39172958f01ac9698ac7011a4c3405481e125fd4c360468ac726194c46a1486d7007224c49569424a61b01ac96982df25ff41dc97ac5bb22c51e1e3c39170958f0234563806b25a64bd297cc58d26294bd683385bb21e14bbe29e853322e545ee2c1858d0b2245bc8bd92df8de2146288ac7e525bd2b1e03592d312b202a40ee8ac7023a1cd488a523ba51a24528bed17d156616ec48a90630dd61a5c83c85f51af945f683d90b70b7a1a5c8be89150dd235f42fb917ea22b4b4c046923b128e445296fc7ed232944565599114a477023491d915722f242dc82382ad0d2e080c5aacc5516062d52563c08d1276250c3758915158d4b260688024a51f4a3c7e852bb82664db40d884d124bb1a3c922495980d602341ae925d12b149a6593824b1aa5497e34284a7043949763c08ab292b34b4c046878112b1496628d86f5210548ee2dd87ed20fd44563f6917896071a1410c4ac792b22ace2dd85b92101256683d894d8b7a45f24a3c349128b1c6c14e49438a8e14ec8b7493fa56a001a49ecb1d158e08ec559493b8aa614ec8bc452d8e4214b2496c7130a5903c60788828827749a409d492b8e3e4d6a14fc2c9053d061e0328186924701649c8492183f2497a48dc71728590e6e0e6839a9233019c58149178e764c4239bc737222906e627d81b8922b1c3c9d042bd80ce0af21d0c1350741244e12a92f4841b07cc106422983ea08a2138c25504e109ae12a826a84df0954137420f83e6083a108c1f30421142627985088a1713cc2854909882a4972115c1f50455089e0fa82268527095c149428d84ae0a32291c4f50a450a3e12b828e91bf15349db413191be04c243dc8df10f521be46f886e9193248c464482d924620b2468c923124120c646888309093234442445e592361792417c91b105d23d648d88f491fb24f447e489d927a227245bc943116d226e4a1889a918f25344634855929a215247dc94d11f5232e4ac88ca9177256445d437592760dd2440c93b1101241649f890490ff24fc43f484b928e212a412c94510491ac649686b0919b24ac358464b9232192a465c9130c95232648b864a918f245432545e592121792233c8cd08cd22c6464846690af232c2334855918e119a1bac8b106e904c642b8130905b21540984007905a001a412c825000d20be4178006906320c4003518b90021bbc9d551898e32149a8bbc68526b145c603393d2881f13f4207450d8a8614321e3c4fd078d459612e937684db1b7c136474189fe1d020b8c7f102e14566159930ca1ab13ec97f507d899a202a765c4fb25f104f60fe813c8f371fcc3cd42fb84c20bea14ec25f05390a6e12f829a8b0313fc2c04ec9848648ea10bc1f9042d08660fc8218843f07e410f427f84ba09fa13ec25d04f909e612e827884f7097413d429984be0a6228bc4fb0a2d147627d851c8e8f1fd43a348098fe22022403c7f1100d14b627e852c8703098c1c0427784ba09da118c1fb046108de0fd8236845f07ec117480d8fe22032763c49b24b1146627d85188a2b13ec28a48ed80ee23b2471c71d27bd143e03b93ae816f098405b43d580e64e6a1a9c07b25750d4627d92de80c3018403390748373169428c408d9d8e02348bb81b900ce456412f806120fa143c1ea806b1d923b2c471939d22ca0fd414c810906a60d44964848508ae127422c50b9804a1b0414e48e3811a45dc0dc806711c64562763c3d50a1e0784a0548e9831a0092462c101004902361ea808d0fda1f843f391652316462430b92ee90bf0ea4242485d82664ef242dc06d04be0b2c1a3829c87ab502c28783d521e6505a1edc55f25a10f5686a885b21aa4564a0583d521724f6c9cc43d580c606e428793c30abe45c427985310826023438082571d8e04a42fa93b7007223a447088e71236251449d8895104a217c42e800727b205449f0907d015e0f5414980f103090f5624983d507b6119c462895911661f9c1cb53e1822e143a9edc50f01464f0a955c64b08ce4aac48b53a58a9a4e929e7c71d25a14f0e03181b90a1e01bc968808d0e3a504a294c4fd0bfa) (ReplayFast.packedGroup 6 0x23ac419826ea2c74b5c90c50f18bea5092190c32104ed434e301853b0a4542de372931b253e5092842c7150dda418e3eb829d04fa499c13d50478df209f2407d363101d2d562de90a495671be413d4aab8b7a48621cdcab32182045c8528123023a48648a3905b039a080c34b85bb241a2aac1cd90e9210a088c4278881049d2aae08b90a520c6411c0919219228e047482d8ab32182073410186970b7648341cd9085109e22041298b551556078421b91d495572aac5818b24a10b2acc860811d20b600c408b90a5015a451c10181232432461406591fd0b06420e0218516a0ff0c5c13d4845825202b401884f5108a16da83dc4ef245d41de137919aa0eb0bf418b919b0552244a832c04104ed418e8329062a0cf00e42798129127e4f62832c5310aa614ec90e91832419365696d841b04dd2ace08b90a5007e2acc87481dd1b2a483409185bb2431365603581230736411c054439ba432045c852855f0aca48741cd8d949567451c559906382464862823c2e305be2ac490e4ab39566487408b90a50b7648347e8c06f15b12ace08b90a5038a154c5598b0d8b764832559cb0d0b96045c8528ab31b2b46ec8bd85bd244d2ace0378ab30abe0e6a559c28102e600fc30a80a915664752586c17305960b7c05080a5237610348ea83d11619222695a888895ab104c0f44ab3881a45f24a6c161094e1a2410d439b929a0e6c558c7ed23a90e6e85280a323fa486416f811d228e416c2d78697073616345e18ad518be2394352884d09de4c041228c44929b0aa4156919b23aa0b644a2c7e72455250638082af051d2316420883f25b61e0c137931b051e0a44248838705d612f442a88bd07c516d602c82af281d16be2d786510b69142e01c850a8c8b04cc462936c86ab0d544a241bda61a2f0a0c2c129037a06122dbc065261d018632285b720f60184046917b15651cfe242831386261cfc05949118e3e0a7217bc2f70d9d02ce05982fa8c8b0184036808d0596251c4a685b780c201b495e440f8c8218b459c412ba51a4cb204cc70f24d10186207906720ea0264095808d0d2e16dc83d8061128241dc322891120ca180c0e28b370d4a4e742778ac51636116c11d8ab1023a497a488c91120fe2acc99686b70dd2420c3ee8fd1210924464a090770fc242148c390868c8b1c3429881b703c2078c83290630c06148c479938b12224e5c32283c907ba17dc842908325b21c5c55949418fda1fac3f2907f21064fb484245b782561594037907f0fc24b0c842440f811a04ac20785650b6e02342dd805f0256103c2b58565013214c404690f122de4bbc4a0916322ea024c08e9047015a00d42c690b71b2a434c111894d0e1e4cb436886b5264a1dfc470832710a203fa6cac08d22de411c2c6936d25764b9c1f883f9248a460432686590b5a1f0c6ca5175814604aa4a0c7eb0fca45fc9f691808a07162c98a440f825602349c889410a0615bc03785bd081e4b043f0871d0e32467a4a0c12b128215bc8b9806f0fc24b0c8ba4941825602342af91790fc21f9c8c0917f128225328c3c3f9230d142e2fa850aa30b00e4056858d230949a6373872ea16f411c01a90b7273617d406592b90a150e6e279805f04ae0e6a8abc20315454456236821ca0f3018c99950298e324b0204cc2e30256026404682df205241fc2dd907922f140a616f90290256023416f87ed25ea026483cd2c3222940a63f6907698771a042d545b78b76455a207c5bd25821c648c8439b815a00d4207412b87360234095806d0a5a41ec16585b6873704ac036839b0a5a02349e4894c873704ac036852d0736023461d80a9004e010c01e803f0b7645e48b790471786163405688e5109a4e6c0654c3b859604aa5e1c03525f125063c88fd082574ec4095493b8dc25092095cbc320fe04ac832893b073630ec83381c5128130ee83282df20ee2c9c0e1906697870e6c81492a5127604ac04685bb21a63b0c8ab90f104462f0c0e28abf276a08bc14184d116192f0e61d9079178540a6952893b073604ac04682df25fe40a41b285bb22c643c493481c3164a4e7455f4bc395a6314c0bd8bc298772b4c629817d18754ede02186eb0a3124ee49d873505c624ea9d7c6590d451cce38887329577088c55d439b823a0e6a9c8c5bb01194e06250821aa6b71334117507989a208ba814c5bb21a6088c8784d7386f204f25a3c37d0279250e0508734881f4e4497c439b968e04ac0468943073640a483c9065081e41ec0328603275641fc046894320f240a42c68d7320ce4d6c34b86e72702360a9d5c0350dfe4be491dd3bf0a45103e037892d081e41fa1cdc08d073649fc91d894ca6ef196434f517b859601b44a3439ba54a02345a381b702564bfc1cd803f03c616ec02e916f22f2411c87892ef22f6458c01a92f9015a088c47088e510a21e0c426887f01fe4ccc0668251064e455c17e84d705960d9a1cdc08d02562d1c95292ff0b7645bc8bc904721e242dc01a92f9256e0e6a97fc5bb21a5241648288e4a2fb0f4415680a11875250e4a1806f125a4bfa5a3cb4722fa41fc375935ba4fe41ec0468915156545f6021917ca4b321ec325517d8fce4962207c40f0fc242125a3cb4727fe2d1c046804324fe49542dd91630fd645fa762c2310cae45f25a3d2a51d8a04ac046935b03c64ddc581939d0b76)))) (q (q (ReplayFast.packedGroup 6 0x46ec83a91d50556429402a81cf0106210442582571efe0bf418b905b015a033406488290b0e163c104812d25554c361c6826aa0eb48bc277945725f246ec1cd901d214a0154860930d243a1c0415785590b6a20fc3c1829107922504193884125b6104c0158f7f024a41d4a16545787364074860802b261a487497c91bb0ab216d442092db214a015441f878312820c9c38082af05220f2442584131efe451c83d812120b602b410180c905fa50b61b382d323361b6413788c5070605cc0f38454a75b0b4c8cd530da61a4be48dd839b203a516c8cd82a70056429402a942d275a0222a16c2e1270a2104956839b203a00aca1686d10dd6515aa2dc32128b31bb416d932ca8af43c48fe545580964f82a29c6912489412637490488f2b1e541c05451a4321cb4586c55d16194fae02293eaa0c71be40279062a89f012c37b83bb04f951362e78b3ca897012428b54498df2013c28e544791aa1372a22c6ff0a8a00b436c93c08e870c343a182faa85b4cb41905369a6d20c8297fc02f01114be61908349244f1e041904b558d8a1ad43dc4321a5f248749138321285a2d548cd86d90dfa1caca16832107364074499939325fd510e0148086a88300a4a1ec055010d2d565aa943ca87f0b14a03543da85a0c84a1dc39b203a4bfe97f800096ab2d54a1d91fc96ab2104956942d073640745aa905b00524be490e86d721e2188486087ed2456012c1dd91d50dee0b4c13e543ba5f2487437c804f0fda1f9c8ea922b28730b4c1d8827ca86f24cc9c98086a86b00a437e93c1a782021aa19c6f9009e146aa16c39b203a4be42ac921c8b3b16743344889911209baa13c3331281505e0ed8000a82b06ec04454138dd6159ca04540d809e4212a05c04d24a9502602481b8a7ff4b8c8fe53f98736155480e5085858e42129f0c2db0dda4f6e1d7827ca79301ec971539b871e4f6a97cc321244e0e6c80e939b16aa416c01492f905c20b348ea91bb0e0e4f8429893c9214a0ccc14788952726020c2e081c7241a43a49f8c07925a94f261cd901d27924834987855524314f261cd901d0a7e4f229f0d2f9059a46ec1cd901d16aa416c014939b27c14fb63729324a7c3489c383832107364074043883f0f061de4147530f8e264c3a8b1c7070052458a9edc6e304dd4be639a92f923364f84298839b203a2d5482d802927360c84913808710824ab410593db23f9082e372820aa5f3489c9ef8713241a16e497c9218a7c348642b0920d25f34be491353df8dda1cba9edc55d0b7248329e9c5670e614f2608d9218a7871c4c39853bf86ee102a9dec8eb1092021a9d8c02901054e6e1cd901d00b201548dd83d521492226444815496ab04845aa53918e0e0a3a97fc1d7228d2d5690c922702262d52977c07b053d4b9e383805922c70ccc0439339051d0c86913839b203a0c8401392e7243a4e6c8b1905b0092011c02291fd2336430415382b10dca46ec8ea83d50a1e4294874805525de021442092ad21e1458e973921d004e00241cd901d22c646ec153919b009e012c8fe90c125fe48349c885b924314e468b191bb25fe4be4906530f8ac20f1a97fd30d0736407402c92ff01094c361cd81d120394bfe42092ad25ae48642c6850aa2c70f5485285c122c64832973c02700120e6c80e82b52336013c02591fd21824b9c97f920ca5cf1b5c1cd901d0aa20ad48cd82b723aa0abc8dd82a31f063e0498694070e424294874829f00aa06ec18a83ab010a09e442086f7255a509c91543218546489c1cd901d1f063e04190905b25ce4c3c8cd939b243a0abc15b8545237647549c8920ca7370a8c9c2c5310e694c3e1cd901d0a620ad4153921d23761c54987920d00f64b52987c39b203a14fc29c921925eb4e148fe52e78736407498792f5243a4e6c8cd82a7056246ec8ea850f25ce43a29cdc2a3073640747c18f810dda09f413d84a5273643a49da91bb0556475418693b0a76b01dc84253b1a73643a40db8f831f020e7c24284e507e211629cdc39b203a071c0dd91d5075e430297ac39b203a0a8c7c18f81055e0adc15a91bb23aa466c98a807b00e64bd298ad333053e1acc13e827b073e0c3419f848507de0a62987c39b203a00a41518f831f024bfc906930f214a0154042884110964c5490e82af056e0ad48dd91d523364e4603d8721053e4cce18a83ab04ed4c561cd901d015a4c548cd82a7237601ec8b1c5bd22c54c56389839b203a00a415186ed04f60bf40668583262a47f42c692190ac21cc298ac55d0a314c3e1cd901d00520a8c986921d07aa46ec15380590556466c04291d50dda210413e92ad076248aca0e862123f94c3603a82a30736407415791bb068e4c06390829ca5ff16e490c92f98b82046c8524aab861a1212190c39b203a0c848cd82a723760ad490e83d5214a489c0908aaaa5eb48342e090a4a5df0e6c80e92e78382451a190c2a30736407497791d5064246ec15792e6a5df0a8c1cd901d056e4b9e90e831722f90c861518f831f020c8418b827b0f761acc35a839f053e0cfc009829b05f60fbc242432187560c8296cc06d01514b0e01c838d04dd4aee03183d105214ae637b827ca4cf0ddc267840aa4bf193430e51878d664b428c2c1910279460603581e1015145fe16e804100da42128bec6ed04f545d632b869ea2df00ec37290f1071a) (ReplayFast.packedGroup 6 0x4b4a7d8c4c9088e13c27c1cf831f66019c0328fb09f673e0c7ef80631f653e0e02b805900b6435a7bfc0590a861c3404493310a452efe3768acd808209ea55dc56524fd2ac64428000928b00ec9cd929f0c4104ee327813a842b01140b781f9042a19a249dc071248d242e386828e90ff232c368c90b0bf5163e09a8380873701c49ee81b486431b640168841107e4b6c3c1891304de250424882eb073503260648321069e489a1cdc70100b22504148836b097a2154454833a872301d48c64355805e076c129d3e70c41093e015940f266a4e92126c5f912750826039835481930e6c80e92f92376032410482a70722012c8cd42098736407410491fd005e032497c91bb214a01541908f7f0b1e021c42092ad25b6093412981b703be451c8748621044648ac4a29425264a1b44a27919b2636093c90e88438dd24cb2368c24d275a0e6c80e820923fa00bc2c790a500aa021c42092ad049a03241298621245625149929425228e077c8748223036e4b6c97c91bb1efe4c6c12782e12439093e421887f0b0e18dc063824e84a709342c7839b203a429402a820923fa00bc043883f0f064be48dd825305220f24368921d0dae2ac483d8454956309342c7839b203a429402a820923fa00bc043884125b603241c183af20ed1b4697c91bb0736407485280550b1e08248fe802f010e20fc3c1825305220f24126884125b60324a2a82e12336115c37284cb870609ba129c24d0b1e0e6c80e90a500aa08248fe802f010e210496d80c925f246ec3548701243a51548cd826f0706094c170845684a70e6c80e820923fa00bc2c790a500aa021c12692f923761c0490e86fb107e1e0c1e4828d064e0b849b4872e849b4be412683c9177e1032126c24d1576094c5669245159a0324099858f073640748528055041247f40178087107e1e0c97c91bb06421a440d88079241a1c34265828e84a72aec8ea81b7228e2efc2c7839b203a429402a820923fa00bc043884310fe2104956862124562514a1280c902661b4455886370842094a5dfc0c90b1e0e6c80e90a500aa08248fe802f010e2104956862124561b44099824d23aa20fc3c192f923763e0c7c091710fda483490e84fd00f22c3496b8124961b01149f5816f24f64b2255dc39b03da475497c91bb21d20f441cd901d038e09348529147045e2aea126d1d50b1e0e6c80e90a500aa08248fe802f010e20fc3c192f923760c8412690e907a20a34265c3270f01093612684cb159a134c91344cb8642133c3c0424d873607b40db824d23aa163c1cd901d214a015410491fd005e021c421887f107e1e0c42092ad01924be48dd83210266451c310922b128a1b442658ab1049e08841a68b0d07920a443f686fb243a1df43748b4f8d8a1ee2558c0c904022ac40b74b0d86420d3426a44cb8d262084917424d864209342658780959b0324099858f073640748528055041247f40178087107e4c8c97c91bb035606bc03c85fd241a1c3429146d1928a163c1cd901d214a015410491fd005e021c42092db01920e0c3684ab18736407410491fd005e163c8528055010e2104956932525b6032402580452336416c063931a849b475426b8ab1073640748a381d525f246ec852836506be0934874840d045e0f441118bbe849b451c2c7839b203a429402a820923fa00bc043884310fe210496d92ad019204cc310922b128a513c992919b263609bc1c1816f008a416c063824d01fa2d3a558c39b203a47548a381d509ae163c8528055041247f40178087108621fc42092ad01920804126825306ca0d7c55881610c421a5c915921902424a6c3b64ab1a14a03f45664945841247f406486e50dae466c90e82d7289d1b4613783bb2335163e1cd901d0412153c8fe4209819201341c882088b0f1b64016870100aa210441f92db0f06244c137894105220dac2488329065e218c44f83088723032497c91bb0736407415382ab055e466c8ea93e1243908262c3905b07224874a09921927f208221c8c39b203a1564104d43b0412487441f878301924be48dd839b203a429402a832112820c9c1c8458781920134104921d0b0e49544a24587a5f246ec1cd901d0412487438090a5055e14c4a20883f0f060154147832701920c841c8c7ed23aa1f9c91593f70d7e4eca104d0a50412159c2c7420981921bac026851a81934be48dd839b203a429402a90c1005641d48ea82ab039e020c42080f1255a43a406486a90e1a1c04906921d00f24ffc0c2c02b0a9e43c2064d0a50736407402a92f923764304015907523aa0aac0e78083107e1e0c42092e1255a0a3c1488329065e0f2c0c2921d019247f427983912432152c8b790f10a16466c368858d05ae082482d804704f50e46190870f073640740e7802b0242451c82d8203072248ac3749049265a0b5c8b7919a872317e41c881568193430497c91bb0736407401590a520ea47541558055039e020c0c2921d0192466c37583210e1e161ca2840c98dd60c8438782d701921cc42c7cb0d2431061683a8ab081930e6c80e802b00aa073c0418841109604848a3905b040602b406482fd0b1d03c641f93d10f06210412b92bb07a204a4357828d01e206122c7c6f9009e09ec16b87ed2439161e42092db073640740158321071a4564137921d0dca1c3c97a420987364074860802b25f2)) (q (ReplayFast.packedGroup 6 0x51a632c85b0a8af1ef4a2b53dd8b5a146e378851a962b2c545be93dca8cf235426d53dd8956090c25c823b27ba2c9410e929b042e19ac6c481611afa342c3d6927108520d8462a5271891e49c43fd546586d61eb49fc5463a4c61ff2a30c92724554d7e3e483e326be2042a2fc7a51a994f8625593e0a7f312549fc4875897e060c3e3822b07c622fc43a545d82de079aa16c71b05352e26436922696fb12aca164abf957e2e242218b7ca8b7090c6c35457833a1872a28d27117e550ee3e18810a85b1a1484e43df87be088c19a53ff81fa08aa9fcc399116e253c3fd4095889e02540f653f781c24a6a9f5c79d07814f9e14183e0a7c3038410b53dd81c22e8a9d9c36b0f8a4e9614183e1117e25749155319a1161a92912c7c30f8a34ca8d1d3770b61409e6868d8b1afe1eb462b87350eda41d491291df23460ad40f190269aa31e943d38d06962b06dc11f824106c62c525f9c67725312c5655f8b150d0a354243bc8770b8d2c5658a909d157d2c5624f84ab157f4c6458a824504762afa58acb1504722fca92bc68f24ad4bd69bf8306a50f0dac141885711560cda407c7c906d6203a5edc4c5098e2f6a906c4d32419425e38e8526a1170d8c17f507d8af623ea82ec779102541663e192869f33051c1064daf8d7a1cb2614c779185123ee40989010b8d16663e287a5098220449428ec685ff3e642ec85db0b960bfc6d788170d3a23ec2cc8d3b1942130424c87c51022256c4a58d91205b19dc3d287fa8b3312742cc821b02c2422a2ccd05912a223f44a4886d0cf615ec82e8751205a16640638ba4a0bb48ac64350598cf64c1c6548b691f471e9476348fb9b3a362c6a58cb30af613043e2881112b623ec6d486750a0a4e927c5c77916f136be2ed85d905fe12741af8f8b0d0a1a0c7d1907d20ba046c09181210ca213c423a80bb0ed241743c092f5211607bc0f6816302b636bc31d90589b5f2a7c54d8daf0336009283ec11b20f942263a88bbc9f4712742ed8fa320bb112c8454fa38bb20d7c66e85db1aee3e6469d84f10236048c1b284cd18c2301c3c0828301fa1de47d1908911e2150c84b4f8b8bb2176c9238f8b1aee36443138d969f170bfc24e8f8b024208727c5c5db1f32176417f835f1f16491c6d787692766048482e53b3993232b43138ca8a0bb1d4482e80c7174a2edc3138bb09b5f362c6d486271b5d41666548ce30ea21de4851905901fa40ba9d6d2850ff54e962cb80bd018e43045de5369a50a48aa97ac7810ed235dc64c8d8b0b2a1d449144f8b893a202495787af0f621d9c28a86bd0e761f447c592478d1a1a827c5c52725ea13049238d771b0a35fc2ca87c50af619d42f088151f164be64648960a48f491c6d08d9719ce14143e2877923fd491e3e48521248e47b466e850519c54bd669b8cc91a8a1f0c923529f8d06205c251927e85ff0bfc40b84a30bb21a0c93fc809255e2d3e3778b4f0ecd491e3bc8521241d47f63bc88148b2b1de466b42ff9f3217648fe85951a76345417f8d9c91f31a149c042ff898212441b5841b0f4e48ac4ad88b512960e5c3fd87f90c920bfc42a4595a3fa3e642bd88f91a9634941b584910b2a2ef434284a1043604fc91788b308360e6490ec7ab1b5116562ed85cb040216546d450a58f92204247cc57b23fa3e642e5867b0ea2487467c90a5170a031c2cc88f9245f21b491550a5a3fa1d4433d857b0b961a1425090a50439487624c87510cf615ec7cc85cb243a1e9c3ff894912a221b447e8599018e2e44915c4c1244f1f14408521d89321d4433d85cb0d0a128410e80bd0b3223f44a887a70ffd165633a8491243a1d443d687ff12a2254c47e84e10b2a48642828ba4a43b19d46c58bbd0a0a031c90c91bb0b2d48662488675018e053c108520d821249728fecf990bb232846438cb318fa19ec8eac4c10f8a4a1c94c49038e2a0a6a457c8af120546ee47e886aa3372f243948bfea2df1c7429550a5817a429498351478dee09e2874c5810cd142964a888fd0b314276070821ca117190c593863b1665190e3219290a0f71bbc3da86c50ec541d662b84311a1941560258276a09305cc3de840aa05f2f5c0638b4ca05b1d4433d930712a223f42cc8595018e14145d84f99899217642ed811b02460d8c090836524ba3e645ff8bc90e6a2f5c8608b4d180e031c8168729180e2f5c7ce808115923ec4251876920aa306a816cc0717ae205c3b48c1b0e5241527ccc12121820d7c1b283630246046c2ec85db2092205c39a8769205a41d4817907b1f32466a83dcd770e523182817cc250e5232627ccc0c71f3240bc3a885591b1540b63b48781211640b48a390e901fa41ec66e502da05a427c84e80c70ef2337284ec77918e9422e3b48b6916f22eac5de80fd21394126090835f06ca0d8c091811b0bb2176c8b790c12116416c82490a4a11741cc8508fa5206a422c8cdcba50e522d72845c2392336031c612908b15c9466e6308b2d21170adc223908aa2df0d948acc5db0e69451e07e8c74a1d303f467650d78dda09e2860c685254142763a8909ca14b42947d88fdf01fa337463a8b7915ee031c11c903ea14b1284251876901fa337463a8b7919da41ee06390558ea2415283bc27904ee1acc004829ca0eb412482dc0fd1851412607e872919ad407611c8ba49fbf1a1410e4fb380f2) (q (ReplayFast.packedGroup 6 0x532a7a4c5bb1e91542e32e86632a1301ec390938f2a0f4b04a82c7d50c393b4e76982b51ecd540e915923f02f154067798e7f1e8a3c547ab870d0a7e4cea49fc5411ba9055649f8154a9ff1b9c39849198a862462a7ec1c90c063dfa792cf250a9a53f2792cf250a823caaa7ec5351e8153ee35c86bb0049538e37880430ad2538a51dc9a503f628ec4e88a43047a53ea4d2c1f903f626944cb89b51346090ca7dc5cf1d3925be0fc81fb137e25bc11c8998a8071ceca0154f983fa07fc27d8043004953de12e804100492bfe0e7838d15fd53d6399861ca9e732345af823d179936be3738daf0ecd531602594c4a9df1bc4a7754f185fe3a32a22c05b288953be2d1808aa9db016c29154eb877605baa74c6f129c5539e30e92c0a9cb0fdc3e854e38b461462a6fc05b0562537aa70c2ab29bf076c044480583fa07fc40254dd87a630aa442c88501052ac6558826ca9b707eca6cc2ff1d45535e2c98551264953569c980009daf1f7476b54d384063a7a6e8cdd1009e010c6e24dd19ba2010475f54d18e2a0a7240ac4b909b90f5e40a83d7066d418e390807b20c5533e1d88278a99b031c10754cba4ea1ff2a64d29b008a516a0d2c1a1034a0092a63c1f30ce6231aa62c3bb27d5530e27d84ff0b5553063d787b10d9d52fe2688691034e08caa5ec6bf0d661ee2a5dc5790ae21c4c96054b789a2065411754b18d22065c11854ab8d22065c11954a7898a1de4927531d89a2068c1174989899a20824c2d1ef201a14e4900496d9312090c4b643f392d2090c4c242ff85fe0fcc98e548f852a116a8c7c4af10110fce17f8bff07e6463aa46c68b2919516e34594b0a31f516c6a9515d8916523a7eacfd5231e0abc8ae545f903e48b29f5c6f704fd49be34594aa9aab129c9f543f385fe2ffca5b82ff1aa62e946bf862917fe12e41f988111aaa258a83ac19b03d935566aa8abf891210b446e43f3957e1ef43e28d851a6e067430f81ed07e610326aad4b91a192e4e41d864a96c3529c8134b1592963e8a55fcbff05fe41d4a5c8b6108860e0c55f823b1aaa349c915895b1296517c7634abf97fe131c20982ff162a2e4c55f922b24de249aa5cc68524c12d8683a838308260bfc5ff8b150d0652ac26394b717262d8455f848b28c152de11d8d52a9570584a58507585fe2ffc58a94ab20e952d6071929aa9671f0c2f0857b0cea4be440854ab9aa608eca558ba50e9212e434184af2962203409f879d1a1a104c24484db11aa22d41cc836b19320e7469b844918ad52aea558d52a96312bc10d54ab8476343424484b90826136c46988d510da228440887c51a6e2e9464c84492536315c05e94aaa6c303f43bc833aa0eb0bfc6a98413162a31fc83a8d8aa58f136c926c4e3102141d65ff84b909b623544a59074a2d7038c10c502790361a82451c67f23a913ae91587c526c10c2e3d387ab1b010bfe5ff8b1505fe0c2c24e84a30942228c1b28c9918ae2e946868d8b0862099c3d3908b09d635fc3b6814f22d6415485d44eb89d61a92185c36518ae335c19382ff162a2ffc451830b204e34dc93f8c991b16125c83a894910da1654a4f5075a05a35fa813cb15204e0bac64c50278506409c07e8bfea04f2ffc26183351156257c913430b86162e9245cc683258d169e3bc924d10290c2e58a8bff05fe228c1b286852182086c0af816104ee0c2c27785a7204d0c2e342821b02c2057c13b813f218202f464c8c5720ea35fc68684910f56099c1ce916b11721db4452830b258d335e1af8cd691470d9464c94b10942315c6bf92a306be35dc66b82eb2966362c345929b043602f409f81611a1a124413387ab073a228c18254b39afe12643a8902d12a22294183830904ce02f49f58d0ca963361c11e8ba4a95f1c7c14d54ad8bd204f2185c749061552ae133830aa4ff128c40b8fb08b4f205ca54927f0b4e1a92a54c4a3255d529e327861c888b131c3e48444a94b127422584f0a94701cc14c54a185d60a0c19b549f898e204aa4ec38510c50e76248826708620e729f5c161042d22be379827a8b8f0cec45785c6a6c704fc9f5527f902e49fa963c817255d40763e2836b26c6204252ec3f500ee4b1a17fcbff05fe407459344458306205491f822a85ff2c9c58a8bff293a111440b82ff0d49111686080d1254632646bb8d8b0ed21d4433d8d8b0932297453090c109421a1410d8045027e131c3fe8949129e21b445b922b102234dc3de84c9088a10fc1bb815d0816102403b8024888b362c6bf87a5093234343b68433073a474c133844518ad21d607e8874a93b361c1208b26a937218c44f8306a93322b419d48b180ee0a6242bc6f304f10f7e25f81f51162215c45f88ab07bd22b643c88aca92f0a0c19a47ff8ffe4a2c108549588ca0e5aa49c27929231bdc379880ca547038c951548f85d60c223ffc7510cf61ffaa46c4af255d4c1e33d9306914722dc451548b89b611841cc5489814211340f754878d1a1a8aa42c6c50ecd520e26d88d310da50eaa40c29726dd51fe41788cca8fb12ec26d4b15962a2ffaa3dc7c328f312ec408547788524caaa3ac9551f452c561b18b151aa551ce25580e1042e05640af909d0ca2023c0129357022e02eaa38c4c7287551be03c81eca8db1764340869e81a703740698024962b08ec58a8ba4a8d7176407287612345) (ReplayFast.packedGroup 6 0x3c52029c18b00a6378416c817e80a704bc797872504ba024429881fd03f207fc01782071e8a13f40a280252a32014c03c824f1cfe39740e4808910824ab49f48180840f04bc03f87250122147c2ba42058dee50e20dcc11b1c7104be0578f57025e0484706412f815e3d5c048855b1e8a15a46f0805b0ace3d8c37f853103fa197433181ff025e3b44972804f0df206e472e82052a320adc03980771e2a38e473f861b2872180c4228f7b0bee29da102c0af1eae02442b48de1037239740e8812f1da21be402781ff03fa4b94014855b1e8a016c2b38f630dfe14c40fd8089107e1e0c99194ed0b6e1f9c2fe8e7f1ef601dc7799171079250e40f781ae837304bc768804f015e3d5c04885671ec607f40fc87e7030353ac7bd412f815e3d5c04885691bc200a40978e5d009a02bc7ab80910ad2378401485671ec606040c5c7e71ef506060978e5d015e3d5c04885671ec607f40fc816f076605fe3f68f14825f02bc7ab80910ad237842b38f63056a1b642ad8f4500b61bfc29881f1281e20fc3f387ed0fc24c8c7bd8f151f0253b42db85fd118a17ac779409182fe00242c28f2f29b6024471c807500d23d146f0854512b23d8a07fc6e307262222048d4db02fe024473f806b00f2161a048c5851e5e05fc00480af1eae02440c08de1005a00a47688e0d0df206e2048c0af1eae04840bf8053025e0a8c0488de11d460704041883f27a2088c2c4817301de01f477994db1c1a02b407f83331eee1c6429385fd03160f4478a82e10ab23d8a097c0af1eae04bc0918de0825f16240b9817f01de01fc03e85851e5e04bca0e9518825f162477982570b0a3cbc0bf8053015e3d5c0f8846f03f219540fd81211d4638340e08223015a020c4e08b41108220fc1028203040e20a407f8e5d025e0cbc194940b10c620344a487fd17951626a6d817f00f601b42c3cf450a8637822c2c1fb29b206042a78de084ab1bb416b8730830302bc0918f5682ff05fc7b180af1eae07ec0918de11d46156417f417f815e3d5c0918de125ae3d140fd8ea30a860bfa057cb571c72547c057817f1c1a01240c0855f00de546a0c0c17f1c1a02bc02484fb16ae38e40c08ed103e23784016805504aa4cdc0a28ef31d96021c2c3860f1ec503c6078808284ab2d5c4b7414583fa07fc12f807b004902be5ab8e392a3e06047688f2f0dca00ec27985cb0caa199c2d58b571c7209540bf8e0d03e207e40ff811d1bc2152c02a9337010e1abc42082fd255a4b6c07693ed284a09bc02285890b0a124472e85ef028a20a405783091196227a99bc2a303023b4415382b505623bcc7b195071e291abe372803b05b74cdc98d418182fe38342e5866703fa07e432a81ff008e06043578f4505b639fc03885bb1c710b6e35782db02fe38340b98b57023a01f25abc17f02263832357c07900de3784029817f1c1a172c3578e7f16ae0b6c77982d71ec61c0499d82d31e292d5e5ab8ecb8aaa37825abcb570a6205fc706804700de3d1429e85331ec63cbc16e917d01ca4eda5abc17f1c1a011c12e81fd03fe4b9401284fd1e5e14cc7a242db85b601cc03d896faa3e38e2357c317008e199c0fc865503fe03b455985aa85b705fc70681ff008e07e42e586550cce07f40c0d2e50b560c5c076417f8d5e38e40c0817f21a63bca0c0cecb12de37842e586670caa02f42d885310a960d44797417f92de378402c82811d961abc71c818105460aaca8c8f150dda0b6c03a8f450b7205fa16dcecb28aa3974376896f1bc200a40fe81ff25ca3cbc2c68ea30406072c0428841255a212c12680cf1ef60bf4a6741819d9609744b78de10d5e38e42e586670caa02f42d881fd03f207fca1a8f6303024b9416b8f2f0b1a27c45ab802500965484751418180520164043883f26461e0c420828104ae199c32a80bd0b6207e40fd807500e23d1473f950109ea1c348b8852305b6060c0c08bc516820304414543592de37840148059010e21049568ecb0b96199c32a80bd0b622f0ca248f2e9d9725bc6f080290d5e07c47688ecb1ec6155c15a86d92a263bcc02c94350642021aa89c6af1c72434e1a395129d971abc71c8ecb07aa3bca765ced12a3a3cbc765896f1bc20a9c8694ecb8b96199c32a80bd0b6214c476550d392de378402c80290d5e38e40fd8087107e1e0c99194d903f615747a2870d22e2434c291828f079239fc2fe8327073554764b78de100521abc71c854b041623ac1ea88491de60164a7bc2a7010d25be35781171c7121460fe81ff29ed1abe0fe81ff0d5e37844288ef30b7a16ec7bb8f4509fa1c6403792d10aca3d8c04e802504ba3b44a8e80a5055225bc7515523872617e468848518d5e37848bd8850aa43080c72e55078a1e1c5432e866300f6541aa8fc5bb1e8921462de8f768d5f01fc07780bd0b9604920bfd32d1eed03fe12b88510f060a3c14680ff0d5e05fc412551d8136028ca8dc80525a1546677982af1ec5545e004810e920b241499255158da60abc395551383fe07ec717c073021d28ee33f849b0ff9273698489b1a48613724d2ce350a7a38ba4d0c1fd03fe07ec17f809d014600941f9c1f903f60fcc4d08965049626c21f9c3f312f208e44e643f3848a0fca4b6c1fb134a28ec122896caa233a642dc8ea4aa1f01ec980550d8aae1b6415a94349e9316f47a454cb8cfe))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c32e866303f600f40f081ab0122097c3ea94f90c3a4f94051852d1e4a0bfc98b4091807a0784151865d0cc602440bf86e70aca53d455d417f8356024427e8851007a0cbc0c0817f03f6028c09182ff0a8e15347a94181835600f40f0865d0caa07eca7194f90abe1a7c17f811703f61ca431f8e7b1c6a088c4ef417f83023b8a048c117035600f415180910dce1cd404f88050e5d02460d5803d03c2078c0db82a3065e0244298809f0652538c09786670cba1954331817f1cda38847668b9f1c923adc09482230c061c040c3417f8cc6197430d858702fe3bbc7378ee71c961bfc09482230c06061a0bfc1fb037205fc15481811cf617d4111860318150ca60fe81ff0ade4b942c24091807a0cbc0f0865d0cc6186c0d581fd03fe07ec04882ff1e4a538c9728061037214ec194432f85460cbc0d6c2071d1906ae047803c812307ec7478eef1dce150417f403d807a0a8c0fe81fb040e06b4736806b03560fe476c80910fc23b320d6c1ad007a0a8c034806d00de01ac70f8e6f1cee0aa473d80990b823a020d6c393054600f432e8663012206b41f9847707f2132c30c45898b5a14c404e85eb11121d9c1b1896d1341132e01e82a3072602440d683f308ee0fd41fc811d040e07ec265858901520bfc09180430652151c0c045898552382433381f90cba19540fd85630abe16b434f83290302163434b8ba9180a08e459544cb9dde1f8477e4477854619743318e7b0552541473743f3854607f432e866303f606ac73d82a91cde1f544788622835b07f40fd81ad1cf60aa473792bd04be53e473a917b1d0207ec73b853705fe11dc42d83f288ef027440243f38b82387a048c1fd08ee11f40fd86e7283202440d6872f07e61c5420843f388b213bc74443938546081c01e81fd03f639ac03581ad03560fe41fa8e8d01220cba103c041025d024639a865d0cc6159430c403d8546081c0138043008200f401f80910d6a1af41f982fd0eb61d642658dfb1d1a3a5c37281231d3a16341c9827111164b749f68bc30a621cc474f43939c8e0e0c1c9907b1d510fce10380910d7a1ad415183f30997002402181fb013a0bfc39892d11e490fce103803d007e010402181230cce19542d6876908de11f46fd8e8d1d2e391c74e858d1d6620041e295231d51024610382a30122199c0218655007a00fc09185ad008211bc23e85ef09de1da422d8801078908563738766815f1b9c9e14091840e002401e803f0082010c15186670caa048c04e811706c616b4057873508b2085438e87d5012108560b9847708fa07ec2088721042a3c9417f8e9d1d3237ec74b80650c064eaa057c207007e0104151846f08fa0fcc377933e8123024405743f388de11f43b1933f001e0044a60845a840f05cc15186670caa048c1038117099602a408e88050bd6183c42285ad11121d9c1ad872f03fe07f415180a9100a199c32a88450b5a0a742c480250cba1a7c1f9832f1d19162632e865509fa4dd42c4869f12d922260fe81ff29f5211632e86550cc615aca7c855f0c361a7c12f806107e60cba307c17305461974331835f06c613bc14e92690bde4c842af861b00c24dd41948f490b0d17be23786550ed21d9c37788088bd707f40ff86c70d9200922c4d5111d3916162c283290b0e16ec0dc8ee68b0f38d41548e228b0b197433386550cc602345cf85bb1c41132e037806d022e081c09182a30cce197432a866303f6024c39a84cb011a2e7c7468ecd0a7a0bfa265c1fb06520cbc17f89a5099616ec7a044cb855214f4773432f9d1e0aa474f43299dd60aa47a942159ea63d042dd8e34840f0a8c09740918cc619740b9861b02fe060404881b99e820aa476141819d7e0aa4795417f9cb20aa4724412f863222ba057c6630cba05cc30d8ee71dc6392c048c6030bea06fc5984053812202bc7ab81811bc2158c7a2856d1ec61bfc29881fd03f6014c47093230b6e1f8473f8f810fda01ac78a83f903c206aa029c091015e3d5c0c08de10ada3d8c0978f2f00a63b44372803b0a6207f40fc90f11cba00fc0b481e302fd06060978f2f00a63b44372803b012214c40dc8841255a20fc99192db03023d1403f857527d214347bd8f810dd21c443c8872f0f720a8c26541b983023d1402d812f1e5e014c768803b012214c40dc808483174cd4a074181825e3cbc0298ed10076024429880af1eae15847b182b50316060404481b983ae3a8a0c0c1811cba014c76880af1eae02442b08f63056a04bc79786e5007614c4241866703fa19743318841255a4b6ca12932504de244c3f083831f02085470680c7023638e404880af1eae07e40fd85db0a5e3a8c73f82230c6e2d2a0c5c0af1eae01540dc418180a63b440578f57012215847b182b5025e3cbc372803b0a62074487888eb10920002029c12f1e5e024429880af1eae014c00480270082012c6f08e5d03023d142b08f6303a2237c47588490b6a02140008ef300aa0a8c98083471c71060602980411bc2016c0258e5d004e024429881d1010a014c04880410a3e04bc2ba82d70dda378441f93230a1a062a029c0531ec60b5c0298f6303021bb413e83b11e2a1f940c5d4191f0106060578f570122014c7b1856d1bc215847a2805b025e3cbc37685311ef64fa447088eb264621242868f810e22060472e9423281d06067bd94550fd6) (ReplayFast.packedGroup 6 0xec85b482d807243c2098c1f7026117960fb882c86eb13e42f2425b84b60dd24acc49712b1277e26090a48fab126c3ea49d980764fb20c0c2cd0301242e033890a93a31bdca6749c58a9e4fa2126c039049927060ef8a5c936b12ac84e49ab85a64cca4d2c4cd24b91d6e3f091dc86471bcc19143a987521d6a307c6f50c1d268e0278ab29173128c45c49a18d16463a16ec2dd177d266e2b593b68a5b01ec2964997809e45924b6c4c7248221b44b6496f899a52aa4b6c93f044e1ef40b9861c92b319f4a6649418cfa137493994cc927f131c4084935893619fc433894b041a4d8c76348e7852a4dba44fc0e11aa90556056803102a922260bd822690b74bec40848598af619d43254851832a13442034847a48a0bfa422c48f20591f5633f820e8ec31a2410e41718ec205c23cac04105aa04ba191c047064609fa1f3c02f0dae1bfc1f38089108220fc9569323284a18a4a7643e78dfe00bc36b863d0c6648eca1243e587ce11841f2475b826a1e523acc0591281183e026851c8b1315ac8c1458580761b94a1244cb8dde4ea223ec3830ed911be49a828e87e701c40874393941a271411e899a865f00ec372931a84b300649a542258ace53a20dcc145039e4e5444541ab8492090c5504187847a2aa20a2c6e52585014e36b9324807b4afc3fe4027808e06aa002c053007a00140138145030e0fcc0dc860f100207c6277881a837350840138145030e06e41538ef90fba3bf20dcced71db1061e15186e7063204bc048804724d21af43b393210bae1cd20a2c6e70e2a508a048c04f025d009e013803d0dce0a8c39786bf0f6620046f84027807a1b9c151941926a637b2002c053007a0a8c04880050de604bc18c804b008e533c013804f04f20e0c0a281871bba1f9c6f44187830e39647048f6b1e5607442fa86e1030a239c95a94d302ad061e15785591bfa392c77c8ee327d207442fa88e7256a055c1018e8e828b014c00286f305460c6413c83830122533c097804f009600240238265007a1974331818721a61f5430e8145044a06e471a8e1d1c8238ac2ac81f127d1089673d87e11d0906e60dc86051ede3ce473386d7030a07c695b93d8837307c40fc81fb0372096412d89fb1356276424b8225293506e61978e670372385a197c32f0fc23962197c1b90fc238220dcc055015a419c79587e71e69051632e86630c3a009c6e88dbb1b6636fc6db8ded09e64f642fa8129015a0174302885914ee2092002c091007a0a8c10381451bba06e4048803d040e05146ee82a321a636dc0c38dbf00f6375449f86ff1b86001419384ca83731f543f08dec828b0a8c048803d040e061c2c28145037201ec7a080730b1106e61518091007a081c0c38585028a3b3401681c900ae197433187d51ede18740dc883f010a14c42a1852d1e8106e6991850d257a3d020c3c1fd0cba198c0fd807711da0fd4a0386190369051615a803d040e024415181450012251c76981872a163b0a0c3c5b90b82023408d8e20828b015c15a803d040e02440c381b91c92074401584fb0ab2199c32e86550cc605145cf86ff108e16da0dcc6f109f601340a2851b0a3a168c2bb4187856a156410382a30cba198ca8481fb0aea53c2048c03d0372061c0488392830f37340c38ddc837300f415182650de604bc18c804b008e009c0278279070606e408d832f1ba237346dd8db31bba074c46f85f511ce4ad40ab82031b850cbe3ac805508de3c447958e590a9e076c042884911d6142c2c1832f0ed111be02a8559056e393c78281d125ee237a197c46f08fa0f044008f73056e3c820dcc1b9054600244a390d3065d06e60dc8ddd1b920ab46e6432f865e21143ad8f0d056e3d4a422cf19056e3d9a3adc5bd0eb338d415b8e2687e70fcc6e28dc9054a3732307cedb054e3c0210ac6e7278e08522f7c10f02490cbe6ec8db70b7a3792103c32f040e37722f5c821101116262c38ed30b8238d415a8e208b0f1c6c1a493748b0b39ec15a8e6c899700f46ea85c11bca1c6c9ba44778e520bfa194d02f180d06e60dc832887e70fcc15882ab1d6d0fce76f82a71d750e4e78882b51d75024615b8090865f0cbc77782a71d990cbe15782b51d6d0ca678882af1dbd081e6e482a91b8906e615b82ab1ddd061e15982b71b8902466ee82b11d9900f6151803d030e02440fd82ff0302097c03694f9259e3c920d6c19d03d1060638a94fe807b061c0d682a3040e00f40bf87350301061e0d682a3040e024401e865d0caa061c0bf81810ada15ac34f86670caa047405180930b11061e0368531012206e432e86550246061a0dcc2a3065106b6048803d054607ec0d6917b1e3206e419782ff07263c2409185b91e190e4e27e809d02890cbe788806d04be53e42a68f04865301b41af809d100a0a720dcd17b0dce1c541ea87311c4e15b42b28f491e1906b601e81ad022e389a0d6c03d0546081c0bf8f110dce024432e8655024606e448a81ad0a62024c1b181878d3e061a0dccf0d0b7a3c620d6c11d02461b9c48a934d0ad64c820d5c6f3064609ea0c3c1f91342061c0d5823b048626d20d5c9a3047a290a0c3c1f903f627444cb824913c50246048818727ca3a3a0c3c03d1d260a8c15281ac83033b341528eee82ff05fc15982ad1d6d05fe75d82a91dbd024601e82a31d263a7c15981ac807b)) (q (ReplayFast.packedGroup 6 0x1ff4571875116514ece00a800902dd49ce4ac92731eed4eae25d94829b9308fc6e453a99346215c3dd85aea50319549408004a1a71eac8695395a50a1ff29bfc36b1cb94dd63dd9055042d369e37b87b49a3334646d38d229a331e9c68c41b9805e06e29b7c6f304fd33de4cb827f0de616aa61fccf7187e30d420a8c4aa6c7039c0af82169b7f0a0c2128dbf27cd3a1674284daa6231a240af9310a6bf249c4ef5353891e10545f9924ba4c64caa19cd24b06714d2e0c18ed6a67f105c26293b2a67731bc1338cb09a331e9468c5337829242d2999d14710ae201a990c48907314c5e0b98908a62b234c7bb531181d20862986c48909bd4c0624787fc8f2f1c743cb4e5d85d6124442a48e7a8b653240b64295899e0a5426388e71cba10223fcc94b0ff20e26450885507120c1a7f4cdb11fd232c20b8c4ad02e14bee2568484a44f124c91352ef8dea1ee2972c6f30ec5434e24990d322c94b3e20c83e29b4f1eac6d34dc9898e37221bfc37f081149e625d9278a5871b0c364877aa57f1eb433b814b27f1255e4ab8394a57b12248ee502fa05e234a878c36b082a43c295cd16525162fca52ec42b26e62972869c14f21a54ade3bc8ce8a55f0f2c19b440b86fa102a954c701052142de33f90b6867b0cf446951dd8976477294bc5430e1a248a940c74929511e8e3d187a90d6149a638986ce9e57134479552658f2252f43e84387870e0c1291dc295158d39ae20a8e6aa44f4a0446a91dd885a137276bc4c126bd20c60a0814d10612146a5b81951dae21428c7c6ed04f90cf6920905c86730cf42318338a307416493b50b7a16e49da8b2c4930cf2053c10651638f7a18720dfc36b12b6257445a88bf073206fc1f150ff90ce0832823c04f208d43c626c926b072d33de8788cf7085234ba878c417083a3402869c869073142de4a984e114b9429602392b89e1b3c34887509d8cb216b277ec7c51df941fe7b188d28613122c184507b801205a26f6c4a91bda2032833c4c7044d41762638228a05f12ec94b4e1f9c3e40ba824cfcd00820ef274ece5910c9387e70f8e9c8d7f1afc397502f9c3e34ba6eec6c10e2e37740124fe98ea236627eec4b509b13f6e9bf87f89f9b0ef47b7827a9f771bcc3b241a38fea4fca0cfc1a3033e00921ecc4c1127e0f641134fb99f863eec1548fb89e2b3c544d04d9f8c7a367a7ccc79f104d3e063c892930f653dee2f486689eef122c26f4e59898e39627b9c94920593966920886d1cb13dbe1de86f707813dae03c81b0980b0ddc6024ded877e1bcc6f64f6390da24fa435c86b061120f6262883c9eaf219c46a828b8976137a144c28b051251fa7a9c86d1e93131482e4f4585d60c127a0d2631d8d3ce62c589d89e6b13349224f2f82923b42795c691034e08da792c71d0fa13c862708960905720ac0444ed79dae102a78ccfdd1f9a0acc7f149119de624442054ecb9d963ef487e82af221d3c561d9945a962320849574adb95b62c446254f118cf212340a4820c9e1b0aa487e4e0d8332520258ece0d189610ec58e4f098d821b1c3bd4f05899a13c2588c42508762c4272ec7bd02e63972780c49b24c93bf63e18d429df314dc8014ef386ee101a775c23300e24912773c4a502ca039c10b4ee3929221b44ef4edf8f660efa76dc779229539fe73f8fe89db33c8c7ba82b31db93b5e38f807305393b4e38887d09da3126c932886f28e93b3676682b1055643b2766cfbb054a3ee2765cecb055a0aac7e14ecba2020adc7dd4ec3898a50ea75fc7e922753a5e1418e969d770e942424eb7856643b2754c93512b53a8e03581b09d3b109c58e4e9980da1f5a74bc42521f93a4e91f949e9b6736cc4aa4e8f89763a22746c17308213a2626f8e8591a621b482e4e818cf616443fe4e7f9fb60aa480c4e7b896a107c26e4adb95b610d420f8c3e95b72c4420e8ada9cef0de409983bc9ceb123c3fd4e6f891a122c5b34e6d884239ae22e88d310da12ec9134157897610840ab4e678976055e26e922f11a5054e0cd85250c3d000e0ab800302a5397649f923f044d396649f9049044d393e21b845c9c97098c6f24e498c9a51a2474c19311d1391e92182269c83252c3fe410d8cfe126c720820c821704340854e41a5163b1a435c8a510d51196232833496b72ddc1418b5a9c7301dc14e4e2b8f660f02713d2a90ea9388e0ae8165004938863d983c29c3f10e42108b109c3b49cc26f4e1789be490c1144e0d886e10e456d4e098bf24c426fec4b709722f7a6fdc0bd22b937c692093088217042c012479b82b600921bdc37b0f3537b61df83c1009609ea6f4ca93152e1b3a6f2c3790049378698484c32931377617a83569bb344cc04682a921fd0bde93d82f709093756023917c9b9b12dc6e64dd1a4e611726e6c4b5198d11ee23d83c4910f24dc4434dc9936205e2555c4a5073e2aaa6e2c0490a39370e03682989b7f119419b4dbb896a49d26dbc83b09b936ce41d84de980b13442424bcb89a60d5a5dfc04720fd11ee23d83249753129c10d413b8cbe04ea5cfc2c526290f9e29b83e696af1c04a8a4b3180b25382595c54329bd093e2a6824e95671a0ca354aa98e424bba550c2c7276906f62a481bc94ef017c8b14a5d89263e622dac5590b69290e01b930c941b1bac9e949fb856a5112105c059284d00ce019820a93c7) (q (ReplayFast.packedGroup 6 0x45c4291817d000109ce16a8dcf05ae3c4c46182a30fe61fc436a8f1d1c5609cc6d346d58e021b543954e2b932e11c43f8847f298a38aa461c5510a8a3c1c785871d2a6d224e16a85291b9e3b8402c8e7305ae3c4c151939f112a4e4c44988c30a621544a198f0691871f6c78e94c51ca200aca0a489385ae14a47898ee1054639cc9cf8891255a0b546e78319062e3c5c70088931e0e4bfc3698ee11ce64e7c3c1892f0e021caa449c0290da6535a391c593264914a616b82d505461c8c73893551de239f402c870b27de071c44a939329aa3cb401780890a6254ac21e83830a520d849f595328a5300240258e5b0a524e3221ed3ef1126230c1e987f1087a135c40d8f74a9ab0b5c3f987f10df24e8e3ef87b31ed94d563f187229f771fd43f887d89d0f1fd49a34e7185ae0b543f18dde8fb30c647dd472385ae11fc23c840705aa0a8c3f987230fb23c946f747d989fa1fd433284830cb6194c12e87d91de239c477f8057038e1c743cb95370dee3b9477d93551d051f6602c87d90e3a3dc47439079038e22549c98e831e76000497fc53128653a0e2a892fe8fb3016427e87f50fe60974a9b86cf0dee3a0caa187d90fe6196c33087d10c393a0e7418e7d1e5a3db40e3802f04a54d5642092ad13893a0e2ac8e798a9e3cb2391c2d708fe11e420382d505461c8ca9b8e792a563a0c7c1c5450aa23c9a741c2d52a92375a73ccf830fe639e43e88dee9cf34d547418e78a6ab1fcc3e88e869d070f440e38e83057a41e47a14e838fe6224c44a938b27264e8c04485fd005e1f6479d4e798fe654f2391c2d51f060b5c23f8479080e0a8c37d87231de2372c7388ee91dfe151473c883f26464d5273cc1c70a8a0002391c2d505ae0a8c39187171ee237bc7438f4f0a8a41e40e394d511291c8e16a8f8305ae11fc23c84070e4639e41e88e7d0d661fcc3f887e90f663a0a73cc6fb05ae0b541518291112622549c5939311ea1f4c2fe954d1e8639e46eb81c7274614c42a894331e4d553616a85230a6255242a2954ba86654aaaa4c53105aa377c29b94331ba5551e3e18cc4aa8b3cf429c8df29da71fcc76955438fd23e4a5ccc54d0aa63ca249ecf5f0fc63c3a0c3c187127a550c11f82391731550e5fb82451695550679187e31f2d54fea9f853d0a923c9aa9fcf3f0a6e3ca2a9ec7d11dfd54ee38c8784aa731acc3e755378fea1fcc12e84fb0df21b3a284c6db0be6162c28455358dee54ce3ef8f6caa631fa47be552f8dfe1c04774552d8fda1f8478f552b9e863cb429c8ddeaa5350cc2ea9448920b162c36e89050ba5541625195048e831d0433455278942085aa92c6ed05ae0c6413c47558e720c0c3aa5523875e1eea237c70108dd54867dc82b5055e43b2a8fc4b92609547611982fe9fbb10847ee551b8d1e13341195519805e1b74a1250a587624292429c06b007e214aa8ac3c90f0645c2a89c2d71ba953de01694f6aa230c5c4d14dd5862e37529a2c70d2689542e87790fd054e3ef2138c03b04e1387691e82491c39520ea419478a6774cec6904fe1854a3f82a84cca90ea23642a83cb2d15ca031c55a507b802a41eaa40c49d290213c2a82c81710114fd69fa8226867b0cf422e5501882a136a8eec7130a4d40be3e18489205e4772a7dc489085a4eaaa7cc69329eb20840b854f180e65342a74c4c70455538613b827900121acc3eb43e780b60f9a595c02d1655534e11f94d29e0b128478253fb8dd24fea462c03711890c861578320a50f12f4943480f8982203a80ec4c1203919160388644997f130465f54d9891a5362107c497041d537e43394349e433c8491e4e41891e3902a6dc013001203b285cc25f217153669b9820ea30b056c8c2528ba5164c1aa69c4b91111533e26a8484a99b18946a74dc58e421b3a2d4c5a91b8923b64768618a9370be43a34c6598ca31443128c5298cb18d43158c6488f711ec28b54678ffa252c25d9466a93312a44065483a7b2258242dc85b0d3152062398469077d51fe0b081eea8eb12ec982546b826e05a2a34c68b1019511625d92fc980b07ec60254399c46086a280c5010d961b043e88622a86b1234107428b891e0a2a8c2c5e92309509e0ce8ef2a8470d4428a90d50dea0f0aa10c6e90dda0efaa03d2431eed18bea038b350c5e368aa03c6390c4a2cea23dc04f08f52e363e28b8ca7e718b431b8c0a94d319bc3368a689283125c4a053ed8952530440651a781be0092566c6f3159946161bc91849e1b12e426f4bb39e1a43ba5a2c6710ce619b45d9479b808a1e6a55ec60f077d06ae87783032221061e0d5818703562af41238b448357092c0d541878482061a8b3c6f10a2937163788dc4a2b700fc3cd80a89fdb058c0284b6b891a122c2478b6a9f9f079c1d781ec9e333fb48ad8fcf05520ad478c515b9fda0adc1568f189f9f3f3c15791549fdb456c7f682a505623c627f6d1a7054e3fb28add16722b60aac7e9447b894a0124026847aa7d318b431b8d60a7cf0de40ad813ca7cb19c43378c089bcb49ec6f28484a7b3234434c4edf84ba098c76f53d38c822b0e31b8ac29b67123c6d98e748ec3038c3b04edf8d9a1aec76f5275908a123c93a4ad78c6e2b5a9dbc641276d4f4631f86371a994f1e25e93e6a78719c4337866d1b254ede31b8b189c570f043c88f6f1c554ed6338848f108a) (ReplayFast.packedGroup 6 0x1fc49978c631eb14cbe37692b58fea1fc43b14f6f82fa18840138f171eb1314662887a518b13c5e31081550a3e033c0be87f1177e0c5c376857318b2313c3a88c209cbf30c43108e5f023a381a72fcc310c42055413e8c5d1eb205f4a278f5d0fe2318e2c98c630f4a316a6fcc4710ca60ebc0f1816b023a0872391c0350e4531763fa87f125c930c613e8c310b1616346fc8c5c9c031bb40be8bbf1c1d37e6025817d0dda2efc0be812f1c1d31762c6858b02fa513c62e8df902fa513c0138f172a623d926fcce011c2a1fa47054c5d82fa513c310851f019e1fc436d83af0de63df42b78f8e986318840aa817d18b605f4310815513e2033c627851f0fea1fcc32d866104ba15bc37686cf0e2218643148c5c84fb18840aa817d1cae30c413e8c5b02fa1fc46318273265d30c60be858b0b1a397c0138df884fb18840aa8e5718621fcc3f887b30c42395c28f80cf02fa1fd43f984710fe211fc12e8e6507823e3c13e801100821b3c2b985b90e1e3982618c17d08e21fc423f86f30dee3dbc72f8e650b16316c63187ad1861188677f953b274654ec95a86210a3e033c0be83e729ca17cc9cf553ba56a188428f80cf02fa3cb477f8f6d0be6539662881230ae94ad631094e51e5a147c0918575019e1fc477f8f6d06161fac2f987dd1a0e3c4c7b883af25695396091851f0fe6196c33087e70fc23bfc6f58f93055e24ac77d53ef8246377a9edd51d1d694e7e0918deaa5ff1fcc38f94e4a56b3cb472d824d11c21e0c99192ff0df61c7c38b8ef11ed2019c9a285fd256a1f4a97fc7f30f9e1f442fe83f7268a3bc23dfc7bf0e554ad61e4877905253e3e62c8c510f5a30ba77fc6f70da931063ed8f2c95173bc43de847908fe3c4c20482ab07a6310247ac7f526911efe6f982af1e051b6e02593da8c434ad437684f502fa1fc47dd932d0e5e1aac37d87110c421b547c787390db61efc79d8f931dfe17cc4e282571b523e6447046db8dba1b6c79b47bf8e72196c28f86610e22186437d84f50c02143454588f50f7e23327c7cf7d0fba0322477c2ab27dd1886067817d1e663de47c7802f0dba143447792ad0c4220b47c4944f1cc14ad695a856d25fd4ad6376817d256a37ac39787110fba37ba95ac6ed0da9033e067853125fd1cc63878730909f05f433286531f7637542d9443d8fe220620aac17d0cca194c2d680270b55033ea9d843d02aa4e7a001cea10406072c0678003256a213aa9dc43d02aa14c4a198f839f06375c29b8dd2a5ff05f439a4b999e863cb42998f54887b055429886650ca61e54091811d0b620d4421e85470a6a3cfa21ecf270a763ca20aac5310cca194c0aa843d25fe54ec3ca8123023a16c41a88b98aa7739c47968351024602460be86650ca60244a8885b0887b156473881551e5a196c27e825d0ca61fd433284830df21e5c7b88dc51de205f4823843d0fba3db221ec38302fa513c1d88e5b1e260744155843c8fb71f8c3ed8f0704e63cda97fc15525fe374a0aac54d02a9461e3f48f0e82ab39c4298854f1bbe01bc8c3817d1ce2153c6ef853100de010427e825d1b8a09f477881552a6b151c7aa415584ae0e0c05481b709e612043328119023e38dc70580bb00be00948ad81271cb617d40aa4e7184ba1bb47385533aa3a3a82a75c7ed29af1f9c78e54d59e263c1c78e8e091ca150de2bc92d0a82b00bc2814dc58fea1fcc27e8dc482fb0b0c0be432387760c8a0bec2d302f9501627e87f50cca120c32d865304ba1f8477f87970dee1f9c77d4f258fe63c929f5c2731bd54f162a98ddaa7471f9c79b538d8dae1544a0252698fce3d32739c7f52a7509ce3f987f104e538ae41f9323278a4d1216ac7f30fe23d3c3ed8f4d04e70ec46d3417d85ae38ac139817d0fea1fcc12e8e7305aa13f436786f71eda49a430b87cea4d31f7c7b842d585ae38ac73995371de209cc16a82a31e8654ac9aa8f712a6a49a29aac7f30f9e1f442fe83c90f0d39ce7398e2b05ae3bc402c827305461bec35992690e3a1c5c7a18f6926aa1f4c1e48291112a4e4c9c68e0b00520b541518087273f14c4aa5538d9ed23d0c08985c11c6d4d562fe81db1efe17040148e370226382a934ce2b05ae09cc7b887f30fe24e8a78fc7c31f2d1e1e3c393449ce738ac16a82d71bbd39c63fa87f309fa49a2715c7ed04e538a63fa86650906196c3298f3b1e4e13f43cb48c38fe2224e1b2881a8fb316e47c446d58fe61fc43d94529809e53aa139c2d50546373c77082731e0e14a478595370e263c4c36a89332726156400081d71d291b56a9b87131e264bfc36a45298a520b5c789452984e63c1ca9b86fb05aa373c7708059054615142948f0f0daa24cc9c985bb1c52044ca218e008dab2d5c36a45298a8a1fd43f8852916ae1f6478b452980b224bc3c1828f064e1e0478d85c1023638a2139cee104e63c2c16b8f130dae0b546e785390e1a00bc02c82a3278109ce3fa87f304ba13f41398f130dda49a2139cee102fa0b546e782731e3e1c2c15185510a5250a236acfbb1e2d14a62a8802f00b250da139c7f30c2e1c743e7417d85aa0a8c16b85291b9e3b847898e7300b21c044498f1f118605f4783942912664e4c0e48e8282fb0b546e782d71e26230c380805905461fd433284830cb6194c12e84fb0df21e5c7858273125e24cc3c193232726)))) (q (q (ReplayFast.packedGroup 6 0x2efc81c42d59ce23c4c067817d04ba543c6e283470dee38dc7b6805506a9075604c81d505aa3c9c7438f3285ab075413e82d5013211bc31087ed1e1518863fa862088df1fd423786218c424d1c6f34621819e196c23c8563251204644238ea685ab075404c82d51e9600bc04c80cf0fea23d4774952f08de3c2c3f18f4f0e2e1df419381db124511be04c827324d10b560ea82d504e63a1c3f38f8887ef0abc02c846e85ab075474387ed1e35075613e82d503aa048c37e85f907ee1b5495687050bf21b4c04c80cf04ba1c8415b872b125e24cc3c193930c423cdc37b8dc51c5223bc77246218da6033c39180cf005e0adc0ed88df16623a0c02a86211c2a044c721462182fa097437b944f0c411c860be8f071e3a237ca278e508e0b09f42fc81d505aa048c1fb86d5255a1fa44e28f068dab1bf436980cf04ba24c43958b57056e3b846e286f729ad0fde6e787e91dfe37aa16ac1d5024617e436980cf02fa0b54498892f255a1e0c13983f70daa374c6f58723049a36d43828dbc8dab09cc95685f90da6033c0be86d504163b9477d8723049a37fc7268705862e548a36ac5f9255a1bf439c86d3019e1c1412b82af00b20a441e486d48e0b3b947128723022637fa36ad2ad0bf21b4c06787e104e63c9479d8f9309e654643d0892885ab09cc2fc80cf0fc21f9c6f58f9316ae4bfc77d41d5824617e43698099019e3c9c6eb81d50daa4ab44988b571dd24bfc16a46d5819e05f43918e05062e42943dd8f4d075e093472a41d58dfa1b4c0678f0b056e50a44988933255a4e4c3918e05022638c402a8e9b03aa3a0a1fbc17d0cb6198439088f100f650fc1fb94e68c43371472645f9813217e47dd8f468bf339c42fc8fbb1ec917e67dd87e71dfe3df21acc7db1c5109f604c8f3f1ce23d5413e80991e7e39c47aa84fd0fea1994241865b0ca6097437b879704e624f213ec7e71eb902660be862102aa0d6462e87850132381c023827b022638cc2e0928d1eb502663108155013209f41ac86d51eaa1c147ae8c5d0f0a3d6437f84f5019e05f42fc9055075e461a2fcc6d70e464b742c98f5d0fe2395c2fc8c9d14c6364c3a5879f11991e1617e827d0c420d6436a8f550dae033c7ac87851eb61ce418b87d88f0b0d643108785062e381a3c2c3590c423d6417e827d0daa3d5436b8099019e1fd401a85930e4623949a4884d1dda0abc6ed81170f0a38ca382c6d7019e05f43fa86f718ba2efc7ac8e070b261c8c47289370f820bf49e68f5b26923bb415782ad0e091f0637b817d04f627440208f0f056e376a382cddb05b23c3a36ac62102aa1bb495a86ed06b209f431080cf02fa1fd43f9825d1eb21b547ad87050e72308436787110e2a3d7c77687c11baa381a3e0c2570dba13d439188e12646209c3e0934498430d643108f590daa3d6c39c827d0dba1bb4067817d002245f417e8bbf0fb3381c2c987bf9c4e1c8a36ac7f526a10d663fa86d526a209f41ac858b0b1a18840aa8c5d1c1e044c2dd8e3a86b31b541ac93430b7638da1acc62102aa147c0678d770ae6045c310851f019e05546bb857300821b540be87f10f024a345df827b0b760d646fb881b0fea1b549a4827d0b762f0c956893104fa1b5c37f80cf1c8a045c3df478782aa317236ac5b90c4209f404c81550daa3da43768c5d1ef2162c36e80cf02fa2efc70980350e462394475884d10921e1c6f3805b010a16ec71f83d51dee0aac78d94551cc2072c753478782fa1bb45df8e130cca196c329866105ba0bf408b8e3d0f0b02b406646d584fa16e4310815518ba3de42c5851f019e1c946bb85bb0ae6045c71f427d8c4205543fa87f10f0a3cb437686d50c423ca413e87851e5a1bb43108f2902aa1fd43f9825d0e1e1b3c3c38e030b2229ca3c3c17d0f0a375479647858c423ca404c817d0b7216ec7998e2d04123b9415781171ba51aae3c28f32813302640be86ab1c06009c6188f308d5702640be86ab1ca6012c3108f2902aa04bc798859118c11b563b18f308d57188404c81550fea1fc435592e51e611aae31080991e520554067817d0fe21aac62c8c4f0ea2164461083171c051aae04c86ab1e5a1bfc06786210a3e15cc36a86b30dee1e1c79d87d926aa3b923eccf371e5a04fc87987e929a91e1e04c86ab18811b5635580991e5a1b543ed8f3a8dab02643108f290fea1fcc12e86d50d9e1c5c13e46d58c420264794815502fa27c42c88bbf1c051aae04c817d0fea1fcc12e86ed0d563cec38889f70d9d1aae0be80cf01321bb435587c50f861e1c772427d8b723cca04cc62102aa05f404c8c510fb21bb413e862102fa1b547ae85f918d11f6604c827d007218840aa80cf02fa1f6437b8c5b0dfe318c7048f5c98c7140c94e8c6298b73d547b6858b0bf2316a3ecc0990c4205540be87d91eaa31462c58c608fb3026413e80390c42033c0be8bbf0dba1bfc3958931255a140c3918e06813318840aa87f50fe202649728f58813309f431081551dfe314404c8c5d1c023d9204cc17d0b1a316c2fc8f7d0fb202647b64c518c42055477f827d02fa31442c68c5b0bf23eec7be4c5184fa3bfc37f80cf1c12314272fc11d1c15318e37f942898a305f47be80271c2930c608e8f1684fb05f413e944f0c42055428f80cf0fe230c47ae8e5f1ede381c631857318a1318e0be944f1eba) (ReplayFast.packedGroup 6 0x86a3f1c1230f7f13ec27e87e30f7e23be2a185590a9e479246fc5350a823fea3f1c6b90d8214c427e88df0a6a1f8a46fc6b90d8214c427d84fd1fee15043968ffa909f153480247e38a9a1cb480247db8f4a45123ecc4d324891f062dc914a8f7f14c436086b90e591e862a88ef88f3f4a2c4ac47978c82263a3c4c4bb09b90296052872e8f0f18b453e47858936219c4a58e810fa91d4e2e78a728e471e7409f810c8e43090411e8ab48e0b15b439a43ef9756301c11d8d5c87d30fbc1f447038d661af43b346f78e2a506a376c14b028e2d6236acc3316a2052456746d380da1852355c0550aae021a2fcc0570bf10b6e02d802d05b5188636c872a8bf300b40e382b10111157e34786a08a13010c92a44838476091455c446f8dba1c8a0bec17d019d10f6318863b18150fde3948bc885bb0b748648605225d0b76301860121990b5616a90ad0be642c216ac5f70bea44820bec17d0a76154c8708223212905f60be822321321504849417da1c6150486f40cf819e44cc2a09126819f154c29d91288133168c3778514812331bc3948d8680831a0ca8240038122000c020953702fa411c0678f0f07623d743f387dd0131033e3f287ed01333d7c3888f54800705f4020904700060ec416a8099087a1cd413e40998082000c0be90470762513ca9b80cf0ad2159c2ad80990082159c16a843d04e50b560be80cf0082411c001944f076217641a8855b0ace15a4a9b84710ca602643f287ed1ee2396c6ef821b1d42076c0f7871f2a223bc470582ab22ad02667288f131b9e3c2ca96871f1dc216d4157809884fb3c8c139c7ed1ee9000e0be8041208e268c17e82730df21b6ca9494330ad2159ca2485830b4a000c3f887e710323e52001c3831cb63db46ef8e0b0bee00ac0014273808250cc2b394eb1eda1fac789420b8936532a0eac55f254905563498818813320fca8a8e2a812301042e58091289101060ea85cb008201fc04c8e7102aa15e49d341558bf20264738804100fe0754067825d02aa3cb4778802f0dba162c12b8059264a23844758849010e0aac78982731eda0b547b4827d0e0e082a16ac4fd0fea1fcc38c928d0d9d09f671b85bd1ed1082e79686dd09e6172c03a820b1ed21ce441387891ee21c74a1b420b869e39ca0aac5f900820754067817d0fea1b4c13e8ee5055e2d5c1fb892f064e1e0c0aa85911c062efc08986b31c5a082c3554155813239c4020807f03aa172c0aa80cf02fa15e4627427d83aa17e404c8041019e5054956893116ae501204cc1d50b96055404c827d18ba3d1a13ec0991e4e09f47a186d703aa172c020807f0ae613cc0aa80cf02fa1fd43f8858b282a35e45268c4f11c20adc1578f0b1dd209cc9a48f4d1e961ce437e8f9884fb010404c8f27005e0754067817d0dda11bc7a386dd0b164c94472893704fa0bf49e6932d1e9509f604c8f2703aa11bc7a3858b008200bc06786dd264a23843c186ed09e605f43fa87f304ba435c8be80110d9e1c4438a86211e9e3ba47a688ef07623c2a020c041013239c46eb82dd05fa3c9c37681d50b960554067817d04ba31745df8f471c0a1b742c5872311ca24dc3fa87f3279a3d2c3878a730d9d01060ea85cb02aa026406780411e4e375c7a1846f1e8e04747028bc311ca213470280350b16196c23c8e9b120a045c7188847015a028c06582471659010602082d504f911be0ea85cb0f0d0b560ea85cb02aa3bfc3f38c5d1ef909f602081d50b96055462e8f64808313f40ea85cb02aa1fd43f9825d008209f416a8f2d1ed2162c38c86cf0dee3db42f985cb0cb6194c750869f0d2e363a1acc8471d410b5616a8f3304ba1fcc3fa84fd0e321b3c37b93a285ab075406782d5023a384c75380350d2e241216ac1d50b1609743f987f509fa1c6436786f705a909f602084fd0fea1fcc12e8ddf1bce1c6436786f70fce37aa020c1d502fa1ce40208ddf1ba61b4c37e858b04fa36d40de8bc311c2239449b87530b7a36e41ac8dcb068e543a1accdd309e6095c15688271b9e1e7c9f5427d83aa044c2de8db8808309f402086f72746010437b81d50b1609f416ac1d50b9605546c885f30bea39946fc94ea808309f4020817d04f60c5c04c825d06b201040be827b05fa196c27e825d0ca61fd433284830f2e1b4c0ea858b279a24e496e8bc30fc2386213ec04103aa1ce4067817d1e5a1b742c5827d04f62efc17e87bf1c1509f637b8f6d03aa3cb42c586dd09e61ce42e58155019e17cc2848a6311c209f441387070e061fac7788f7121e63c4a13ec5f30fe21e7c6c941d5813209f40ea82d527de39c40918dd685ab07542fc8099019e05f416a8f271e8613cc36e86ed08de51541398e551e9a0934470872f0c431bec38787110e2a3d2c7a78ee90e721e2412b882688df0264785846f0e221f947a7446f81323c2c37685f90fea1fcc12e86cf08de1bb404c8f2702fa213c5df89f10b263812237c17d04ba1fcc3fa86ed0d9e00448be8023003e096404c82ab1dd20d6c85c42d583aa39c479682d508de3c4c1558ef11ce205f4a8783471c6e015412e8dc50dee3db4789802f019e076ca00446f9ce207547ba81f18fe207c216ac1d51ce23cb42fc817d05aa09cc7b68f2d0be631a216ac02f0dba39c4067817d1e260b54778805916620d544208f6d255a1bdca278723105a)) (q (ReplayFast.packedGroup 6 0xb9613e8f7504e60a8c12c8f510a8614ec6f987051ec109ce13e8f7504b2060432d866104e63b4c2fc83f90c3509ce12c865b0cc218647cb86f70a5609f47ba82591ea206041398e8b1f2e11e423f85430e2e37cc781841105ca0f7461e42738a5609f47ba82591ea206042878f030f8a45c444892db0a8609cc6f946f784fa3dd42fe8f1f0bf31fcc38887ce8a57315c13e8f7505c20602202c65b0cc21012291d3450a463c0c032850f1d15101628792ff0c4509f612c8f5104fa3e442e08e450b72046c7b0427d84b23d443f9865b0cc209f4781892b0a5509f629580031dba0aa42a086f684b309f47cb865b08f211fc33082591e7a1014745861d0c0a14b4781841107ba34cc2a6854f1eea2aec6f9440584fa3e5c3f093f11ee9096613e82590e261012295c7e11f2d10162028f9684b309f47cb8259080b1f847ba42598fea1fcc375825925a109f632d847911c64f6c13e8f750e3a4f3c3fa87f300de09646f986eb0a9e3cf213ec71d04fa14ac6f9427d91c63a2c0c080031dba00b415a805703921564044883f0f064bfc7928f0307924aa20c0c1811e4609f47698f970fbe1ffc7ca427d9e461fc47ba87e92a823e047ca418184fa263c12f84051ea2371479180031dba06046f982b1005a1ba43758f951e7a4e6c44592dd13891016008898f04be1fd43f984051eea1c5436782cd13d1101679180031dba06046f982b1005a151436c84051d1617e442092db0f7e09ba202c98f080a55024c7c3c91e46000c76e81811be60ac423c847f1e06102420388e31ea245c44c7889493d33c8c0018edd030237cc158847108fe1ba437594211f2a55141c78c2e931f4e4c59547ff8fe61fc437487b28f7f000c76e87f107060e3c3b68f948e2f004412f87f50fe6150429a8f751e7a1c5437586ce84e7000c76e853b0a8214d47b08f751e7a504ca718e1b04da3e1a0c0c1231e46060413946f78e2e4d520c0c0110dee3c8c0018edd0fea1fcc23887f108fe0b8c0c08f03054a27bc3df8f970e221b3c37494211f1e3e523dfc47908fe1ef4204931e830304740c087be8def3d8437b85471e791bde7b086f705c61994329899b0a763d44057811d0b611bde2a98f748c2b0a8c0018edd0c2a3c8c76c82b1054a37cc7818181023a1bdc09187bf1e7a151c7b046158546000c76e86151be60ad439a8f748c2b1854037812300d23d447b085bb1c891efe7c38f6100063b74240866508e2194c2d88e1b064a16441818c9086170c2c6a88d0e826f04dc936846904351e4624d80c70ffd029605294f316ce08ec5ea4787802203548d347538022036c96446ed8dda2b442168ace8ddb10cc21c8c2c8dab1bb436a450195722b4411d8aa289fb16a4977880c86ff1e441bf40a5814a08f41218b5e814b2d0c1248bcc8023029454b80110f7e18dc52844e99e9248fc98440198886499a008c011003213a42eb8752803302945348a968023029454b80110a021e1c4c785cb0d322474920886d09fa029400c8a96931f1d4c274493da47a1ae409f8ad48f2f10b4702478990da51ea280c0a50a022a5a3c3c0a5152e1404008824313d11406274850100311dae08494b68d974c0c35c46c789121b1a305c60b1f2d1b1e21584dc8d831a443ec44fd89fa51e43de861f02e63b244f446b9891a1e22008c011149115be2dc913680230d8c00844ffa0d644d42e0912689cb132427244fba20a452c199907080230044274c0a50f2e2a5a272c43f277d0e06090929a804739fc15382b5236d007e5a890fa803318dc3c3401186ca00640118011003e0d7c85c84fb02461ae413d84e90d821cbc4fb80230d963c64103844708960e0427244fb931e13ec27f84fd0add13fe36086b91c4913a60528a9709fe194c3f886c70d721d94a6184e889ff046c3f880a510323c2427e8e451ea217047c844e98d8e1fc435c876b0ca613fc49e8f5889cb1394274835f1c2914f629e85571fed38c62e090709c5b03942d64e2ba50a4c1a714c4bb087253623ecc1090fb1389e9ca949e9c4b0d943974e1989723dda54fc413277d24f649e8a9e949b3e0ca95475389fa13ec2b886c10d7213f427d8a4d0add16aea699243102913fe27f84fb0b9616ac3a94e158d8e007c242836305f5383e339848d2a3d3826338848f2a3d381e2a28ff89c0b4c0c26e4e038b9e1a62700c43f09e1318e3b093f718c5140627e8691032e52fc2804dff88c230826fcc20d10ce23543c44de7896e13626f0c505215936de21687a7091e4a649fc895508c236da6edc2eb1bab03f46f04db98f7a4efa6bccf5312913276931881498c71d9ca46421f895e087a62ec82323bd316e344916a98a314e47e14c4f8f4a49c2620c7c3250624fa618c49d08960d94a52847306c63f32610c49528a12efe05181ee96af123c73d4b519f960a9c8834a7d9d9a542a539c91f12962fca531c86f10b1280e21b93aa814b280c36086b909fa13ec39685db014a15c2530d217241616ec8514a4d814e1cba501c4fd09f6263c2ed856e93e33d249428844931f1efc530493d94e61d44501493986d64d2a491c68d0c351f8e26694528f7f1f8c49e85310f7e24e4491493d8a8e153429a87bf0a6213f449c8123240124e636086b9274124a634786850d41248e27e84fb124647942a991e29247150429d91ee920b134ca5548f58c9a) (q (ReplayFast.packedGroup 6 0x11a4a5584df09722fc249dcd411492263a01ec03d17e227bc6988a491a8e29a41258b13022629246a394b112752a2e2698109045d29a65248d4713de34c40708c870916038c69d866f0b9e51d2529c751110900f65248d4713de34c41218a530d161a246a58d3b01c2321c3a8803c94a726d40718d3b13de34c46438a491a8e090c25c8a53124a20ec7bb4a539492351c33789ef1a62090c7014a518fe64caa526d243261129266a086850c5235149c485db0c7634da4fbc68f08fa041411849ef9a8227bc6a3868521164e243148d4493df18dc6a049e99af22fca4c7c6391a8d230e25086851fbe230c10d493b9a8224ae3128d4491d312ec12284392876138c35c48c3aa361cec4d24885891e518c26f403d8cd61a1434586891a8e352c69d85cf091e00f2441c48d1bf1211e09f88671e011ffe3bc907c8feb1de497e47f39ea6234a2d5c23f0b551efe2ed86a48f37152c01947998e221e64165473d813e025c012473b8162011400847338a9e505a38dd2450e2f11a410e45af93462b342d747098d061a3c257821b1fbe532492e823301620042382c07525a51bde39d871905951b3e02a93b08d2f123c78646658d0217643514645831e06643c346158e360d241f4829a8c1701242d4851d0bf31bd440640b58e7a02d42c04011802224ea2fac011287116b600893ec8a570044725452380223792286c0110f351206008915a88ff0044711419f8022067a23ec01111d1042e008810a85ef004417b41a58022069223cc0112981101e0088b0c81a7004406943db802251ca1acc0110c890c860088ec485cb00449ab42cb80221b3a012c011004909f62a58f3884e71c0402c82b1005a09cc148827d084e022213ec6d91b2a2102139c0590db20ac40168891112a4b6c9c9826f0866022211bc05906421012037c06f07b507c6025908483170b0c83140a98316061204cc02d00ae0222033c067015207c404c87f30cb61984495952c81334e9c033c0a90e4a07c4001848108e211fc139806705ce09f417282cb06b208dc2ac8dc71bd615346e986f528160264a0483bd1b7a378c6da8325071a0c0c60e43598ab2373a165c5591b9508de001847f08e21e741df872505ce09cc23c85591b8e0e3c2a082371bae238c2038dc107a230aa13ec0a90e4a07c4001806705ce315c139c00304fa09cc75e427d80060acc1568eb880d745bc30d4067815207c4033800308e21fc423f827d059601ac1de876c85971fb4165800308fe11c41de87f10ed90b2e32d847928163c1c2a6951d1d2901ae01f81dd00d509f60f894eb015109ce15982a91dc109666928c7d0ea2345211bcdef0006371c6e7847908fe372c20482a529b902a6054806711861cd20e1c1db252d06e620f8dc88153000c0f880a91bbe06e417381c3046e09645458f7084b31fcc23c847f11c61c7420387d0838707c478980a90372000c7678ddf05620b9c62b41b98cb611e40dc95331bbe06e411b8e7904be37147898e7d038e015c0018ecf005a0ac437a8f6d110a4e6a0dccf130372238c16541b980ee097c0018ecf1bbe00b478982b10fe23d0c02d8237037206dc044884125b64e6c7b681c31e5a1b9412c41c380061fcc23887f108fe502c37a83bd0f6906e678982371bbe070c0dc42379e86150c6ef41c3800611c423f82370386502c1df92ea8387000c7678f1308e211fc1de81c2846f000c7678f1308e239dc09981c395fe396a0dcc0111bbe3d0c02d80031d9e0ac432d84791e5a29340dc8e5b0266070c7058045004a3a8405888468387000c76782b1038600cc08d8f54806700cc99a94428387196c23c8358815307c4033865b08f211f40e180a9022e09f409193a7008609cc1ac40a980063b3c78987f11de20a94035800d007e010c72d8f2d028a220c3c1932301523a8c11b82cb8fca3dc211bc5fd11c63d0c29a934481533c4c0018ecf1de20a9423c847f079210248b888e31e8501ae03588930151070e23e80031d9e07c4789847108f211fc73e81c307060efc1de940b007e3cb413e86e50076101c77882a500c609bc4418783269e0af47b88f251e85070e73e847d00063b3c0f88f130cca196c23c865308fe070c1c7838d1eda396ca05803f1e5a09f42038ef107a2048c08b811d1eaa38dc11b8ea11c1616b4111858d17d109f616592d8838711f40f881c322f6048c9d3827c838739f4789847908fe101c77883d115f6070c750447d83e2048c7aa80031d9e3c4c238865b0ca611fc750847d03ba0ef472d821b0d3e0e3434b8b830406397a23ec4791d42196ca8e82331cfa07c40918f5500063b3c78984710ca611fca9a8f2d0d3e07a434b940b077e3db41c78be50446045c71b440580b253da172c559278909f67aa8f690b723d0a0f8c1f100cd09cea9f8b9884b311f413741818ef2339a033c0031dba09647a8827d1eea09cc30a8e6905ca3cf43728535105a238499181811e06019c9a293cb0bfa17e47cb4181830209647a8827d1eea09cc30a8e6900063b741728f3d0dca14d441688e1264614346f985f50a1e10148798e8b0c1635ea286c0031dba0a9c2868f0325fe3e5a172c01104b23d4413e8f7504e60a8c0c086eb0e663e5c38486151cd2000c76e87f50fe6196c33086190c020b942918a5311e61b3c9c587151e060a9c0338df30086460474583dd272d) (ReplayFast.packedGroup 6 0x7c246fc54311bd1e862a487a08277195c09d49ad800650323ccc0031541098e13187988e132bfc38446d3848a3c42167c2cf0da509c637282709333000c8bf459f807a2e4205ac59f0169264e2b192889323000c76a438989220e220dfc41b037d0a2612b8288930312f46df471f8e3e37724bec4b521e111ee8b3847a8beb129c2fa497980062aaa2d3c4c50b4d04ee331813a92eb000c5cf49698fe24bea4b2c7792299211e2dd912c8efb176c9ac4393952609244db417f8cfa53620bcc84709ce1b0c42386bb12ca0a8c397881702f2128c3f886c904be0984131825d15fe1214103835f09de045c3be817f1d3e3d9c71a8eef06660e4a423c17909461fc436486bb04c2098c3da8847090a195432e8eb325020d8c1b294a90ece26fc4cc866513e5211e1af86c90d861df42648a111466211c141896586ca27d2423c25f0ef247023dac6c90d76318a3d9c42127551d8e20a836b26411c8e24694748963123470e446387661152230c6bb0d9a52e43dc440d886e2502204c25f04c22ae2105c4df11a621b44ed417983f61fc46154167891a19f4106414b8d921aec9fb80eb0ec500862779106801f082c0bc814b0d76003c01086cd04ba05a4710414b881211840bc820b12ca135c35d800f00421b343da81670962118c4bc8acf0296398c732810d24f6134453a440988c2082c204896509ae10343918979159e052c08694bf14e91c8e0bc84a51dbd10362308179041610244b28463135a1c8c25984b5048a29d420681a712e9118e35d800f00421b343da8167159e2892230c20b132210e426b8a4b09761ecc4b2417988c6104c105840912ca260423089650812082c23189810826211c0bc899112d212e493a897c8f6725cc543417989762594204820b08c6260420988470f7a259424684dd11a649044b9820b0d76097c00780210d9a098c12e81690f6627541e2906708d23a340bc484792ca102410584631302104c42394bf097625cc3e28a289303091453a8847a97e264a231c413041610244b28463048a29d4a5f899112ea19fc25a8c4f12f9118e20989650976493435c4461945a052c54386791105082e204884712ca29e4230844308c6104c24686bb0d9a1ecc4c08a870cfe082c26e94d90e92235405e8867041a04fc50e89f90f3e26ec53249818d761b343d98409108e259453c84610886118c209868d091a19e426e88d510ce083409f8a1d138e51b44c049c792ca102453c884708c2104c221927508c712cca55846288c3104c567848d08c22a1c4e584b3097252ac4ea4461891a271c511916521a6219c2309446938f12344e592b9096612e4a5589c6908f211c53c8965097612344f58a23085a136446a886722ca2a1a4f5c4bb0cfe2b3c6d9484794f210244b2848d04be3b7c23494272956118c4238a3713d5211e12f84091dbe11a4a1394ab08c629e44b2825d0cfe123426f88471b6528de26f88d3146e3d8a53cc4090d1a135c36186cd14f2495c0cb87d116c129e64b2823b13c91c8e252872294eb091411d8968945b2b340a5810c944b052c85d4a1d84c609749dc4a0582461a92423c79d11aa211c1e149db9e9228424ddc5d917c91c8e131825d077e1c8c1de49ad8cfe098c12e84a5077e1e74938499d827e43fa4c0ca05128229d2206c245047625a43478232881325944ce84bb0d9a1b0c3e7825f04c62604209842d081a10240b9846909a23b7c4e38a1d047650ec91f9066930312ec4c08a8f11d250ec4c8896324ae20ec4f589a784761ae24c0c4bb133e260493a8a789303091411d898124ae276a4cfc48d275526764ce84211465267625d899d287648ac516499d89762594246892693271f144ba49659326259431e89a6932726ec6488993133e10844dd84b5189e269a4c9c9bb144a26b40ce8d0f132612e4699899d085a30bc64892709a67097c2218ef308d23b7a64ec6710486123c2168c9d2531343e51294bf1359324633b89a6944b18a44d34a1986d64afa50ac6711ce9272e7a084dc92e712349b98f1088c712e425a89ca82f3205446988d52482219c78881791451052e0a5897312f9052e0a584631431087e345821e92f325e450a8a25085625d2222c77901fa111251bc7c5146d29be53789fe93e708f44f94c3d8d861aec3974a6f95361d445374acf959e2b363d38acc985f1e9c4dd4c2b899a128c93d497392e6053c4b24c1d839a075c0ec8fa888c7051c4d3430992a22554452883b0612118c26d4a4b949609144dd4be9a2ee27925f2c68123452e66a908fb922020a9c87a4b8382e63b5a5a8d0fb22320e345a84b5f944230845414b51871e04320a5c149029626725a1c17320cd297642a9446942f124c1228a5c92f3285c20c841512f1285e4b9841f142d2cae2ea86a4961b4b0c1ab4aff83f21fc4257927a95ab17548bb4ad191aa0a2a567ca230f562a1a566c7a514312ae6267835695470dac9674a978e264ff2534c693289a2cb2524c8df1fed26c64d8822693ef004c00489f693df19dc463498fa22e1f84887493b8d1e1992495c4b724e500f601e893b1626355494d8cf91a9635045f9894910da24ac7a48cc8925727bc6988a491a8e263c1218bf11a821b04495498f807a24ec5898d5519f2350494d8d4b17e6255441d895311a229246a3867113de34c424486990c4a173c6a28d3b0ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c3c19171079e0f2c2f294490b06032c066849705d6119a044c08321f2026489f85c122961c3c16b80ae80eb013c04c913f010643e4a2a91171d5a05cc044912f123244140f882c700e601d2044c04f013244fc04190f928aa445c2ae940b0fd6453a041c099227e05a4897855d279244149f890cd0392020c4f992d48107013c04c913f02d244bc9e49105054e1574a05914f0e2600b40449137141a020c170838f222d02260278099227e05a489793c9220a0164153855d2816453c01685550112210496d941d27360b8488b4169813244fc0b482a3054e44141ea871520e202be50680ae82d3026489f8169220a0f5483885bb226e0b342c8418b87aa1aa20b4c04f013244fc2a1804d02d244dca0982252086032436f830305b505a604c913f0b7627e48384099809e0d3c1399105031644bc0b491370b7641c4039809882d31404298804f0b4a168c82180c902d243e415a8ab1036e07242ad90cc82d316842d285010a2209cc882807f009e013404c82c5002a01dc0f6892102d109ce28085b70a2209cc0278529071a43e2294c529272624cc15787010a0214c431045b7809e0d3e307834e8a5314042988529080a43e22adc133009a16942d08921261514a6139804f0df20e3616986da84e70abc2808531009e445c13990f90a520e348218317298a1ab2294c04f107e1e0c83c87e9219a453c099860f298a03ac294438d80b214c4a21418b80f6062a162c2c50db50266027804d1d5a026415b82b5222e25d487c4099831644bc04c914b128e0b0c4fd90f88133062c89786ff0a0214c4027804d1d5a1fb488b82c912ea43e41c690cd039216dc9988098871b097c027804d026627041fa8299021638c20c5c5010a623ab42ad9137071a452c37e818b21f20ad4016862112664e4c3559071068e543c1649417222d16d639d90428aaf0a8c4a3438d8fda0e3488b4501809e502c1a742df8dfe142489742058c2a1402034c0c92316454a032c1212085013e034913f05be445c0278069227e081489782df222e14240328fc9216600ac75586d9056a155c88280590b6a2314420883f02e64b6c3c181e704de0a441c183c908aa13bc8a9455780d244fc0328fc9056a1b64102912f05be445c28490b30ab200ac9c790cd00ae4f02284c7010dfa44148a5807b071b0b244a342df80d21fb489f420580d244fc4ea8069227e42cc0328fc905be013e87c804f040a0d3a16fc41300b61bfc28f81d10ab200ac75586d9056a0224420883f22a64b6c99184ef04de53b42db838305ba231488282c907ea114a032c069227e42cc1c690f90aae01bc89787ed222e454c16f871909de23cc47b938b112e142403290cd03c2507c22c910507920aa48b8406580ca180c9cb83c901461162284c069227e1f9c284914e8e3301a489f86ff008616dc86691810ad2045c89b86a98b7641c22c4d3a7220901be091913700de045c38c90710ad716f48a5455780d244fc2a983b7824644da1c6c069227e275416cc2d9069f1f9c8a740f1a74e44ba034c06920e21bac0788fc90b1215ac48a89ea84d741c42c4912f0dd615ac48a850081e301a483890b300fe015401581d101e20d3c15182e105ae0b3488b90f9071a020c89b8555010a16ec420912f25b6157413786df076e0492041d10520e20154a0990430106210441f92db0f0609ac137826d05fa1aa4064828f29de13ea1a7d0710dd60d3c2b38731283a27aa1a7d071226e16ec2ab40f1a16601a4838800901e2433403c912f069e02bc2c8c6eb0ace1cc4280c5c122950d3e2a1805505460b8416b940f0b76445c87c8841226e4b6ca0982251486410c18180c881e342cc0e8802b00d241c402a807f02e6079c1a782a305c20b3488b80f122090d3e03f807521f20d3c882807d054e1c4c2ae8ad3141a155489b434fa0e21c5403d8a0d225e02be2dd913680eb01fca89807500fa1c54506812480eb1574a194069a16602bc038806900ea01cc8668fc9225e44140dd802b1396150c2809331268908b616b8734815f3abc75680af21f24b8c89789ad220a013c85981171f9200ac0e8854305ae04bca89917d231e032482182fd062a0c342808841107e212c991934505ba274489b85b90b22452c066834f0156043c116852293a30b5c2b387348a03016404240af815e0f5488240af822e3f241538a23225e15744968391261e452c89b81132086140406480af05c2445c2aa89d0944727e450ec11b226d27e608b8fc9054e14fc08984050b72410c420914b25b60d3ca01826d019127ce08b8fc9054e00b40388075219a53f489749d1822e3f2401682a700b2076c044883f264617f49a28557a5c644ba11bc2370226410a11bc0ef1d56045c7e480590aae543411b46ad8fd2453a1dbc6ad01910e9e15189f30fce453c4e89147076e0e9c88b9049056e3f224f9d44f20aa453c1d787e9222d158e3f687e7222e453c16c90f9055244148bd914b022e41c44f985630b7a44da4f9c11720e245ec4f5d14b0b8244ba4eac7ed222d272e038807505b9271e33d857b0c95221e00492d28eab12bca344717846208bc326871684a700bc2a7825286ab153c1aa41b1801a00240d845018b221b7c13688870ea9120e28089c71682120c5e049c7847208fc5a949bf814607b24bec48912f9062e001818a8f2319f43c841f18006) (ReplayFast.packedGroup 6 0x448c01c8fc900ca441415783e680cb00cc89f8001224600e47e4802f00764ab4029858300de445c3f4914f22a6029c064941500ca44da053c801099501be037914b0ade01bc8a5811b1c6101be164803b255a0824037907080eb0ad401390f880df000489185bb0b0e022489b403b80723f24019913f1d5a3abc448803b05460adc15782b5222e441487c93a7225e01d48a5855700de004c004942d13561d0c1f440758b8216e450e907080df00cc89f832706921d64882403f80660b7c89f403b926221040009123006644fc36b872b0dfe1bf4897914b0002448c01c8fc9005e0e44a1e9070807300ec01c912e80771624019913f007643e401f82ad05b2445a01fc03b21f200fc3ca80c8807f00048918033227e1c0436b872b12624ab42378098807700cc89f87010002448c154803b126250a201dc039225e0004891803b006644fc15492ad25b6014c489858305fa00fc497878300de03243818075226e2f0c04cc11d208501d61408993078e41c402f807480df00cc89f8001224600ec9568503076d00fe019913f0e020004a149122807300fc1db403380663f2401c856d0aca44dc897803f8b76045c83840398e6a01bc019c0012246153c01f91170072441400091230066026485980a728b243e2053c0590dca0a9c0544099806600fc88b8039220a515487c809905c2210a04cc0012246453c4e2808391d621242024033807e445c01c910500b2000489180330192020c04c94550d761ba487c914f054e17cc4e2825313c623840e483030f064334821873b00e902668a5803301921ce400091230dba00e48828707007e445c02c802f04ae13cc755808328aa43e41538099229e17cc4e2825313c6238447581c90f06209c419828f05221e2c13783311cba22f45514099807e445c04182e10d7e5042041c001224600cc06486dd2166061447588490072441402c8001224600bc0e88084806700fc88b8039220a01640009123005e00cc15390f928aa549485983b103a2453c97b824c806700fc88b8039220a01640009123006643e4a2a90b301521b848a783b12a4900ce01c9105229600cc89b8121208629dc034c11b20e100ce01c910500b20004891802f00664b9c8218057822641c201fc039220a0004891802f007e015c44a9393166100fe01f90f90002448c2988539225e1c4c12a40578072441415580590002448c01793bd007e43e40009123005e015c8978069219a01e496b89c5226e453c04186dd019254941dd90b30a16544c2c69042810700048919325105a162c2c690b301920c8c8214069807e43e401c910505560164000912307a24aec1468707064e452ca0180c908de544c82140578072441415591710796242c19382bd007e43e402b80c928063b6a02bc0590002448c01782570dba5464992805710822cc202bd0cd04ba000489184f31d56141c41690b30106012c41480ab01ea0044838403f8072441415580590002448c0178eab0dca00fc02b8841107e4ab496d8783264627642c2832f04de4e6c33a82fd070a0e2c034913701324c3c897890b22e24d1417583cf0bc215ec9554099a29e1ba417e8001224627642c18783007201d404580898192019623780648107178c098885880eb44148a584fb272101a6000912313b2160c01c910500b200bc019827d208603249a6811322964b9c83840578072441402c8001224600fc155802f010d00fe000854f224500e6166806900ae3f240009123007e42cc01c871507aa41c402a808310824ab496d8075222e02249ef90f881130ac40a24083a70a0212034c0571f9200fc85981cf0376445c28790cc80af0f54838806d00ae2b6489740578b82013e8bd914a807f01a401f87150002448c02b8fc9009e158489782dd00b6143c71c911701120d54978914e809f015c7e48001224600fc2fe852d225e14e438a94ff0192097c75682dd0a1e01dc71c911703e2013c04481db21f241c455885b480af00fc2fe856d1576214c16e403f807e515487c806900ae3f242b682ce80af0004891803b0a1e433402b807511d621242a781c9010901d6000912327f627148a74069a26e01a4a78950f010501a603a9137069215aa01fc03f0e69013e02780f0807f00fc7e491171d5a14c404c912f0ac201eca8781f1011243e41ea8001224625148a78fc9226e41c402a87330d5e210417e92ad04fa01a204cc03f1f92445c38a851f013253c4a688e39053641c4866931d038e07b430f8af501fa2b1204cc3d5009e41c2044cead1d5e0ac487c804b22fa463c1a283a505e1013e2e08349229500fe12f806d007e53440278853026615b42b28025020644dc041c6a9225d013e03694d10e2a3a64933804f0ada159489b818b225d01d61ea9070809f01b4a688ead133243e4000912306b603c428f85350c3e314c684826719290006027913f00023f2408b826a80df0b8c7e4404f80de44bc0008fc90a0215a489b86a9009e43e4037912f00023f242808569226e08dc882917b0f81013e28080011f92013c3f3914f0c1e53141dd944f01d6029c0b5406f800201bc7e44001813244fc03a90cd000244bc03c92e28003013c04c913f010643e4a2a91171d5a013403a90cd0f324414155805904ae076c12e813f1d5613d42a1808920e21cec0089043015600a4000882b03863dfc420883f0bfe)) (q (ReplayFast.packedGroup 6 0x13dc33b88cb1ee50c8e34092c48643135c40d42f183ea13e427b88cb118e25244ad8e7505c71f7449f42df81c6299a16ec13f03dd0b6692c8226859f104c0f742cb891e39d43ef8814858f12749a042c589760bac2458a5c857b13dc27c88c685231084213841b15f90a362478dbb1ce90a2e341880c84fb081c88a80ba84f7056410342738b46459a135c4bb091e19c426e87e50fd64eb4a3c413783f204dc3344261823a097e17a80ba84bb12ac10e425588e649f2129c5952299093e9fb94b50e065232002c0050e75093600289f6846f001439e4225800a1912105c0050ded082600288c2840f00143a94205800a1e1a008c005002107c600285f4839f00142d641c7800a14320e1c005090106f6002847e833f00140cf41b9800a11f20d2c0050e3d042e002810a831700140d24185800a11e2069c00501a505e600283da82d300141ac414b800a0c820a2c0050595009600280248263018c9f1412f88022022065c6810d3e196407180c9a7ba26ea057c217043211a4326823281571de46ed4089898a493a034c6852711015e3e3800080473f5401191b3054e4042011c2b505523f9200bc0ef294d003e2538760800b003c1b289f5000a005c0578068802f00140078365004627d2002c00f06c61aec36480170eca27fc1af8a110d861dfc12e8123022e047402b80ab000a03242de922906064682002c11d0246003c1b186bb0d920d944fa80170eca13b427380690112199c00285b114dd03268538303210d01a6007836513ea0d7c50886c90d861dfc12f84ef09da139c93d877900d102ae08e8117001e02ac81a8df71bea13b4273927a81571b24361800f06be1dfc508836313fe1aec00b87650246045c08e805701fa16f44f290611c26384426684ed24f5015e12f825d011a015c181902b20a60ccc8254057a42e46c4199909a802f05e4007c6c90d861aec3668a45001e005c0558de901962df457f89ff0916015c06440cb802e291412f8261136e1234064835d13ea04bc02b8b0c8193005c5228a11096e082a055c6371505015e2678e6d1465005e0078a45002e2a4c1c9824315fe03244c489e4802f291400b89b7091a091411d898d13ca483492b84bb13b628cc4b1842111b9005e0078683148a1b2435d8b7d253612bca5a81210ece2034230898d047e2fa2007c01713ea29140078057072602aa02bc00f103e2a4c961801713ea2a6c522805706ce032c4f282431c1204bc8a685bd20e5003e52284bb2586005c4fa8a9b091e003c5be836701962794098898d047e06e40978409146504c6522800f002e27d454d94b9144210a45af40179536291436486c306c20d744ff877f14220bac25b8017026229bc4ed877912be258c455883b06760a2c0778145001e08d43b04145948a09741c9881f01c64684181906082630d7436486c30efe1aec1b0876514221de440d9228802f0d745088779002d007652692e8802f0d7450889e501fa005c00e810f06c227fc17586c90d861dfc35d8765148a09746ea90a3210208ec5378303136e038c818412f84be097408b8c3d173102ae36186bb0e5e208c05540578296015a078d1691fe20a9c8d540cb84be09840848bca819312bc3da405784c209740708056815f0a8c12f825d187a081a055c25f04ba02aa011c6c305461aec12e825f0e5e008a055d0fb01534504154910681331264983875125e9008e0118e7f22c20abc8cb40898ca6195493d407b8f8a000203ac437189d01ce4228789129101be9d6947080db253c4aa88b71076522a034c9911e360a9477b4065885a49c202bc4ab0649014e3388884808b122c2108a50807f23c4476403b8d0e203201cc3ff07f61212019c12900ba2092000c033227e000489180390aa23f242a483b6807300cc000803f007215e40009123007e3f24017803b008a44bc02d8087006644fc022912f0dfe0004891803b00a50116019913f008a14244ea404580d200cc89f803b0002448c3f3914f008a014e9c989332851011601f8fc9007600cc89f80012246015412790b328823a0c82181b703b60724022911710ba4332027c8f5046500fe01d8001224600cc89f8123226e00fc0de8098807f00cc89f87010dfa013c882403b807e032401d80571f9100ee0299105054600cc89f8ead1d5e0adc15a9117007643e202bc0390066158c89f4053806644fc15782a91f921e5487c403f807200cc89f803f220a0abc029403f807200cc89f803f21f20ad4029c5631f9100fe02982a30002448c019913f0dae3ab401f8947229625d4023904308de164c4728937279a0bf41d340538066275489f403f854600cc89f8ead1d5e004c004807300da01ec8388fc9225e0adc88b89ab007e0c34102403f935609dc13d839f0d661ad419f829b05f60fa201dc6f3063204bc13c800b00120eac1cf829f067e1af417d83e9053100e6037915300723f240009123006644fc017803b255a014c89b858d2086140c06480650dae00fc8a586fd0e5624cc9c986ab00ad0196019913f054601d201fc001224600e47e4802f00764ab4019913f226e140c0648065225e4e3436b8ead1d5e0e4448b9071229e01543f4824d0f4a1eac88b90b31b16343401f8803075e4f045548b9880df00e47e4803b006644fc0009123005e4ab4029858322a61f9c8a780a701110196019913f0002) (q (ReplayFast.packedGroup 6 0x104c09f8bbf071e07a2171c09508c219cc0f98249068a0d2417182f086930d142668345012a118433981f309f213dca6383d50692256ca55922b145e1dac1e8434987aa118427c84f7012a531c4ad922b068a091c4bb94bf13050d1604a8461047a279a178c35914110b8e27c84f708c20254a63890f048e09244bd8a8b0d821dac0b98a3f068a289a15ec09508c219cc0f984f909ee192a0c1c2450691042e246823b030626c2074c5e706f5036611d9308812f1f743fd4095812e0af404a89b301d22684a4686ef01b2278453f863d0c52261c544926f297e1ee49328793270d03a615e809501b2278454c8a7f0c7a1e943148677130e2a24a5582e3297e12cc5208a31084249c206cc095057a03a44c380d915320b8c52082f10cee29fa06cc2bd012a29fc04b89b313421e7494d945b01c604fc06c40e9812a0af42734097857a025408589e10a522a644d98a7f0c7a18a44c38a8928b649bc04b813f02b2287c07487ab01b310241e74097812a0af453f863b14b218a4544863d130e042c4f084c70a522a644d9929b28b649bc09f8159143e1eac1e7840901d6036404b89fd0a4a07b4248861f08261ef4408895b116a13cc1cc87cb06d628c2279c2bd012a29fc50f87ab0c7629644d984af0d1613cc27a84fd0aea47ac2ab87b8879f13cc27c83cf0da1042e04a82bd0a522a644d98a7f0c7a18a44c38a8928b6065c348815f02b2042a294c095057a1fdc40e82e3130e139e31e8a7e85c7025415e89b309f213dc53f8629151225bc4f081f505c627bc09f895b270248ac49f864f0c9a515c518410b84620af427a84f701de042c2734509a4d61d8a04ac0950c6e26a216cc4891fb9025616c8a9d0d16140428685090a524a849c086370c7e4a8c13d8a4f0802023c0cd8525012a15d430f855d8e22155c39745098c6e143428084f309ea18fc527945b253652d4284827b0802149488d40e9833603a204bc09701d34a6c06cc0d901d200922adc2072535155e37486e70ea9152631b89d68a5318dc51e42d985b21436316850c845f316c071868926220564117450f8fba2042286c63714f50b6631b82d88a1705848c28d55040e066c04781e685b3140433884f909ee18fc52782d90a1228f44b789d703ea232c4a480a32532286c225947e8a13090c05789d685b319c43fb82bd09f213dc16c8a3d103a09ac7588b9285b313e427b896f13ae07d426382d91196231c0b9894912b64a64408922b14361ef42728a2a8a031904280450781de140e17580888a0318dc4bf44fb8d2211f411884fb0e3502be0cb94ab296211cc2348501015e086c06d864f027a11f2280c15f02b211f2273c4e7141d001634887e3099a4a6ca2d8005046513ee068818a89db492c98341a18bd206840ae8d7289cf1de47a489010b91132e0c78199040d102615e840914fe19d4536448188fa1c5a204c66d0cde299a1e7c1f5079d08be10e846908fa08bc38d8193081206e223ec10508f911fea5b847908fb04040124479820a4c72233c4131b71118615e8a948813196413e4401895e1a2c305821f009a183c28e86f10ea90f9614183e487cf0bac2e343db81c643021eac62915090f461ac8a0a879f13e427b88ca878f527c2de905c876f1a14346908b0d3d0eae34188170d410e9e347946c81974c44065439f9c82256a1c9c61b0e3a0f1a1acc4f909ee0d6215eca85057a18ec52f40578792015a1c8c4f909ee4be44ef438f832e29521c6c8870a2d0d569c4834fa6e21a92197c24512e50af61c682bd0d1e1f6419784f509ee12ec1a78a131e921de44ae895f12c622fc41b883b0b9203bc92e939d09a205cc51c87c50842117a1a7c5db0d1e1f641978355297e45dc1a7838f12b63d249158a06871f13e427b894b118e21140f989a886ab0cbc25d85db09f213dc1c7943b12b60d3c1aa81f3118d0e3e50589f114f50af61c682bd13da176c15e838f132a1a149c48354871f0cbc15e84f909ee07cc33f88c912a621144eb438d857a279c341877c80af1f4c02b438b88424caa1aac2bd06aa45dc4ee862913ad0d564d7862913510cee463833a869f0af433f867b0cee299c4d48ad513ad0cbe1aa8a4705be2a741a7849b03e60cba1acd2f91e910d561a782bd06aa27b433f8a4709e613e44eb87a51f46253c31e890d12d617ec051813f029e07bc22589c886ab0d64523434f948e0af41a7835513da0d6640b87be86ab082416f89bc869f0af452384f309ee0d3c4ca868516fa4a8495189c3017a274c33d93070ea2254447e859a869f291c104834f041226a21a7c6290c7a26bc4b7896685bf205c341855e857b0b7c1a78a710bb61a0c0fa9389296a2a344dc947112b60af433c8a84869f0b7c34181f50bb64e24546947112b60af433a8a84869310e435c434589f213d43e4860c85b307d427c84f705b10cee4ad943a86631a1434f4321a48221e44698961102a1f94a3c42e389e613e427b86770f4a21fa16fca9d06420b7c2ea82e30d024e240fa84f909ee4a8c19888c712b651c454643318cfe19dc4d442e3953a0c8416f85d526f50b7e198864d0d1a291c0fa84f909ee0b7c4dc867f1196231c4a4895b05c63b1a16fd2a116fa0cec535862905bd0cee27c84f70cf6232c4a4930714010cc62ed81f50d3e1a14197849b13710cbe1978a8486430c843df432f89f2) (ReplayFast.packedGroup 6 0x35a1e7c4c5079d13ae26084ea8b1309142c440d984760362085c4bf021517fe3378e02836730740d943b5876a17fa163c4c9058d015e2fe80568277198409d46c7897a2e22184c48b061117ce25c89b081ff090ca8f4037806e03fa289c1b70da913ee1228e2889db08f4707446781de022222fc4b709722f721bac4b709722f821acc64114d104b609686410c6e2ca2146c78512b506162548185101104b62e7812c834f19bc3368d90825b190409681658c6e2bca096c64109da04b40b284e906f62b020d0cb171642144c570412d8342059409681a70c822bc20d3d3c308bd04b60b284fb034204b43378137297e12ec1bd81a7051a4f6446d428d8d8e32d45ab8cbc834f2be45798ae9051a2baa096c5fd06f604b43378e03124a20ec1ba8b7b06b2123c25d94830d8e137426881a70f7a2a7c5b643758cde17cc701412d8cde2a944b88af903e615eca2294831c061dc43ba891d123e232c433894b0f1a48f49808e75025a1d342f8837486b32dec5ab8b6e8343068427d81650d960d645788b710ce612ec34c8a17123a249465b886d1076119a1acc641155a19cc1ac46cb89f605943378e0306f62bdc5bc85f388721b2a1bdc66f06f50dd61ba84f889f71904276caed162e0594337845f898a1fd2148c48b265505969db824304962b0c9db824b02ca1a4ca5f81a1026e0a4422a881d08be1db48ef87a70f4a2c0222fc76d0d262c2459a87ab18b906863498719016905969db824b04921a4c0c38aad154a1a44a5f8165154d062e24784ec82cb108425b87c5079e3d24077895d12c608c445f883b02e6117a09bc691034204dc06d80d108fa062c11841378d22068409b8481031611f42f94137894e059410b40b58d221fc4a46868b2536532405a813709f51c6634881f9103a4d94345929b28b6532427d815d026e1794322c0b50c891c5e3e28b0a8e1f48ac56f45f3a48a11d42f9871a843f15fca4d404784fe012c023821e8daf2dac36b8c768dff07845cc46f98992380230fc0430a39165e2cb90da8bcf179c30f405183c2077c02880e68def190456b46e98d6e4a4a2f3c5e70fa118e617980ba80fb149403e42b1956a18e45d8408d811a0ac47f582a723490ac61588fe0854b2ecc15282ad1d6d0a9687a82a522011b86021935c8dbb12545c241b383663e9c0e98fbc8db707f444646d98ce219bc59740d7804a035c05d46d7892a124c5ce46d38ab215347fc46d18c6e3592366cd2b1a52141469346c98e3a1c442bb447b8a2a1bd423d46c38e8e073a233c48d0d861ae4a3c84d1034e119a361cfdd19811afe34381ce8d7718fc31b8ba08d63490c98646ad8ce619b45ca46ab8c3a18640cd918c8727065c3488393270d1aa635486ab0a6e3142355d1290aa23f02354d11b223a15147df469783fa3dea344c043009a079a333c04d02dd192e375851c8c9312e4986464596aa1d52148c64905221912324c291087210b457d4645961610cc6774621a6fa34143d28cfc8c2b193c92f460d8c6e338a2ffc0031d7517ee4c287a11c0e478a2fac4bb098a32fa2f9c6510175179600d85e921d100660ce80188b5b2fcc4aa883b0d2d039e0cd85ac81af035c07345e389121e5c34c45d588ea3bac17245c78f5a300a146c4150f5a0a322dbc7c5130116d621293c68b63067427245ad832200922d2c4c301fa0f3a11bc025046e41d220cc4191431168631b8d6686731de419c8f488b1f0ea42c787550b371adca424597837642f22c8c40f1b3e2cda2c4c4391ba21b4a2c3c297158d161626987088adf0c7c822456d827e1d8a2b5c63719490e1e4508489096e0bac1c38e5c81cf039c012418983124e2c00345698f8a34b22b2c7c51a89013e0c68159009d158e2108e848ac335e47d1455f8a0a165a2abc7a70f4a345a2a4c4ab26c514a627a84f88a2719c434c92a7260d0c564389308861b0c3418a84848a1b1f14aa34095827a0092019c0950065140604a87a289fb02544184289812a0a22003c095000d13e604a88cc89ef025435844f5812a20ba279c0951051139ea2590d516050e264a59301264e19241c442e3887e0b8a270c7c517d911863e28421258d01963d3806488830ddc4284409a9460a6403b935a816702cc24243d981fa0f563bc850287a3005ca5b43cf8ef2173c83e43998b9e15ec98480fd0ef221da1c8c439065d0e3e25d848b1d110d16338834486f7173c1acc77928890d26469894909ba1fac50a4345a60e4a9c70140d98972501c06c42f1898e07d4920886d07b2218a171c49d06ee24d415e429586ee110414a4157891e055a086d06720ba02543d3805d216e49dc08689530252053427081890faa4e6443042bd90e6256c49f90670f7a05cc27241458a2652ea074c0e90289025617882bd08c2025433982e309f213dca63891f0d3221cc4ad850d12de0f1c2a442f18a02118215ec461057a0d24320897a857b0af41a48461012a19cc17184f909ee531c48f869910e6256c1e389ce857b025423084f909ee0b8c15e886f298e23541a28195151624f404a84610ce607cc178434988c2025417184f909ee531c46a895b091a12eca3c87e509b90d1651a8461012a19cc17184f909ee531c48f86990ba207cc1ac8391068a28243608a3e868b0254230867303e60e4426084f909ee0b8c15e886f298e235424684dd247a)))) (q (q (ReplayFast.packedGroup 6 0x2ee22f8c4291841173611d8c168ac312e46d8867b09164c044aa883b070e0d74637438583ea0bac25b867b0916062c4429301013208ec4a489511772218c452838522ba158469045c9811e00922b0c0bd1aa9157e0a7855e82b7056c0b180248abf1eac3b144dd8d164984189d48d169e2682085c42102150a6e40a84dd096e2f7a127c437186904d6674892b1ad902c630385c8808304d459e80410d1a422c59980b1167e093c104920d156a158457b424fa1161a340588b2d16662b241b18b3f0cea2b9424c87511c4e1de41af8af681631a0c40b86a2808304d41b18135167a010490682df165a2ce45728b3f15ee13141f34041826a2cf4596824f05360d7c45c80410e061bbc3b386c50f9e1e0459c8ac92a0e2bdc3e1877901fa417c85494db0162043a127c24f05370a6c59c855f15910a6e59d8acb166a15ec0fa84c70e39093e47c8041298a0d7c86088b906261bbc40b824f253e1ce478a836505361cbc08e8f1915b9157e26383e70c522b8a232c5f104210f9e715943a87171de407e83e6870f10dc26d433b9dc64c1a0f8d49d129104d65968b1f167a07c409a8387241a2df455a8af703e619f424684bb1e92258c41d833b167252fc1c58b12867715ec19d8b32870f2df42328ac8826b2cf409a8387163e483457b8b2d0fee1c7c25b8b2d15ca1d4433d8951114a45742af9506870f2cfc9068ae515ee0bac58f84b709162cb42e68ab52a0e07cc33e8f490ef2256c4b1808910ce228442a883b01de08441828369052208d409f838704ca104c1de8b068b9b48345728af7163e080438484d1008a167a0d4c0ed024904d65968135167a07c42e68ae515922bdc58f848f09724c1c0d489548b9b0c9c33d8b1f15ca2b2423283750ea2157e0329301160e254425388a51bf63f7a09acb3f03e22cf435c8af7159211945728b1f091612ec09a8963035320ec0d484da852f19d42bd85cd0abd06a621b835d15b904d658f84bb0d0650ec49f8b390f7a1f1458984cf026a1b541bb82970352104238ec67506751ae656483d915c916de3bc873a88cb2c7c11d8ab487cb109414183e50b6a088c232416d83e648642f08a62826b516ca6484cf11ce4d9c0b68135291e10420d0c95f1156257445f85b682ff07d40d0896c81ef19f425d817f018a030435c888311a649044368ec301ed1b562538ba902ba081c10e433b8bc20cea2c2d16508524dca162c41506d60b121e2c67b14a507c60f88b3c851b0ddc1e241f1851a07c41b188b90e922cb4572835f15ee0bac2c28ab5092e1b522c2caf715ca08240558ac883e30a3438e8b1f09762b9459681f124e62ad20f8cae503e22bdc1c78b1e83e32c7c2c28ac90e9a4904436906720ba527c49f817301de1dbc3de87c51626133c91d8ac7052e1a0ca2d929b299203440f8845b02d91d3625d931515c91d1e583829515b91d1633e94348e3b0d6c1b08af7163e2b743f98e4e81ef419c82e893f025203dc3e281888e2f176c1aa471380021f743f0913c8e1f512419245dfa3de153c80644e58ebe0a2a22bc8ef1491102e2bc87130ae10a3659e8b2d051a0d8c3b48b3f15ca1c7c3a8879f12922ad4920886d04122b24833922b127e05cc58987bd09ca2ccc3b687da851b0a345968b1f167a2cfc25d867b16fa294c572428d88162cb459e8b1f09762ad459f845715921344906925d15ee03bc2bd8f490ef20a3447d440b965a102c59e8b3f156a483457b8b1f03e619ec2bd8f4912b6219c4a588c702ce39d42f88b328817102c5648457967e2ad43cf84e915ca0d6c57b440b965e2c5c0ab8b0e8693490c2458de685cb044c94d42cb85ea1cf212ec0e109563b9c12e821708f2194c0ae82e5180905b69b3840b02d90a7e2e783630e3909ae32080051659025e24784bb04d60d2446a886d1296025ca3c41a78916399a086d2771292490408641a18bbe232a002c1a10d221f6400241a18c822b240d082430c82069c58f41a18c8229a422b86410e8a2474436893f124a20ec48f8867034e001434981a105960a7c38b870e85972b944ac8ab483431d14492883b0cde068470c82ca8d2f1a5c47347458cde29a434c47179c321c5a165c4c7000a1a6442d891f124a252c41d835b03420b2c573474397ae1d4460d473d899e4d02395c103020e00920c2c68b291a1c0c0c2429f90da490425787f103f20d6c833905d293e24fc410817301de1dbc3de948d13422b1c3818297053e499c5a7441986ba106222bc35b0009106622d9119048f1bb421787b6834f0d7c002412d897a5282002c419165a069c123812d0e56106422b80051755115e0d382470e5604b4a5f84190d262eac09b881908ae3c1239dc0fd01111cae395841916591cae20c81a70482301a20cc72b034e04b457b824704822de45f08005297e04dc6768cc919c6106465d472b825a1cac39d85a515911cee096872b034e09049e94739a8b61fc425081f909920b1c36d88e68e6735e4983445786ca115a36ac959018e21aa211c42307c90d66262937e834f1b5466e81a7098a1de41ac92fc8e63190431b8ae28e571f8c38cc0ef079d059632081648dbb126c36e45818e32160238fcae5260e2cfa38ec66f0d32247c4338bd712b22d3238cc74509091b5632086d5123a17fa36ac86d1e922bda365c6410c7e18dc59146618916123c65140d785ca) (ReplayFast.packedGroup 6 0x12b4054880707660ec485a8325037604747e540a9a20e095c17e83190ade43ec06280c109e613d4448888b026209c4054801f13364492219cbf71696303425d832e87c3356c22f83e0853706dc14d43e387c60d8c01443e5a2ce1c3a1f1cd6d060a12ec1778d991a42119c5dc43e1865e363a1efc1ed0766079a069c19901a50e7e0c784fc81a7063c069430580520d8c182439d8002481c8fc92130a660bfa1cac07703d90c1601494f501ed08c6a58918508f9071e0dc864f0c9a08cc1188473020a11f40e3813c85df4fdc01442ed92be22ac4ae88bf097e0f92150c1e5014241220a3c421028d0a1e21c894083ef08fc055415189220bac1cf4033847600ca0a3c7c5016904a63e284c106b2256c8fe40b5a0fe269a031c0ef07a9011e2158c34805300a46a380b51ada158c3e2835f19d213148fe8d4718de33a43bc81a0805332c401484f7016a35b41af8ce9098a0bac22584c906ca110460b804712be22ac2629360808f24fca1d87bd0b6236aa014cd21196202d46b68147036e158c637933b0862011c1508d4706d600a46748063182e25bc5458b831b55018e1b584c10f8a10c42488a9103ea24fc80e895b12ba0bbc17688b5117e0e5c1ca83e307c21ea409f8063050e04a4a2d8bb880530dac3e2843109220bac14185b507be22f44608251114222d41ac889d10fa0c141cb839503e607dc15c92e100521eac0a842a1808e34842b18c6f08624cec05a8d6d028e32c4223835f19d20bac1e88c1705420b9682a906503dd0a8667494a719d2088c868819d1b561f0c8b6891b054245a41999154808f34842b18c6f08624cec05a8d6d028e011c87784471a8e4cfc1af8ce8828f348405a8d6d167a10cc2b18c6f028e351c3e284c106d60d7c9d28ce8828f02d46b6835f028d011e6378d211962011c5dc839d1b49051e05a8d6d167a34842198563028e32c467482eb09924cec251859109e24ccc3c0877905ca305ca5f8dab0f86169c8cf80ef07f24d6a172c23901fa2ee417290808b2302d46b68cb119d20bac264933b094613bc3c08779011245a407780fd2926202c60b414799d24cec251814726661e043bc90f6828f4cec6378d21196213bc0a390ef008e2ee22c2c7cd0821158e05a83651ad90b7616e82108ac304842b845018b361f420dfc1bf102113f6050925a89f752ec03c857089f31f4c77e8000873b1eac0a7916510d20e720a3c4ef028d0a6e3198590816b32c4245829b09f2351c05a8c170d8236ac1ae8c6f034f10742e640b589f2351c21080b51b3232c427c8d47296a2ee411d81a689f30a6c05a8d9909f21dac08494b5167a3cac5dc88e91b5513e614d84cf097632c424580b51b32305c27b94b5177208ec27c83770886396414a88d3070e31ba27ccc17016a366469094b5177208ec95e88d510ce45946d244f7967a18f46d243d78ef221b445383d710c50a6e6588ce905d6122c05a8d990536305c2b18b3d296a2ee4122838e853732c467484b7016a3664a5a8bb904764c5405a8d99296a2ee411d8df119d1051e0a38267053642aa231c4a9162110664cb88570b65093e05185d70249062608494b7049d00663de80188287050c0c44313915a4de214dd05521dd093e2168b04834710b412741858eba1afa05ac4d70b0603dc0db81850346387c6588d47182e20843e28313134202d4a2d87d308c647820d1c18509ae160c07b88210536305c0d18313977219f406384fa8537135c41081850b0603dc5ea84390976068c5b3832f194d068e34584790daa0c4a0c2c4d70b0603dc11f81852a06351a0c2c29b0972135c2c180f7047e20846588d2108720e3c2548377128233a45dc84cf03f2068c0c2429b8536135c2c180f70706208411f81b709ae1062023c4af0d16524402344678cfa285a14dc48909ae160c07b842b047e33a4110829a87270e4ca58429b949a0a6a206c8b30abd0f3614e8410873f1de44074385820202841a4c15b03c909a61a4930881ef03dc6cc418b88ce52da094c4fd09ee14041b7839681ef35b407b80410252062c6d88c170cf624143b5835b1b56351c7f4839f13bd062e09480f7103e01046d88c1719d2123c0c5836118de1614528418b9b6219ec24784bb0ed23fa46588f852602062c175894907a2218c4368d47079a277c87581971b55035e070847d0902064c06b412981ee04a41ad8fe90ac232c212dc15f043104a607b881f008236c4674812904d22ee411d825a84d3227c6d289e91a4104a66d88fe9070a32c207bcd6d008209a40948c6f081a10dc07b440d86b604a207bd3f7177212346378ce901ee305c9958a0311a636ac36394bf1a8d03de548823b01ed04a66378cb1025213e42068bb88b9b12ec9af440d891612ec2068437275608ec6d58905182d04a627c812917711616209841d0852351c69084d1088104a66588ce905d6122c09485630b9909a6020826906ba0d842c284f91cde305c6748cb105d6158e25d83d10ac6351a2c2c23b177213e693782f190420c4a134c35d00820d84094425b99d204d63c089648253208426e8134806712342c24007891a12ec26f8f5711a6235446c874502ce4904436889d018203148338229293e24fc094805d00661ddc3b9832d066613d4003883f10aa0bc43c784f904b609a421482bb05721c9c0424607882a250209accb1026a)) (q (ReplayFast.packedGroup 6 0x253411e83d906c62da220cc6370c7e35fa204c63f192507968c281611aaa034406d820701ce023c0f243e3870a062c150826b25461c82150c2a1070b062c306804507c60e1460383630ef2102431f82fe8813112c8c28bbf02c608dc06a824f01de140c1c443ed813617221c2c385180d0fa67548f48870b25341c2878108960d941f48735098a1de489d92fd0aa62ffa1f4c365014607b40ce88b117e23a5c5e443e3808a4f4a1f0c2eb292d0f4631b8caa871318dc5e843858ce619b45a4436f8b9e2eaa1b6c5a517550d26338866d1b510c1e338866d1821062e022818b0692090c60a83490492090c1838b4c86932fe46b5823d17360c1e25387610a1609aa182c6411635062e0c582a189d21832107c6730cda2ec20c5c04502cb18dc607415586ee129c0b08d550287132c150413582c2549c06d8155186100c624b820f017e08340188142825b003c0c34045825a011409a8cbb056e333c4b7844b06ca18b43c087d3184e0604662850d084a476209ac165025b0c1c1b18305060e04d47a4895f11561de463e82eb06ca062c61b812d19f10c1e18280451a050c160228135060a1e0415b8365081225bc3e983070f8618946a08779237e0a0c63443078fa61e040c08565237e35141418c6c820b112c9ad8101020a045c1a443058d26208415b878103461f4c18282bb8f8615a20c4c95b129640b45ca4135808a190458f877906c6103c39885070fc5011602281890c6e32e2022c18909ae1a4c4108307026a0aec0228b8501ae137215dc135060e06241178b84826b135c3498821049204d2022c2bb0ef201141b680d70c5a2e021b6c62d18f5011625b82eb008a062c67d8cf107ce33d2183c1890c8218dc58042bb815e52c438c8b7e81af4f844da854902b2194406b418983120aec0b281c7034618b45ba42bb8492059415b81a30fa6143400041898576135c349882103120adc0e381a30fa61e0418387810fa62e340c09234860f1f0c182c77924690aee1248189056e068c3e982af00010ade2688377296e110c0ca885108f20e120c4c18903a50abe3e185648313062426b8693104205c4a5a82b104921904142c38f15c906260c481d384d6103a0c4c1d301d6062415841d3850a19040e94285801e062455a8b6b04963a3a0c4c2490ce6025c0c441d3850a074c7a4895b12964ed2142c6d90492025c14242a98c822cfa142cb2f12562b9a13ccbb70c4a2ec20c4c48d096e2cfc3bc818883e3207c09a41d3956e04dc31741c7a4c2355406d80d1038d068e11881630462065c04d81e6831349e440981d31e4105d60c9935a81f7130c9ff40f78922525407b40f589424dd2019c4b90065025604d81e30129011e0238d2081131eec20c404783120d7c0f892b706ca011c951836300522a446588db1267633a46378bb909220bac0f984c51e924a1c044895b12ba257c15780f501f622840d18e5d113622ac2178f450e961d3c1b7836d02ea030c29441f183120d7c1b18cb119d20f6460b4189831235b20d1c4950ff1062669080291b6206241b081a303120d6c154418983e20a141ae82790856062461f4279897609e2142c1f1050a105421582af996233a459e8d47055b0bac1e842a989122944674428599d212dc13c41f183e20d742168dfd04f330846d241f1897631bc2f88da48377256c7a44175850a0cdc37e82ba81ef3f6c183409985523f648c982af22bd011e0dd804706ca31ba023cd21005203dc0dd809906b60d747f48c2318e2312c62f804709220ada04cc029103e03dc0dd8c6f06c205d47f48f8504f210ac6468d5b199a35bc04c8491260e0bac26281f084f300a47f48279193e366c6ad866119b612eca3e82eb0712235213cc02904f235bc6758c7f14a109e60148fe9055906ee0dd827906c632c213cc2791a410ab624a867b0ffa255441d947d1ad909e615180f7008e35b4244947d11aa252c13c80291b6109e65f98da4837700a417e87691fd206ec1af82791a4200a417e8fe90ed2099c40c919c84f30a8c13c936b256e0ab20ddc02905fa3fa43b482a301ee207c0db804723ae11440dd919d04ce348c6898d0118ee0ade33d946683770a8c82a90d720ca430c90f901f03760abc87583f523790ab615190d720ca41dc90d901b055e46e204ccc8d0132356a006c00d001206d2154c2ad05520ad47f342ada36a0a9c80a429985320c1415682b71fc90c168d982ab20210bbe17786d30bbd0bbe2a385530aaa3fea14cd1cd1fde0abc8d44271a01a150480140c5809a1462023c0c5008e312a04ccccd1ade0bac04c42578016545a0bbc09d012600920bac3610ed1031621784351a0102a668c91de805300a41b180a8818304cc99e40a9805253d4014835b00520d8c41080c1060a06dc58e802901524fdc0ba8459018a0a6c8d6869106a652bc14c8dc300ee188c0048ff528d6165a0bac0a9060a04c6a5f829a818b06dc58e8131018a0a0c5ad8c4b0b12319a098cccd16ee33846e6832e818b34bc6e680c4815300a41b18305036e02a40608adb08b220841778187223103165c7832f1a7d03061b08028815300a41ad8363060a06dc41082ef030e0f8c0148361163a44642198bb907c202a41828029095a0c4440383b3216a05246d240a9a2323acc1f1802906ee0c1425687f112d20fb41f483f10002433c0bb81750706) (q (ReplayFast.packedGroup 6 0x61409693c3096e53ec0328da2830b18b466f412d89ae00641178129800a1a4c178402b9b463d247158d8c803f1f6454581090c9a19640c9818d040e09f412d802480330064015801f088e13440e9401f805652fc00c8637003e04a46528cdf071e3582094c12919960ab46444129a05e0112015c02b03e600640228637003e04b44b7862d1a7a32940948cde825b07cc022812d032e06146654197808a054420a81ba82a352ac2398197296219cc441813f295a083c0f3412d808a07cc0a8812d199505460f981511a7a32941628cde82a305440ddcc81071e330a0a8c9df09c60b62015c63700322dcc5b1801f071e06ec5ca40198c6e007c269890500561f6454581090ed6196c0c9818d04960d7c3398005003209ac0a88d3d1b1a32946b084bb0c0d054633981fb04f205446ab42798ce6001425d82790d32172c09280bd080e0b3ca6c4279923a247c436886713be50d464080c71a7109ae6798d171a2213043e485cf10b500663398205024a172c34c891d10da1c8c00c8d2a84972e2c02b8bac841f026c23e401f803e18dc10782490c5a09044b78da08483355c6b094b1120a03bc1e78cca82a307cc0028cfd1912031c3158d4d0146090466583cf02a203bca5b8d2a8483124c545876b02e634ac1b589df1dae256c209886705b9083e31b801f174e083c3168bac841f52c448280ef079e2dca0e3c4150b99062643680de803f007c0c481c683a7065427e81ed10a2026c1be847e831325bc0e981f306be01140c4820f195235040a88da0841f07cc26286290302204c4ad8d4506b232b20e9c35f12de338c3128ce6838f007c0ddc96f04f10626a5b8447032a045c0f64185830a06ea096cc891ac20544695401f803e04b41248189297e4fa20c4c045199e07cc7a4895b191e0d64698418599120d64695412d803e04b20aacf49091612ec20a8926825b2e6c02284bb01be2afc4b140df9e922de200fc005120a2a2c084876b08a205cc0dc809d06ba1aec124801f19fa311c6b08d2b06d6105c76b401f8c6a533200cc9df1ad50016002866d0cde006400f86411651007e00c801f000a003c1c182a10cda19cc557824b06be1ab200cc0050cd649841074005800a00640e9409d81be175c04e8124800b0e0c00c82a1003e1a4c00283e30259006600f8383003201140e384d3295600140aa824904f105561c1804509a652ac9f440198032055428593f282ab007c0028019026b2d341248bf8814b0034a6d925301d9014e2458386800b0e0c0298019181e0e0c1af86250009014e1af80448033007c00c8135001e014c1218241014a2b845908b1904d6126418287a500dd029600c8135003e090c28593e8803304d400f8243047a1a4c11080a500a62e7424c838300320014154806e80331a4c110801f014a090c11e8053173a12640c38189245651c449f8b8700322e5a09ac05302aa04d495181d282ab0e0c215805307061a4c00f835f000a183424e88191f620d94312823d17160bb45ac405380a6007c121815524de4eda0aac01f048608f45cd80538c5a0e0c1af8004803f0e0c1c2801f00a60614158844302a90ac631687d30aca00020c2c0530a16007a04bc6710cda32aa00fc01f06422f5c19082f7012e027e316856a812f0c84165809709521fc4029918505620ddc2218e0d03fe06140ce809f00490ac619082b1028e0d0c190c01f02ca0cfc19084b900a618dc7bb88d310da51ec915893f175a00645c54321867e122c04b84a90fe2014c31b83210c7e051c7648d7f1a8205cc051844303fe07aa19fc637067d0d0e1af812e867f0d7c6b24097968a0cfc1af8637012e359219fc6371b510bde31b8b62859718dc20442b18c6e3202154c7a51729098631b8bc683ff0ddc706815b030b07fc165401f80a6007c015ca8b0fb21964084809b04c206e200fc0531516064c0c687d90cb6193426994ab02120d7c0fd8693030a113401584a91042118c40486ef0f5e0e8c1d882f7067e1c0c00f8205049e3192015c053151606140ef876b09a652ac3e980010fb2196c084835f03f60c9c0db8693103a3f2c83990b500aa00ac15483a307620eb419f9107003e1c2c447828e85531a4c40e87dd22a1061615484a900a62a2c0c987d90cb619341af84d303f61a4c0f7815b05ea06142f542a980a60d7c349881d22321dac26994ab0fa6082e3f28000830b0ee442f409f813e07aa097c6371911014e1c182a106b6074c365842f1d663ad41c182a1081e175c89c835f06ba0ac408e8117208a16bc83993d30e624edc87d84b90606452402985bd0b7645341549131069a0d0c2548687030a04bc10542b1885e0e0c150835d06be103c7e582b101de0d1c88393d3276e1bdc155833c856310bc1c182a106be175c007840f024a02f42eb91390d2a4f4c39893b70972122c26f88d529be0ac2228c2f5020615f406a80ba830b1acc35a81848883115c47788df109d10ce24b8673041910be3498821070610ae1af82a0884b179c30d440f87060a841f1c6c1081d0e16316800486db127437c42a1800a17f42074005800a0a7e31b8da0800b062c306804505420a7c0b2823d0b06001422581e506d90bb691587c505d90a7e306829f07320a8214fc18b0542011414f818b0542160c21580048543062c306838507c60a8411e8425175610ae22581e4884b) (ReplayFast.packedGroup 6 0x1f743ad87eb23a102a6002876d0151083e1078c6b0f4e30ca107c7a50f5630e20ffc68d204d07f6244820e83e318a468d4115822a4eaa0f5c4411e32310a0ddc0051df9065e1b5841b10e9064e3f88696800b19040028637166506363e18b8c83171eec82a8218831352d49fb84dc830f1d840c3418597ce376c63e4175a3760a5a0b8c00d0d110596a5a84dc82a3063c5a34135a96a2cfa027c4c5230501163bc8be0800b00141ad800506c6013c022860d047a13a2075c779199d011600280eb008a18b40c54045808a2f9a075c0eb097604d2075c6d101d618b402782490c6e489c2168c1b02a2368a075c0eb0966059425d84c519ce52ac5ec416581d617f431b8135096e0612075c693104200140b880eb0c5a18dc6b2842d261a234c46d886d11a2013c409818102a2064a09ac4c5199d03ae31680050d2620840b88637009e092410082410269037e3c0825281af15ec2e2408589d2336203ec48928ed013e00283630da201f400280eb27ee0d6c44f804f010a035c06f839919da338c53985fe81bf33746ce8d91062a2fca06bc60d07323452042c07d000a03842558217027e26d433593f7113e035c0278be71b6e306a03ecb9b00fa00141ad8b79009e1a4c0f8407d809e01f45d5800506b60dec5bc404f8da2013c1218164809f013c00280d71735013e027800501ae0dbc1ad804516f22eac2bd80df0ef20f3c4ae895f01de22fc41b94b72962170c2cf8bb70c061804484404f800a03ac5cd800501d6013c2c1800501d602120a9c44303fd0506a2583e4825f19dca324129891207aa086c4bd07c1000e001830c81ff1dac15b40f583fa1792065c5d9019502160428005008a0d6c24a86710f4e1fec0c48948810b02141248d5d049201f46b8408597562ef403ed4f9000901161ad804480bb228c086402b8ae22a5c2bc401984ce1ca487a4005810a0174002801925461064015876d0ed203fc22780f50c6e36a468d950900f903fe02e80192546001420c802b0ed21db405181ed0c6e36a468d95090f4e18b48e98da10836067401e402ba5461374277945b02b24a6c1038401014607b403c8560803318dc0dd805d0032111c2278d4118d24cfc1af8ce28033017400c8197047a18dc07f81bb000a131c09480a1013600ac11e84c9035a04fc0b7843306fa3a72094c23d03de07b409f817327ea10ca015cd4118d2099c20b90ef29c2419486b8eca803303fc0dd805d003218dc31f8bfb0146124401589bf03ce104c223844f027e2fac130836b2456099c4ab402b82e606740158bea81ff18b414f40f389324c1c8168d10812f364431d8d7680fb31a43d38267233101b69d981ed00cb04cc0da405d80ca04bc02e809700ca01b49f493d101e601f41a285a0812f019403680050d26025c3fb80ff01e701940368d5c812f019403680050d2604a407f80f300ca01b402e801900fa025a094c06500da01740948d5e81e70014036806501e61a4c0a080ff8ed2208c04f876d0c4248b2079cd590c52355a04fc7511ae1019607f8065013e03cc64e83d0813f0174032806d013e01f416540ff80ca00641c440f7833a496a032c06501ee19bc24585cf01fd04562108cfa81ef019400c822902a64c1c4a788b701ee02840c681150f4e13f40f3856d17d5045608a80050eda01940a9875100da05d20c6c0050032063403281150452054c983895510761d44245806d033a1db40ba81eb17d505d634987a50ed2517a07bd307129e22dc3a88637178e10b43d3826701ed054e00c8c1b022b0174032866f031a01b4002811500fa054c2e784b90486178a0a9c6370c7e341a08ac05d031a01b400c817500fb516c94d827b011e532406880e702b210040a982370a4a15c42ba81150aba0b4403e4229800a00645f34065800a0064036814100ca08a431b8c9d1b2508a631b8d1083a7067427e406598122f8c60181d3129e22dc1148bc506ba0192114c7ad0916099c2148dff072d083e28481ea80cb117c9f28be300ca30220f5c4b52a0106360c680050d2618b40a0881d0eda45442ab86371b45074e9838a150b8e2f8a0c6c24300324fca0a0c06d02520172079c005028101b603686d0812f0bfc31a8d6480db01743b0846d090e316c0ac9311296a038c03681d3097203cc04b818d01de385a079c76108da121c62d8159262252d407184b90692063407780f2831b06342e5930483a7006402e94b5060e01b462d81592622038c0e98c1b000a303c5f387ad06ea36ca0e9c0190e56093c0bac1d317fd01b602e8019296a090c1838761090e316c09f800503d605d46078be70f5a10b403641eb8486306a0e9c635181d063676085c9024905d600287fb181e1eb45f3414d826605ba0a0c63718f103cea03822881b335dc3cf8d8a80bb1b4402e80858c6e32a202ec175031a065c0dd863709721ac425c822901e63b2402e817301b2338c540848d036e13b425884df0ba204fc0a6814111b235fc279889d0146210444881eb010a104c1ae8c6904ce0b0415c87010fce25f414941bb800a18dc68d41978c6e2ec20c9c5ff180d063600c816482eb0064027412da48221b41e3404f848604d2015c41b06d613aa00fc489038d006600c80af045e007c096863727d20614027862d00563292027c4cd0942013ca64855b08fa05d2096c019003e0114057822f0c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x614692868303e2347c4829389296232ec2e580ef0bb21ffc68a41f1840205d458384d70bfa011a0c2c0fb160e05d631e8d1a81f7346c0378be701f62e1405786291a3d03ee33b80fb1a06123c178806f17ce495c67c920d197612f40f98201008e52c407783a70ef234547a4857b12b623ec433894b118e3a042328ec681f701bc5f3896f03e101be07d806f1a4903ee0c28d1f01f62e140ba823b1a0608e458382f106be49fc149406f9a3606140378d1e830b03ec5c281750476340c178826f263101be07d8b850f4a1b7433c806e82eb061413080fb02ea2c1c5c28d1b02d64cda0bac17518fa061468180fb170a07d417880470d1a199468d86a11a2a1a0c69283cf02ce17b44e3887b04950f3e432924104974c241254175830a340c07d8b8505e20f3c58380470d1a199468d86a51a2a176c063895902ea34321e7c0fb170a0bc40db83cf1a3e1a343328d1b02d634540a480c7206e1efc68a8d1b1a1a512c6f043cf830a340c07d88e9170906161b18184800b001495b4029800a00a2020c00500810f1e00284f88123001404843b9800a3fa21d6c00515b50e8e0028cea873300146d84397800a2eea1c7c0050ba50e260028b8e870f001469a4385800a34ba1bdc0051a910dbe0028d7c869f00146064349800a358a1a2c00519c10d0e0028d82867f0014609432f800a35a2190c0051b550c560028dac84a300141284313800a2ff2186c00517dd0c1e0028bf6860b001460b42f7800a35b2178c0051a410bb60028b3c85bb001459242d9800a323216ac00519610b460028bae859f001463342cb800a31ba162c00518a90b060028ce8856f001466642b1800a3662156c00517710aa60028da4854300146a3429f800a306214bc0051b1109f60028d8684f3001452b4269800a35d2120c0051a1507de0028cd482cb001464b40fb800a34840b28d030d0a26d407d818584420d7c65d8779030905960b281f71a3d05962638165160e03ec68d843924ea09a469241f7800a07dc65d8d210d0a26d463e848b02ca2c1c2d5843506ba30da0fbc0051a421a144da8c7d02ca07dc583416583e2001469086850d1a09ac35040fb800a348434280fb1a3e1a34350827904c103ee07d8b0704d609f40b280fb160e09ac14b8d030482349214bc0fb160e12841af8fb1052732ec2228cf881f7001413e8c7d1a421a1411f8d032116131c14986a306be1a3465d8d1f01fa1de40bd831301f50a4e0028d21047e340c26392a31a2a09f463e88171a4a0f9c13c8d1e84fb00145be8d2084f300141db8d2084df001469088171a4a1a341378239160e422c9c48d1b0c9e3e8c4a4886d245624fca2b8cf884df00146928d210d1a346c3b68fa30f4a3b444a4813f10da25b449f864f0fc218ec16a9389227a159c686426b800a3484342826b17ce0984845938903e307c468f426b800a34843428d1b0efa02bc68686271a3d09a60028b07047e131c68d8439065e2e14690868d0d06064c32f80051a421a0c34689b518fa122c40a896d11a5098668d881b04c2347c0028d210d064e2468d85db0c763432130cd03098e50ec4b0887929a62c1c2fe81f5008e52d4a598d1484b71ba494a424388b61bb42898483215508de122823917f108be5cd8229847e2d320d5c68d0645022e092835d07e5020e7de8559221d00b67de90ef21fa0b9c0419109054600b41738fbd21de43f404191090dd60a8c29f910d023606ac83485a30b820d840459112805b1c347de805b21de00b47488087108220fc96d8783051e45c419384bd045241a408d910d0b72444ca0191110dbe4c6c137937906d6397445442298b8216ec889910d280606aa041c5390452020c4ec4229854614e4372870d00b600b474882290f064c8c1479171268a12f404382db10820bac95692db284a09bc2f0885909220dac46742298a7220fc20241aba1de4444a09903b03563ef42a18fbd0dbe0b6a0ddc005198e09a4642412d800a2e8c95c8d7c80fb3d24271807c81e708ec25d81f30cfe4c54920886d20ce417449f949f0c1216fc46540b59f664b4c95293b303cd02c62bd8f4912b6257c4b088c7106e21e40584047800a08a402380b5005234745da8dad085a49dc4a48955117620ec4d38291182633943b58a8b1a8606ec98b40b5808e02d492b822f1a3d02d602382290976347c5db8c15047610b424589a71282234c46a924110ce45940798d8d028e02d493c906720ba176469e87bd0ede05cc0778ac7025a08da079c86d1e92337a023c005008e53ec07941158bb60d3c3be40f384b6495c11480f30d061df412140f381e6206c49d40f38976122c08a905901e5096e11494fb170a12eca1d896310762f9c25d823b1eed094e3408e2c845308a4124c005008d08dea1784fe845308a411b8248816303ec3bc80fd016109266928d1f048301cc68d4237845208dc25d94fb16ca32bc33f922704762f4c92b91d5190508de40d824124ae1f4c117876d0f8648dc31487a71b5108a611482370491092e1ad8cba84930014014868304922e1468f8be70f8602d421b8361186d09263be8d1f0487346c3138d0c846f08dc120d4fb182a2edc11d84e906b6339a11ecc0f04762ec211bc0050052495ca7d822f9a8a2edc6d0922f081908a61148c7b0c5231e2114d4fb1959086610c875b239e1f9491142198f3a) (ReplayFast.packedGroup 6 0x35c31d8ba481af068c346946d0032001c1ba807d17fe14143c080450e6a0fdc8fa407d891a08ec26f88d311aa49044338167027e2d0c0f34007836e08f46348c0f19c62a045d881f5000d00ce00e8b7d06c20d6c1b1804700de064c2448375006608f46348c0f19c610a44e6403386c20d6c1b1803b003a2df4023819302f2543c28f868d28da006403781e906ea0f9403e938905de1a0c28b90d50d1207bc0ce841307c630846398033183501f633a837500de12242e583930826136c46988d511fe219c03e8b4d16f203f406b407da2ca08ec5e4807d17c10e4e0f781ed026605bc02581731e322f241c98b5c87cb0d8439a4179808e1a34a36873500de07a4220851721aa1a240bc81ee87c72ef45bc859f26a62ec20f4cd7f18ae2ffc0198ba4803b0d8c1ad8249113e00740d181e887a31bd414543bd8a9a153c80943118bb203945f28231024a095c28d42f18bf60bc42a5853320090bc67fd853f23c90ac613a8d8483d30bdc0e1c2f10641069e6678bf91ad6111469840b180322e6c6678bf91ad607cc33e80b0805700ac092417da6b217ba0bcc19d08a502d61fc87128077069c09183d10d064e240bc8363016a011c01d40b5816a069c1e8868303d212b40918117023a028c04d808f06c20d6c1b1821d06f6195c32e863907da14ac0e193e7031e0ef426a8002816b069c08b811d02460ac41bd86388077069c1e8868303d20d8405187350246045c08e8179011e0d8c05a803b08a608741bd86570c720fb41be8094816b028c9c483e3013605bc09980b502fa2fe20f4c12326b100ee04d80a307a212b401d8361034e1cd409186832712045c08e836307c607a41888fb306f6203431c94bd26520fb49eb818f05760e7201dc51b0a2e495401d43e39a9a18a46a743e18476054a1e8c1a702460f3e1b1937a879b19449d743b78d021994724865927b90dee3289376863b18549c44311863a0c440518067022e047404d835b06c60edc32886550c720fb40dc837a876f0c7418880a300ce069c08b811d02460d6c1b193590d3e196432e863907da0dee0c78139299d08c6340909d28d900e601c88b0834f0924051809b06c20d8c0d3873506f5069e07f8231054209bc17b82cb0642123c0d3437b8052028c0bc836106c60dea00ec30504de092c17b801d05810dee411809104964502158c3ed230a026c047852b0246028c1b08363012a1cd432786570d3e00a441181f101224a9490a853b2411074e1b18153973609d45db40978c52359200cc019008218f46c840578562025c1588d9100ae1a341e8405785620cc45d580190b12010200cc2b1003201bca5c80571aba054c1f781a307a1054e0a98d3b0562015c6ae801900de52e45d582751b2e068c1e741538562015c6ae801900de495c2218c0703a636743f884a904ea365c0d6815309d233720e9c0571aba006403784430fee206c88c8275086e365c0e98c6080af0ac400c806f29722eac1bd80571a76495c93f8c0705c6367202bc37b0562006403794b91756015c6cb826b1b3a16646c8437b8562006403794b917560dec1e640198032301c1db82b1042f085c0c943b787a20eda00cc3b700320f4613a8d9680330e0c1db801909ae08841f782b10d0a4e2404bc5db012d0ede1588d5d07a20f841db8baa87c30ac46ae83d104d636744b78c070d1a422c9c4864f24ee228c26389491a7621b40ce916310210f466cb86291b210176620805c803301bc158848907a22eac3428b7d194210b413a8d97015e4e2460385db1aee17cc0b98e6b1a7613f40c58c610e6a00621e8c4d700de080402383d1096612e4a558c0687a310b424984d911aa219c8b28d90879f051c60343cd856234ec6c885991b3a0eae40b931886f70ac492b8c0707de0d7c1b18cdd07b2328216fc37b182909d613a82df06f608ec24684b9107250ea1c9c48d047612e42f98227082621cc4ce81ee86f70bc41bd839324ae18a46a0842104ea267c5d843958bb608721c9c629181d0dee13a8629166623a45d842f180520bc415442fba96a206a178c073073109d63198275052653ec03742df8c522ec2149d4b9001e010213ac629055109be014839884d71a341d5421d8d4a4dc434f4193a9620e4c327811b26b103d609b86850d1e1fc4a5a88e703264a6c32280f4842f25bc38b42099d320e543eb41bd8aba161a0d8c35f0581067e3a18c0682c32da48448baa82031cf4006852281670ea45aa80b28023004410481370491036e153879a80230584008810126b5004600880d101b60d8c95182090372040479a864d270204cc7b5812100520d7c3c0800507721da453041018226004626684a1042e08743268f3504660404008815f0361058610484a108f2058410b821d0c9a3cd408081bd0491058623c835f06ca133406d820701c203440cf816106fa0bec36286bd0f9e0f320b0c4cd094207e40b08f35046604e400884850ca64e020b0c4cd0942193432d86db2701050e1bb8d5502c2227c253814284c310e417b40e984ea03a2085c29f02160dea125c305055a08ec17b41f1868618a41b74189856e0a0c1c2412d852e04b4120409583c2025201bc5f7006d06163aa84af0e7e4a6a037c2f100de2f9c0c28d2502ea0b7c6814175830a34940ba8b0703e22e14135818883e30bc40378be702ea2c1c92b8cf9096a)) (q (ReplayFast.packedGroup 6 0x2a601480a881af09bc4399241019b24d498a84a505a903061af82c1093a0ddc13780ad01820c1400883e90559030600182d504de0b8c15e82ad12964a8c9838018815b02d41768131015a0bb405ac443049102b605682f700520c1411f80a8815b10fc12440a9873200ec17b826102620c1425c9275055102761c18248812b023c04a40938d6e54e2043c7a72439020e341802881030064612875118e501f6383942a80db14548b385f880c31f145c5402d805a442a02dc7c5070d016640e80a8808711440848a8b013a06e201dc24910320db201cc72f08161cd201acaf709d22b22017d05b179100ae85082b5210d001e00385550aa614ec802400784e215642a1920080070d6c1b180030052001c0028781103e4532003c0030492129400383630056061c02082f7047e0c12015c003000e0d8c017802b05d900be001836300520d6c0028781103e3e440fd8249094a001c1b082fd001e3b9c4da80e127c2057409b825d090219340b485d5075a00e47518f6b23b64704092902524220ecc1d785dd2466468429886e3054e0b6a015c2f7048a0ab2001c02b006a0d8c1ad836116fa074c001802f01d6011425d8c2906aa0604444924111a6393a015c36306b60d845be81d30056000c0178123024217642ed87350b2a1aa4a87801918522e6404083191f7e3e6c2c98fc4806b0d8c1ad8361000e2df40e98003005e08a4091811b0bb649742ca873501d6134422c8439010500be7c5824501d5000e01580030cb2010c00c81d300061a343478035005e0d6c3c0803b226a162c2c69143063e410201dc1d300061a343478035007600bc32e865b06b61e040038121208203040498593035e0fac8a183f12625010e2ec8252806b0d8c01a403b805e000c347835b0f02074c5be836305fa00ec036402f80061a3c346865906b61e0401581d316fa001c88f802f1ffe048c08e811723e2424431c8043254a16ec8f4404382ee07340e28042805f072c0e090bf21ba41ec9b6400386b61e0401581d3000600bc02c91f10246075c7ff40598b9607a2021d0bf02664372017c02f024607a201acb7d008500be1b1802f0b960872017c35b03a61e04001802f03ae403a017c00306b61e040e98b7d06c20d8c2ed802f174a09146a9402f8e6a0ef2001c35b0f0200ac0e9911f00c201f400191350246024a001d1131d4a0d841ad82fd006a3f1c2a5802f2206543c458807707f60ffc979912d00064e0c02d86af21ed00be01782fd00b20aac04386af108243dc956831706324104237914280fb0184015835b0f02447c0e9800706c20d8c17e807d226a02b401ac11d022e00d2056c35b0f020d8c1b0800703a600ac030807d226a3a9c752911f1f8e116c22c941f07d60fc488189790636016487b80db208101f63c081230bb63f1c0e890af08b6116439a83b3016901b6091811d022e44d401ad04120de00d42c680ad019a21344728bc322763f44423406186b61e040e981e902460302015c363045e0874015804d045e05040e98b7d000e0d6c1b1865b0cba1a343c0806100da104c1d080d700fa03040228181098e222492088d308ba03aa060cfc70392432a03ec07d0181035e00381af02d20fc49dd40c183ae07147db406d80c20d6c3c0868d005605040e98b7d06c603040368093008a06040bd8faf03b6431a060c0070181024e88981db1f8d01b6036807d808a08fc075406d83b201b2030c17d00c101b60e290d880c300ac307822f06c64dec256828b0de2187a015c22f0282074c5be800706c20d6c1b180dd022e0394823817d08b6091c4cd802b0d1a0754030806d090608da036c235008701f4036402b9336116c82380430d3e1a9c06b851700561acc049829c849b193c8ba42438a3626ea11ac781046e0acc21a80eb227500ae01582a481cb039425280dd023a08bc1bd81170c7205f437083c307820d441bc817681cb0374003836106c605f422c94490dc208d206ec363028208bc0e981b306b60d8400380e502fa1164a2480dd046a049412b935c81cb116c0d940dd81ca037418b935d046908de886910b0b7641a211ac4a5051908be2ec85db0246074c003836106c6145c02681b308f6116a0a0c229023617642ed925d046a11d40a0422b8d1e0872114c68f03d30d8c10e41d3800e01040bec5d906c62acc9bd41798c02180c872416b9f3a080c7d540d782d6090a069c2f10bf61e8429e402b808200ac036407d848a054a036c237173500ee11b822e805701041228228803b1cd40489140800f034c03684a500fa007400385db06f600ec1ad868315664e243c0802b0c160c3c18f840b0d8500ae55985db024a00ac12b851d26ba1392069c01d000e176c1e7406d80fa00745be800700760d841b1871701a6114c03681ee81a70d8c1ad803b000e00745be87170bb6035c9bd84ad1566034c0f393b32976182c026943102f9034e55984ad0bb60664069817d2976002c17994490a3a1d7c19240d786c6001c00e864d072901f600e800706c6045203acbf9098603f411587791d2500ce33b8074800f0d8c0038d530c763592003c03306b600ec00e80d708f6001c1b0807d049a4b4c39a8441056101f60bc835b0076007406b800700320dd403e82de82f3001c00e8b7d03a5035e1d38310800f00cc00e8b7d00760d841ad81a30d1a51b400c847b000e) (q (ReplayFast.packedGroup 6 0x5160518131059d050e298838e8023153c00841418aa2004209bc54d002104c631d8010825f18c4008412d8a8a0042087c543002104262a08010820b14fc00840ff8a72004207dc537002103d629a801081e7156400840e58aa60042070c729002103060bc80c081bf17641184083810637b203ec4d7008d017e02f807c81bb020c0e740db81065262018c6790061036625e83d681af13141c540d380120512067c0fd060d033600183668187176c051806902be147427d40c1a1c2181490340bf8b0219a205ec3db008102e69698fb303da41ea057c1ef03660102056c0110c324a5422040ab80221cb42938440813b198c32f83fd0c221042042c0a101461cd400880cf047610f201cc03900f5005600d8015021d01ee1778579002101ce008873505dd016e96f83d10a3101662908010800f15dc003801080af15cc0698010809f1104008c0571aa600440398d8480230164008804f05ba0bfc36081f7297e1334348951d02e634dc02d922b12ba0d9445f84230589016600882ff0d2251b40279291008100461af8011000a205c06f401180b200445d28d8b1e5e35fa02ccb27009f09f4027805904d625bc35282ff010a34dc04e844b01563e0403d40aba90208b439b409d80b225bc17f827d04d6013c04e4085888e067409181ec80b309f40278011174a021402c84c9088e3ec492b927f093e0bfc88c843101560d9462c40ab87061e9c5a89151228e369c161837e813b1db4185915080b3021469b836b083609f402c82ff2a362e0c6c24085809e027417f80851a19027602784cd294a36143148d06810b0db402c404f809e205c01440738c5235fa027cd8b009e34dc0088ba52456256c58a8d7e809f013c039881724ae0bfc042809d06c6326a04ec2ff013a0d8c5e7409d80222e941718a5b00ba03ea042c01101b22e92039c04f04d200445d2800302ca00a414b879f05fe25bc1a19307129221b4761835f03ed013e039804f297e0bfc18980bf04f200445d282e300ba0902027c073068600445d2808505fe0654014829706be04140fb804f0481021603980bf010a0c4c0ca81050fee0044096408580222e941718c41048101ce2238681102e176492b938906be36145ed82ff0f8650ec000895b01264a5448d8073010a3002039c94b00222e9476385951d7e444a008c05700e60bfc0088d5280e7015c6a9800500222df45ff8c990156335a02bc073000a02742ec80570af60ac434680af17fe02b40208d7f0cea05fc43288d3018219245d294b902e902b60578bff000a02742ec805700e602b404e84bb1afe0e441c08ba4815f0ac4002807309ae4834a5f85950f0234dc0578b27083e444c22a8e67026e12345d240af83260012056cd8b015a000c64c409d8562001426b835480e7001417f80b900e62e941228b2680e70ac417f8005015e03d417f809d1a6e52fc26b8073103624a2039c297068601cc1b7409d85fe027406680c301ae228c5d28b7d017a05548ea8677192502f69068aef015e02f206bd20d19b205549178d81193622cc5be855f1749030e04e80cd05fe48341228ba516fa030c66c81551935030e24487c50976030a04ec2ff013a0b7431e836e813b0a5c21080d704820dbc0f8812f015e027206bc1a303e1033606682ff01720bfc1d38040819b0bfc1228ba5019a04dc15840cd8c7a341a061c7a7037d03062c1822105fe051c0c18167134e34dc020813f082606b205fc029052d02f6668862919a502e60c982b0815b12e41e2409d84820dbc0a78ba4810f196435040598fa648940004043a41a001201dc3ed0bd20252010c08700dd003e05c8484800b0274037800f05da008400282f7048a0ab411f8305026e0a6a002c03b05420d94165835f000a48ac0d082c08043010c00782ed00760a84213803b0542016419080ad060a1f8c360836529460b041658283004243f2056c00f05da00eca8182a080b300ec2fe83c6808709bc02c82f6801f010c037826f001e0ab433f803b23aa0a82021c03b0542010c22582f7096a09bc00782ad0936104ca30400f84de00a40218413013a01bc225889f001e355417b82d505520ee405e8309108902a6225824880b300ec0ab82a08087010c0d8805900760a84054832113be257c455895b1296219c021826f09820bac24c833b00324a8c15681f30cfe28ec763885506b21d3c3a5879d06d20dcc1b8806f093a0f0409f8211055202fc06185e1051227bc19a85bf066d010e13780a9064200ec15087c909820bdc247947912b6257c4b188ab1076010c160800305aa071c175833b052201bc02b894d055a07cc42a8005255d010e001802901520c8401d82a10f920bdca3c895b129609bc05682ad1476207c16a83b901e60c1454580431f6609f41ae8521059610748e340ad80760a843e4947912b6252c137835b05aa033419d806f001e015a054c03b054202a416080ad018207940379369019b09bc5f982a881830bdc482830500760a840a382ac815b06c4054c0a901de52c407e830481530f5402cc00305a900ee014803b005202a405682f701820c14125823f05da050c037842d00b1030617b94bf038502a612480ad01820ab40a180a88183030417b826f06ee02b406d83050972035c0669067127e05cc3de93bf08d224d456840db81fe02a605482ec819b09bc4ad886d0199) (ReplayFast.packedGroup 6 0xc202cc00500b2176c07e4059800a1a3c021801501f6046c9ce92451f66134415787d301fe01646b540ff81f60014347811b248a134415787d3273a3ecc078801900861e0409080170402000c03480ff018e40cc82f85c120a103fe65687b3190d03f63478015043903ee00a822b0009025e04b8d6a81e30e9c00240598f0203ac02c920e80630e446544017800600c400b8b68806303c40028043002a005c5bc8b9b098a122c0a994bf0326167c018842709b6234c7c5883c802f001400b917681f3472c7f98105238903c600a8115000902f61d980da81533fc48e481052385027e00a8003191e027c00c4069891a122c5b4405d80d23f0a029d12500223f2a01ad03d026e40fa019c13701ea480a000c015000200c60208005156a52d458f85d90d02206c13a948716710006000800315c9000658f800104762b240218af7000a1a3c24681f309760bac7a4877907aa256c4af896301de2154455883b248a0cdc99584d107962c4a000c03100022c7c0218af700060a12018c00315ca00cc05e83c9159201742fe898b008200d4a5a8ab500a6234c46a924110ce419c82e80f900622cca029c001163e12e402992bd0e8d00ce05e8ac9006a000459f8b1f0152000458f84b916664ae4037829500662b7205ecb131592000458f8041028e055c09a8ab480bb2ce40008275163d00060008b390c522cca000c0050d1a010433280050d1a0104340805d159207eca8d94bf03562c4c03387c50002096c30988e301a2167434f405d800a02f455a8817167e126c4c5805d166601bc81682e3129248bc58940a9800a2cfc55a829300de16b4599408d802203cc8274089a02e04dc800406b9ffe04dc8094069826e3efa031d0190212402a02bc011021e03cc84692d5211d00be00087e5131d009e0138fbf1f8603ec7e0402b821203d48fc4029876a05ba013c027223a03fc8944027825a050488d4017800a1a14347812102361c6a00ac003002a009c00b8cb2804f005400b8029004e306a014c0050152018c4d2402787b202a200bc3ab0009005600b801500321ccc0544017800a000c6548629195a0054845824d002e18f402040178d1a01a44b7806b17ae40b44a4886d245624fca2b8c86802b03c4002868121164e24054836506be1e0400a80170e6a03f43bc8c1523361f0c02c9221212e481200bc0f106be0d9400a802f01de0014340908b002e4e240db85830152135c0018b2b0146093c277837b03da0894013811f116200a404682eb0286241c44085b704a1005607880050d02422c00b938901520d941af8003029600540158057014607b412782250279015e39a878101c21de484f402b8d020074277844b079a2cac7d280890e6a00aa00ac0f1000a422c1af811304ae00542778b2b076d0056078835f002a095c089811700060d94054800502961a04845801727124a8c09e8057177e0c8c5f2816f0cb6197405b82c680af095c34087350e0a015c4d18f190a364b34717413d87aa047a078c0050d02422c9ac4017800a02a40018145134a03bc00b83d515c9005e001835f06ca02a400289a501de24ec0a5878109de045c0fd908b002e0ba4175813d1e920ce421d81a105023c6c0788c87058e4ea200bc0a9000a005c4d2414b984a30a42814145a54602a4001814505d6053c2db814a829f16dc564414b8c7a303a0a2cae517ae2da411c84e8827b0cac1968338823f32b45eb8445190d040ea6d812481530d7c00180050152205c2778c7519da040c0988ce28207040c0d58ce70c52338a081d08b0032338c3d2862919ce1a341988b790f2204fc0a48bbf008102a698c8004804f268c61d8027256501ae24d849916d100a653e89032705007600e802909de2812014c029014602a484140298052028c39a402980d6028c01492a501a3034489480f5223903460848137223501fe0818b5c8053078403f80290152028c04d80d100d601f4088c0030e6a042c83292a51ad6030404985190222323c626811984ce01ba088d17901ea45ca086cd6b00de2fe449c8d308217054c081c0df0476466a068c123014601ac95280d1088602a4014807f21061cd41f080e58fa60aec1ce80df81c23132035c1e1014601ac00e40d1814600740f080d100d7048c346824d00d60c72068c0a3005202d2043c651010d033e395825e816b04bc0988c0a81530074047809b014607840f1946d0cae025410293e7168e114a04ac24301bd02460988b9480ff007401dc1e30d0a086c2358b03023e03441268094805300740f081e30d1e08cc239939d0136046423e824d0279007605a80a9000601fc0218029028a033c25d801d053e00cc1a7401d8146051403f8453019e00ec01481e10122007201dc4bb008600a4047809b082603bc08881031aaa14ac01d810b01ca0cfc314834e82170e5c085831481cb0cf4019823b05a1033e229807f011e026c051814503c2038406781030a5600ec19786290691033e02183070052007639a88232142007411190e680ff023c04d80a3028a07840f1841300fe03941c282d9056e062407082bf1132229c08680ef019e04740a540e583c607840a280a3011e114c6e180290136104c03f84bb029e048c08e81171aaa052c5b580e507120c3411d81ba81cb0a0c26d88d9113a0afc15c872508ee09940728dd8829f00a41d180330689)))) (q (q (ReplayFast.packedGroup 6 0x1a3400a821d000a002c00f84130082005c00a800302461da400682e1089a1b5c013809f033e058401484b909b2234c46a924110ce00fc09f803303cd00fe0b38018806705cc1134027826e0074011802703364b443598514804f1a340f3861d0dd20312011c61121aa079a00ec01d021203cc803400d802a001400187690246002c00b8735004e003401481371346008c03f881b006500a600b8003018d0036006864f03fd009e40d87350ed2491c327800d004e2e640409148804f268c029400d8d1a23c401f89228017007c0208017002a000c006800b024600a4013876900e20e3439a8073013e010c40d8063021e44c2039c735002e005400e810b1f8a04b489540718006002c3b480290246005c00a84530e6a04dc040809f008603442968fb31f9e2e62013c041003e003401480050016048c2098017002a000c038807700e601a439a87d3004e00ac0c6823b2756138203bc453095205c402d407380060054020801f001a002c091802900e201ca03ad1e500224012015c02b240e40240a091ec80e7005c00a87350fa60aec013802b0216481a038cfb30a4e079c38180bd08a501960798011235e45cc1538c4c8053002c091801506ba0b84226807d0052462484b838d057603ac044801123fd00a61ae8123002a039a00ed011021e480a005c00300160284170800725a61c14081400b802a005c00e800b0a2e01ca006c01f000a010400185db014600a400686b300ca00bc2b84065801a1acc00285db0146000c375802f000d003600a8017000a176c051800b0a3a102c397807a8017002c004800d03ce056c2294029803e104c020844d00fa00a201ec6b3005f4b049fe81028053005c00a810c803f00140208017000600bc0508029003e176c91c81ed00ca04cc0068571000e06d4375801300e2030c0d4401f8052010401780a100ca007a010c03d004207f40374065802e07b4057807900c9019e21080f8803f00a4020802f01420d740028017002a000c0f680af026606d400980750116536c109806703f20a4c26a801f0b1e02cc0c2401f8f02000c3b480e5007a027c12c8415003e0604054407581560014020802f014207b40148017015e04cc0da807702e60d7400180bf01d2508c03a80e5256203fa074c01500fa039e3c0804a817f0484020802f0142001405781ed02e600a41ae800305264a6c3b480bf01c9035e6b58bf91a62333c0cb806e815701040178029015502fe3c080150bea048400b800301fe027c0cf825918fe07d401e8415003e04a41b58181195a234c4318301209902ae1ae80050f02005c00a84d50bea019c34e869b0242172c05081ed015e04cc0da8077002604fc0b980030fa6206c94d804b00fa508c2548075101a04ec1d480d7017e01145f881151f1a0f4c77a40758e0636bc05586f305cd012e3e980eb0576408c087920e8053010401780a106ba001400b801500061a340f680af033601d408f81350d064e2492384d50bb604f40c8819b21aa03f430c80e50cc61c0c0538daf25960b9c025936f0052039c17c80e8827b0d4c9f892d105ce1acc381804b298a036c13f4135808200bc1ae80a100ea00140f680af00061da409e86a50bb6435407293f1026a407a09ec893005d04de09a8ffd026e404209ac01101e647ca072d0d501c9047e0c8819b000a005408f4075800a07b40c8819b002a01d408fc6850ab607fa03ac00503da05cc03a868301fd01d600281ed02e6005c00a80032712172c0908781023e01d4667411f8bea02bc09f817301ae011408a842117e10456194904c81af01a406b810504763d5c106410580d211842cf40d780d2191c07d823b16d2035c5bc40ff802e000c04f819f00d2010c25c80fb9c8e137a007c00f0cd10396072900701ea3ff2072c011021e479a06cc1591605021606c8b5c806311b49468356805f01040178031010a0054091937b000902160518735002a023c091811d002e4a6c3e992d321060344072810b073a02140c640a596a631246228c47183e05b461640338ed2020490f4031808207b40178017015e04cc0da807700f200cc3e980308067001400186850526062c052873509ce001c78c812125361da43b68081041e00cc8fd40a5800a00542ed8571010710049bd4031800a07b400b80af026606d403b807900e2003400180a5024a176c39a80311d963c6417288af07760e940418299018f027c021c043033d00c639a80af000600c406382e507760862018c031015d031e39a801503d609d4636402f800a010400b801500061a3406680fb00b2176c0918121023607b4057819b032200bc00582f5019e197c2bf803f018e0d5c2348fdf02dd00be0c8819b015e1a3401290d501fa02bc0af873505ca0864a5e82091e3200ba07ec6e90c26185c05640fb802a010406680050526461407d8117023a048c1f6837b04bd03ee8c28015019a00143468017000607b4057819b02c6056c39582f500b2176c09094230e6a097c32f80870afe00fc063835704aa492404187b1077602b478c88e3005f2d7439a802f01e3313406cc23b1791031e1a686ab034a1dea02cc01506aa0012021c23b02c100c63078218802f03c407d8041002e006433e8059297e005402185f503e6000c0188c8f199e35946988497018e0bac0a4821101b2219207dc059042e0012018c245050e) (ReplayFast.packedGroup 6 0x30ea007c0a3000a1a042ec938901a651b432e865b0d4a093c5f28803001d001e00286810bb2002c00a80cd01464e240698113002207b40f384532766004c003942f20524b043648ac6802750649ea932d158d00461128453029a07ba007c34106961cac24286db0272079a006c00500121a042ec9389001e01f4006400f800a1764352801505f500361ae8015000a002434085d92712005c00684fd034d00361ae8015000a0024075878105461a042ec800306f6002c051938901a633dc00b800d000e50bc03c852f05ce4b0422481df297a06d415d8127233e431401b9230801b0b840a69238801700142ec868127120054065807d001647744a1800d06ba0b843c081ed02e6003c112804a801f005400280eb0bb2005c001812501de003c74994e8801f2f642818bcc801b1cd4005c0050016047404d80948017001434085d92712032c03e8015000e4e9c7d9870503da002c066802108a5002e0038fb303da005c00a835d0892035a004c01500060014020800b001a00440098019001e176c091811b019a006c03e8009003e00749d38020803b013c96f801c803f000c13b8015019a005c002809f004614b402785190dea024c3898219021600a41fa80c1003e464c645826719fd008e2678021009e1464018805a8043425c8c48fb3158d002600492d3009e265c010812f191500860378c4d01c2099c8bc810f1fa5007e09787dd191604648ca401b833a079c00d8009009a013c9d392d1231a1f34563401b833a079c26790d5009e4e9c0b793b306fa1614968400f8032004c001801f023a01ec02480ed0036003c0ce945c801f007c0098019023a01ec024800700f6000c007401f802a0334002837b0032004c00b8015003e049412f80a30136023c1f6908300b2063c03e92d30222034200fc0190026001400a800301de045c1a3807b000e007c344851d06aa00f200fc003003201ec4cb80070026005c00a8173033a01f401780a5297a02645fc802129d221e44b0850e80330054002801f06aa0054009800300fa006403781531aca35ac0b68c8e8043131c607862917e9007e8ac80048027004c00f929b002a00148ac937a803f007c00280150242044c26581e704f604ac06681bd26f5004e00f8005002a004c2ed808300f5004e002868503f20054273807b009e048408d93a71fbe0334235846908da11c41ab918d2312004c346809d0e81007e0028117023a048c04d808f1fbe03641bd802508da02ea008c00d00160104008808f0246047408b8005000609341bd801f07da056c0a8401f88860ddc05d825f08ea11b482481dd12210046020800b08860014149800d03da02bc0b9819d0332004400f942f128e056c0b18003000e085438a821f01ba03fc072864b2975007e00285db28463ecc39a804e8023110c0f68199015e056c0b1818f033a005406684cf0e560bd4976928f06ad003e01e851c801b002c0078377000a0a4c02080a101ee112492880110142112407b948924a2056c27e8173001a43541ae8017002a000c3c080b9009e0b3416b8daf01ca087c07f80dd0e22007c1f080b4803f082c016400d814211241cf948924a20ddc07b800d002302840029489002a176c9bd94bb0952512455e400da1aa02e4006804e801f0104005800f08920284002801524a20e7c07b80af008e156c103815f1fbe0094236937b023602ec40d8086801f11240509251073e03dc00780050bb61a9405080af002a206c2ad86672975003e0508449015e03dc27e800f21aa3ecc027400f8142112407b839f24a20284057800d925a02841ae8017002a000c6d780e5013e156c058400b803e0014020800300160a4c01d800d0bb60484581929b027e43543b4800f05c204dc010809e801f0054229400d8082001400f800b0526005422980050d4a00ec00a82e100f6100440d400b8016003400285db002a0d52006c00500161a3400f8413002e0054001800d0d064e2409181210236003c151835d05c20b4c16485f50f020044011802b01d6011401a8033004e3f0a01ad06d04763e2a019c03300be225401393930d9e40fa019c027220100ae82b90132322427c367884125b609b4139921a8047010401180f31f8e3f5c7cf827320360c0c5b482031f5a1f9c30790208047042407985f501d6011403484db11a6009c7e0802312d900462fa801101e6017403580eb008a009e11d81048023004402e8fa120263f8c19980eb008a08ec5bc4011811a00448fa91af211e017c99c86ce801f002c0028041001a1a0c92393890242048c346801f002e005400180cd08a61cd48c284a900da003c0688029004e036c3d883b3076202b40f38fed00a2197c06740278e06029c21280fd0056038403a80f50fba47da007c00d0082002c002801f002a114c34184a900da1a340669389023604840918017000623c400781e71f9e0ecc06d87030a021cd438987350246005401380df00ca3ed40448ffb1fc60f743664027802e04c411e400f91e2010422984a900da0c9c39a87f10826066c0ef8611231a4b4412a86fb0e06036c09b879d07623fb40288805001e12cc0138029006601a426d88d7106a00d4070813100c21fba01ac23b0262303a019c73501be01940b58090805302140788b52804f017401a86ff00ae1b3c02a8841107e4b6c3c1826d051e43b2006c0050016)) (q (ReplayFast.packedGroup 3 0x7b42b8837704c605cc025806901f608ec0c680670b3d003e00285d9002e1a049c4801517ca049400880b7019a113400781ed06ee005406680050bb21a94a36865d0cb6000c0094017800a17641bd8681023a028c04d80c880274dec8c584a9077e121416b84030431004600285d917ca049405b946d0cba196c3409389002e005422881070696056c0f3810109524dea007c01706ba11341cd81ec801b005c00285d90d024e2416f8017002a2fe2005d489089a51bc0ad4007800a002434085d92712005400580a301a60034066800718b6038c0ac872b049d001e00a80cd001600142ec837b26f6003c00385110eba) (q (ReplayFast.packedGroup 2 0x3682002c0050d1a005410e8001000a176c32140038c66000600080050012001c14980050bb2002c00b800d0d024e2400a800326f6036c1ef8173012e12e40a98069047603ea005c00f01aa00142ec86a5002e00343409389002a000c2d4807b2a26462c373937b007212a43ab835d089a002c1df8781098e) (ReplayFast.packedGroup 0 0x431e80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34997 : (runProg 6 (evenMask 217) (s34997,get4 s34997 0) p34997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,Z6846,(R u1 Z3 1)⟩,⟨Z671,(R (R Z4355 u56 56) u120 120),Z7770,Z671⟩,⟨Z1404,Z5275,Z1404,Z1404⟩,⟨(R u44 Z2197 44),Z6060,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z161,Z3472,Z7091,Z161⟩,⟨Z936,(R (R (R Z4657 u56 56) u106 106) u120 120),Z936,Z936⟩,⟨(R u93 Z1497 93),(R Z5447 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6278,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3684,(R Z7417 u80 80),(R u72 Z328 72)⟩,⟨Z1105,(R Z4984 u106 106),Z1105,Z1105⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6446 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z528,Z4098,Z7537,Z528⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨(R Z1920 u103 103),(R Z5772 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6682,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3315 u120 120) u124 124) u127 127),Z6878,(R u65 Z31 65)⟩,⟨Z724,(R (R Z4454 u56 56) u120 120),Z7838,Z724⟩,⟨(R u60 Z1420 60),Z5317,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),Z6114,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u72 Z184 72),Z3528,(R Z7162 u64 64),(R u72 Z184 72)⟩,⟨Z988,Z4904,Z988,Z988⟩,⟨(R u93 Z1529 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6328 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3762,(R Z7450 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1138,Z5010,Z1138,Z1138⟩,⟨(R u39 Z1770 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),(R Z6530 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z551,Z4146,(R Z7563 u64 64),Z551⟩,⟨Z1336,(R Z5150 u106 106),Z1336,Z1336⟩,⟨Z1961,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1961,Z1961⟩,⟨(R u60 Z2949 60),Z6742,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z6942 u80 80),(R u65 Z64 65)⟩,⟨Z784,Z4535,Z784,Z784⟩,⟨Z1441,(R (R Z5359 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6158,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z256,Z3577,Z7285,Z256⟩,⟨(R Z1015 u24 24),Z4928,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5523,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6365,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z465,Z3860,(R (R Z7478 u64 64) u80 80),Z465⟩,⟨(R u88 Z1177 88),Z5057,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u44 Z1826 44),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2719 113),Z6578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z570,Z4191,(R Z7629 u64 64),Z570⟩,⟨Z1356,Z5197,Z1356,Z1356⟩,⟨(R u39 Z1996 39),Z5968,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z3002 60),(R Z6784 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3424,(R Z7033 u64 64),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4576 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3632,Z7364,(R u72 Z287 72)⟩,⟨(R u88 Z1033 88),Z4955,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5567 u106 106),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z497,Z3885,(R Z7500 u64 64),Z497⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5092,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1850,(R Z5732 u106 106),Z1850,Z1850⟩,⟨Z2780,(R Z6628 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z599,Z4235,(R Z7732 u64 64),Z599⟩,⟨Z1382,(R (R Z5231 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6810,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3207,Z6854,(R u65 Z19 65)⟩,⟨Z688,Z4379,(R Z7786 u64 64),Z688⟩,⟨Z1408,Z5283,Z1408,Z1408⟩,⟨Z2205,Z6078,Z2205,Z2205⟩⟩,⟨⟨Z165,Z3493,Z7103,Z165⟩,⟨Z953,Z4675,Z953,Z953⟩,⟨(R u29 Z1501 29),(R Z5457 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R Z6290 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3704,(R Z7434 u80 80),(R u72 Z334 72)⟩,⟨(R Z1119 u24 24),Z4989,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1733,Z5611,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6498,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z536,Z4104,Z7543,Z536⟩,⟨Z1316,Z5128,Z1316,Z1316⟩,⟨Z1935,Z5781,Z1935,Z1935⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z6887,(R u1 Z36 1)⟩,⟨(R Z748 u47 47),(R Z4486 u106 106),(R Z7845 u64 64),(R Z748 u47 47)⟩,⟨Z1424,(R (R Z5336 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6128,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨Z191,Z3538,Z7168,Z191⟩,⟨Z993,Z4910,Z993,Z993⟩,⟨(R u93 Z1533 93),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R Z6338 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R Z7455 u80 80),(R u1 Z408 1)⟩,⟨Z1160,(R Z5022 u106 106),Z1160,Z1160⟩,⟨(R Z1813 u103 103),Z5654,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2648 60),Z6540,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z558,(R Z4163 u106 106),Z7583,Z558⟩,⟨Z1343,Z5160,Z1343,Z1343⟩,⟨Z1969,(R (R (R Z5848 u56 56) u106 106) u120 120),Z1969,Z1969⟩,⟨(R u60 Z2961 60),Z6753,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,Z6951,(R u65 Z68 65)⟩,⟨Z793,(R (R Z4540 u56 56) u120 120),Z793,Z793⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z6178,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3593,(R Z7298 u80 80),(R Z268 u8 8)⟩,⟨(R u88 Z1020 88),(R (R Z4933 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1580 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6370,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z472,Z3873,(R (R Z7482 u64 64) u80 80),Z472⟩,⟨(R u88 Z1181 88),(R Z5066 u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1830,Z5700,Z1830,Z1830⟩,⟨Z2734,Z6586,Z2734,Z2734⟩⟩,⟨⟨(R u44 Z574 44),Z4203,Z7708,(R u44 Z574 44)⟩,⟨Z1360,(R (R Z5204 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R u39 Z2003 39) u47 47),Z5978,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u63 Z3018 63),(R Z6791 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,(R Z7071 u80 80),(R u65 Z115 65)⟩,⟨Z898,(R Z4596 u106 106),Z898,Z898⟩,⟨(R u93 Z1484 93),(R (R (R Z5399 u56 56) u106 106) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R Z6232 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z291,Z3639,Z7390,Z291⟩,⟨Z1042,Z4966,Z1042,Z1042⟩,⟨(R u88 Z1643 88),(R (R Z5577 u56 56) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4054,Z7518,(R Z507 u106 106)⟩,⟨Z1254,(R (R Z5098 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R Z2784 u120 120),Z6660,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4240 u56 56) u120 120),Z7737,(R (R Z614 u80 80) u108 108)⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),(R Z6817 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6869,(R u65 Z23 65)⟩,⟨Z696,(R (R Z4406 u56 56) u120 120),(R Z7793 u64 64),Z696⟩,⟨Z1412,(R Z5296 u106 106),Z1412,Z1412⟩,⟨Z2230,Z6086,Z2230,Z2230⟩⟩,⟨⟨(R u72 Z173 72),Z3500,Z7133,(R u72 Z173 72)⟩,⟨Z960,(R (R Z4693 u56 56) u120 120),Z960,Z960⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z6305 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3729,(R Z7439 u80 80),(R u72 Z380 72)⟩,⟨(R u88 Z1125 88),Z4997,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1750,(R Z5618 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z542,Z4114,Z7553,Z542⟩,⟨Z1323,(R (R Z5134 u56 56) u120 120),Z1323,Z1323⟩,⟨Z1940,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R Z6700 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z6897,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),Z4495,Z7849,(R Z772 u80 80)⟩,⟨(R u60 Z1428 60),Z5343,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6136,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R Z7199 u80 80),(R u65 Z221 65)⟩,⟨Z1003,Z4915,Z1003,Z1003⟩,⟨Z1552,(R (R Z5499 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u49 Z2505 49),(R (R Z6345 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z429,Z3794,(R (R Z7460 u64 64) u80 80),Z429⟩,⟨Z1166,(R Z5036 u106 106),Z1166,Z1166⟩,⟨Z1818,(R (R Z5659 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2677 u120 120),Z6552,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z562,Z4170,Z7607,Z562⟩,⟨Z1348,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1348,Z1348⟩,⟨Z1974,(R (R Z5864 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2990,Z6766,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z7007,Z87⟩,⟨(R Z802 u8 8),(R Z4564 u106 106),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1460,(R Z5375 u106 106),Z1460,Z1460⟩,⟨(R u109 Z2315 109),Z6192,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3613,Z7309,(R u72 Z275 72)⟩,⟨Z1024,Z4941,Z1024,Z1024⟩,⟨(R u93 Z1591 93),(R Z5544 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩⟩,⟨⟨Z481,Z3877,(R (R Z7487 u64 64) u80 80),Z481⟩,⟨Z1186,Z5075,Z1186,Z1186⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨Z2754,(R Z6600 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u44 Z580 44),Z4212,Z7721,(R u44 Z580 44)⟩,⟨Z1368,(R Z5215 u106 106),Z1368,Z1368⟩,⟨(R u39 Z2035 39),Z5990,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6798,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R Z7080 u80 80),(R u65 Z125 65)⟩,⟨Z908,(R (R Z4607 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1488 93),Z5410,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6244,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z314,Z3645,(R Z7402 u80 80),Z314⟩,⟨(R u93 Z1070 93),Z4970,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1655 u80 80),Z5589,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4065,Z7523,(R Z511 u106 106)⟩,⟨(R u29 Z1266 29),Z5106,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1866 u108 108),(R (R Z5748 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6668,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z618,Z4280,Z7744,Z618⟩,⟨Z1392,(R (R Z5254 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2146,(R Z6026 u64 64),Z2146,Z2146⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6873 u64 64),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4442 u106 106),Z7810,(R Z719 u80 80)⟩,⟨Z1416,Z5305,Z1416,Z1416⟩,⟨(R Z2236 u108 108),Z6096,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z177,Z3508,Z7146,Z177⟩,⟨Z983,Z4703,Z983,Z983⟩,⟨(R u29 Z1509 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z6314 u80 80),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z386 72),Z3741,(R (R Z7443 u64 64) u80 80),(R u72 Z386 72)⟩,⟨(R u88 Z1134 88),(R Z5005 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1761,(R Z5633 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z546,Z4126,Z7558,Z546⟩,⟨Z1330,Z5143,Z1330,Z1330⟩,⟨Z1948,(R (R Z5807 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2934 113),Z6713,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z6911,(R u1 Z44 1)⟩,⟨Z778,Z4507,Z778,Z778⟩,⟨(R u60 Z1432 60),Z5350,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2255 44),Z6150,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u65 Z239 65),Z3568,Z7207,(R u65 Z239 65)⟩,⟨(R Z1010 u24 24),Z4921,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1556 29),(R Z5514 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R (R Z7467 u64 64) u80 80),(R u65 Z446 65)⟩,⟨(R Z1171 u24 24),(R (R Z5043 u56 56) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1822,(R Z5673 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z566,(R (R Z4175 u56 56) u120 120),Z7623,Z566⟩,⟨Z1352,(R (R Z5183 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u39 Z1983 39),Z5960,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6779 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z7027,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4571,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1464 u124 124),Z5380,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z282,Z3617,Z7349,Z282⟩,⟨Z1029,Z4946,Z1029,Z1029⟩,⟨(R Z1627 u24 24),Z5549,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2526 49),Z6394,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z486,Z3881,Z7493,Z486⟩,⟨(R u88 Z1229 88),(R Z5081 u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z1838 44),Z5719,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2769,Z6612,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z584 44),Z4229,Z7728,(R u44 Z584 44)⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨(R u72 Z2071 72),Z5998,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3051 u127 127),Z6803,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,Z7085,(R u65 Z129 65)⟩,⟨Z931,(R Z4650 u106 106),Z931,Z931⟩,⟨(R u93 Z1492 93),(R Z5436 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u39 Z318 39),Z3671,(R Z7409 u80 80),(R u39 Z318 39)⟩,⟨(R u93 Z1088 93),Z4977,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z4078,Z7533,Z518⟩,⟨(R u93 Z1286 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1870 u108 108),Z5759,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6676,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4342 u106 106),Z7757,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,(R (R Z5264 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2156,Z6036,Z2156,Z2156⟩,⟨(R (R Z3180 u61 61) u64 64),Z6840,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,Z6848,(R u1 Z5 1)⟩,⟨Z682,(R (R Z4356 u56 56) u120 120),Z7782,Z682⟩,⟨Z1405,(R Z5278 u106 106),Z1405,Z1405⟩,⟨(R u44 Z2198 44),Z6064,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨(R Z162 u8 8),Z3488,Z7092,(R Z162 u8 8)⟩,⟨Z941,(R (R (R Z4658 u56 56) u106 106) u120 120),Z941,Z941⟩,⟨(R u93 Z1498 93),Z5448,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6284,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3688,(R Z7419 u80 80),(R u72 Z329 72)⟩,⟨Z1114,Z4985,Z1114,Z1114⟩,⟨Z1712,(R (R Z5604 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R Z6448 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z531,Z4099,Z7540,Z531⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6684,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3316 u120 120) u124 124),Z6879,(R u65 Z32 65)⟩,⟨Z729,Z4462,Z7840,Z729⟩,⟨Z1421,Z5322,Z1421,Z1421⟩,⟨Z2241,Z6118,Z2241,Z2241⟩⟩,⟨⟨(R u72 Z185 72),Z3530,Z7163,(R u72 Z185 72)⟩,⟨Z989,Z4905,Z989,Z989⟩,⟨(R u93 Z1530 93),Z5479,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),(R Z6330 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3763,(R Z7451 u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1140,(R Z5014 u106 106),Z1140,Z1140⟩,⟨Z1789,Z5645,Z1789,Z1789⟩,⟨Z2626,(R Z6532 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z555,Z4148,(R Z7565 u64 64),Z555⟩,⟨Z1337,Z5152,Z1337,Z1337⟩,⟨Z1962,(R Z5841 u106 106),Z1962,Z1962⟩,⟨(R u60 Z2950 60),Z6744,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R Z6944 u80 80),(R u65 Z65 65)⟩,⟨Z787,Z4536,Z787,Z787⟩,⟨Z1442,Z5363,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6160,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z264,Z3585,(R Z7286 u64 64),Z264⟩,⟨(R u88 Z1016 88),(R Z4930 u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u29 Z1567 29),(R Z5525 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z466,Z3861,(R Z7479 u80 80),Z466⟩,⟨(R u88 Z1178 88),Z5058,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u44 Z1827 44),Z5693,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2720 113),Z6580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z571,Z4195,Z7701,Z571⟩,⟨Z1357,Z5198,Z1357,Z1357⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5970 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6787 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,Z7039,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4593 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),Z5388,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6222,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3633,Z7371,(R u72 Z288 72)⟩,⟨(R u88 Z1034 88),(R Z4959 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z5568 u56 56) u106 106) u120 120),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6410,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z499,Z3886,Z7513,Z499⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5095 u106 106),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1851,(R Z5733 u106 106),Z1851,Z1851⟩,⟨(R Z2781 u120 120),Z6654,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z605,Z4236,Z7733,Z605⟩,⟨Z1383,Z5238,Z1383,Z1383⟩,⟨(R u45 Z2090 45),Z6012,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3208,(R Z6855 u64 64),(R u65 Z20 65)⟩,⟨Z689,Z4399,Z7787,Z689⟩,⟨Z1409,(R Z5292 u106 106),Z1409,Z1409⟩,⟨Z2209,Z6080,Z2209,Z2209⟩⟩,⟨⟨(R Z166 u8 8),Z3495,(R Z7127 u64 64),(R Z166 u8 8)⟩,⟨Z954,(R (R Z4677 u56 56) u120 120),Z954,Z954⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R Z6292 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z340,Z3707,(R Z7435 u80 80),Z340⟩,⟨(R Z1121 u24 24),Z4991,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z6500,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z537,(R (R Z4105 u56 56) u120 120),Z7544,Z537⟩,⟨Z1318,(R Z5131 u106 106),Z1318,Z1318⟩,⟨Z1936,(R (R Z5784 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2902 49),Z6693,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z6893,(R u1 Z37 1)⟩,⟨(R Z750 u47 47),(R Z4487 u106 106),Z7846,(R Z750 u47 47)⟩,⟨Z1425,Z5340,Z1425,Z1425⟩,⟨(R u44 Z2247 44),Z6130,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z194,Z3540,(R Z7191 u80 80),Z194⟩,⟨Z997,Z4911,Z997,Z997⟩,⟨(R u93 Z1534 93),(R Z5492 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R Z6341 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R Z7456 u80 80),(R u1 Z414 1)⟩,⟨Z1161,Z5024,Z1161,Z1161⟩,⟨(R Z1814 u103 103),(R Z5656 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2651 u56 56),Z6546,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z559,Z4165,Z7584,Z559⟩,⟨Z1344,(R (R Z5161 u56 56) u120 120),Z1344,Z1344⟩,⟨Z1971,(R (R Z5853 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u60 Z2962 60),Z6758,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z6963,(R u65 Z69 65)⟩,⟨Z796,Z4546,Z796,Z796⟩,⟨Z1451,Z5368,Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6182,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨(R Z269 u8 8),Z3594,(R Z7303 u80 80),(R Z269 u8 8)⟩,⟨(R u88 Z1021 88),Z4935,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u93 Z1581 93),(R Z5535 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6372,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z475,Z3874,(R Z7484 u80 80),Z475⟩,⟨(R u88 Z1182 88),Z5068,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1831,(R (R Z5703 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2743,Z6588,Z2743,Z2743⟩⟩,⟨⟨Z576,Z4206,Z7710,Z576⟩,⟨Z1362,Z5206,Z1362,Z1362⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z3041,(R (R Z6792 u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R Z7074 u80 80),(R u65 Z116 65)⟩,⟨Z904,Z4599,Z904,Z904⟩,⟨(R u93 Z1485 93),(R Z5401 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6234 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z293,Z3641,(R Z7391 u64 64),Z293⟩,⟨(R u29 Z1044 29),Z4967,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1645,Z5579,Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z6418,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4055,Z7519,(R Z508 u106 106)⟩,⟨(R u29 Z1255 29),Z5100,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1860,(R (R Z5739 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2785,Z6662,Z2785,Z2785⟩⟩,⟨⟨(R Z615 u108 108),Z4246,Z7738,(R Z615 u108 108)⟩,⟨Z1389,(R Z5251 u106 106),Z1389,Z1389⟩,⟨(R Z2133 u106 106),Z6020,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6831,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6870,(R u65 Z24 65)⟩,⟨Z714,Z4415,Z7806,Z714⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨Z2231,Z6088,Z2231,Z2231⟩⟩,⟨⟨(R u72 Z174 72),Z3503,Z7137,(R u72 Z174 72)⟩,⟨Z962,(R (R Z4694 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1506 29),(R Z5466 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R Z6306 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3733,(R Z7440 u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1131,(R (R Z4998 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1751,Z5620,Z1751,Z1751⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z543,Z4122,Z7554,Z543⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨Z1943,(R Z5800 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,Z6899,(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R (R Z4498 u56 56) u120 120),(R Z7850 u64 64),(R Z773 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5345 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6140,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,(R Z7200 u80 80),(R u65 Z226 65)⟩,⟨Z1004,Z4916,Z1004,Z1004⟩,⟨Z1553,(R (R Z5504 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7462 u80 80),(R u65 Z434 65)⟩,⟨Z1167,(R (R (R Z5038 u56 56) u106 106) u120 120),Z1167,Z1167⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6556,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z563,Z4171,Z7618,Z563⟩,⟨Z1349,(R Z5176 u106 106),Z1349,Z1349⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R (R Z2993 u106 106) u124 124),Z6770,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7012,Z88⟩,⟨(R Z803 u8 8),Z4566,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1461 u124 124),Z5376,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3614,Z7311,(R u72 Z276 72)⟩,⟨(R u88 Z1026 88),Z4942,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u93 Z1593 93),Z5545,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z482,Z3878,(R (R Z7488 u64 64) u80 80),Z482⟩,⟨Z1191,Z5077,Z1191,Z1191⟩,⟨(R u44 Z1835 44),(R (R Z5713 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2755 u56 56),Z6606,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u44 Z581 44),Z4219,Z7724,(R u44 Z581 44)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R (R Z2056 u8 8) u56 56),Z5992,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6800,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R (R Z7081 u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z920,(R (R Z4608 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1489 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6252,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u39 Z315 39),Z3647,(R Z7403 u80 80),(R u39 Z315 39)⟩,⟨(R u93 Z1076 93),(R Z4972 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,Z4070,Z7525,Z512⟩,⟨(R u29 Z1267 29),(R Z5108 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1867,Z5755,Z1867,Z1867⟩,⟨(R u63 Z2802 63),(R Z6670 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4294,Z7754,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1393,Z5258,Z1393,Z1393⟩,⟨(R u44 Z2150 44),(R Z6028 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6837,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3312 u120 120) u124 124) u127 127),Z6874,(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4443 u106 106),Z7833,(R Z720 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z5308 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2237 u108 108),(R Z6100 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3510,Z7147,(R u72 Z178 72)⟩,⟨Z984,(R (R Z4714 u56 56) u120 120),Z984,Z984⟩,⟨(R u29 Z1510 29),Z5471,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,(R Z6316 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3756,(R Z7444 u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1135 88),Z5006,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1762 u106 106),(R (R (R Z5634 u56 56) u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z547,Z4134,Z7559,Z547⟩,⟨Z1331,(R (R Z5144 u56 56) u120 120),Z1331,Z1331⟩,⟨Z1949,Z5809,Z1949,Z1949⟩,⟨Z2942,(R Z6716 u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R Z6935 u80 80),(R u1 Z45 1)⟩,⟨Z780,Z4520,Z780,Z780⟩,⟨(R u60 Z1433 60),Z5353,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6152,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨Z244,Z3572,Z7245,Z244⟩,⟨(R Z1011 u24 24),Z4925,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5517 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z6358,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7475 u80 80),(R u65 Z447 65)⟩,⟨(R Z1172 u24 24),Z5045,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z1823 44),(R (R Z5676 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z4182,Z7625,Z567⟩,⟨Z1353,Z5185,Z1353,Z1353⟩,⟨(R u39 Z1984 39),Z5962,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6780 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,Z7029,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4573 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1465 u124 124),(R Z5383 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2320 109),Z6212,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3618,(R Z7352 u64 64),(R u72 Z284 72)⟩,⟨Z1030,Z4947,Z1030,Z1030⟩,⟨(R (R Z1628 u24 24) u64 64),Z5554,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6398 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z488,Z3882,Z7495,Z488⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5083,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1845,Z5720,Z1845,Z1845⟩,⟨Z2770,Z6616,Z2770,Z2770⟩⟩,⟨⟨(R u44 Z585 44),Z4230,(R Z7729 u64 64),(R u44 Z585 44)⟩,⟨Z1377,Z5225,Z1377,Z1377⟩,⟨(R u72 Z2074 72),Z6000,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3054 60),(R Z6805 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,Z7086,(R u65 Z130 65)⟩,⟨Z932,(R Z4651 u106 106),Z932,Z932⟩,⟨(R u93 Z1493 93),Z5437,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6270,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u39 Z319 39),Z3672,(R (R Z7410 u64 64) u80 80),(R u39 Z319 39)⟩,⟨Z1091,Z4979,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5596,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨Z519,Z4079,Z7534,Z519⟩,⟨(R u93 Z1287 93),Z5113,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5768 u106 106),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6678,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4345,Z7760,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1400,(R Z5270 u106 106),Z1400,Z1400⟩,⟨Z2161,(R Z6042 u80 80),Z2161,Z2161⟩,⟨(R (R Z3181 u61 61) u64 64),Z6842,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3202,Z6850,(R u1 Z12 1)⟩,⟨Z685,Z4362,Z7783,Z685⟩,⟨Z1406,Z5280,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6068,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨(R Z163 u8 8),Z3489,Z7093,(R Z163 u8 8)⟩,⟨Z943,(R (R (R Z4659 u56 56) u106 106) u120 120),Z943,Z943⟩,⟨(R u93 Z1499 93),Z5449,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6286,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R Z7421 u80 80),(R u72 Z331 72)⟩,⟨(R Z1116 u24 24),Z4986,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z533,Z4102,Z7541,Z533⟩,⟨Z1309,(R (R Z5123 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1925,(R (R Z5775 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6685 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z6880 u64 64),(R u65 Z34 65)⟩,⟨Z741,Z4470,(R Z7841 u64 64),Z741⟩,⟨(R u60 Z1422 60),(R (R Z5323 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2243 44),Z6120,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u72 Z186 72),Z3531,Z7165,(R u72 Z186 72)⟩,⟨Z991,Z4907,Z991,Z991⟩,⟨(R u93 Z1531 93),(R Z5488 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6334 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3764,(R (R Z7452 u64 64) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1146,Z5016,Z1146,Z1146⟩,⟨Z1800,(R (R Z5648 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨Z556,Z4156,Z7580,Z556⟩,⟨Z1341,(R (R Z5153 u56 56) u120 120),Z1341,Z1341⟩,⟨Z1963,(R (R (R Z5843 u56 56) u106 106) u120 120),Z1963,Z1963⟩,⟨(R u60 Z2958 60),(R Z6747 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,(R (R Z6945 u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z789,(R (R Z4538 u56 56) u120 120),Z789,Z789⟩,⟨Z1444,Z5364,Z1444,Z1444⟩,⟨(R u44 Z2264 44),(R Z6168 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z265,Z3589,Z7288,Z265⟩,⟨Z1017,Z4931,Z1017,Z1017⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5526,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z469,Z3866,(R Z7480 u80 80),Z469⟩,⟨(R u88 Z1179 88),Z5062,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1828,(R (R Z5694 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6582,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u44 Z572 44),Z4198,Z7703,(R u44 Z572 44)⟩,⟨Z1358,Z5199,Z1358,Z1358⟩,⟨(R (R u39 Z1999 39) u47 47),Z5974,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6788 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,Z7054,(R u1 Z103 1)⟩,⟨Z883,(R Z4594 u106 106),Z883,Z883⟩,⟨(R u29 Z1477 29),(R Z5397 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6224,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3635,Z7386,(R u72 Z289 72)⟩,⟨Z1035,(R (R Z4962 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u88 Z1637 88),Z5572,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z502,Z4050,Z7514,Z502⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5096,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1854,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1854,Z1854⟩,⟨(R Z2782 u120 120),Z6656,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4238 u56 56) u120 120),Z7735,(R Z612 u80 80)⟩,⟨Z1384,Z5242,Z1384,Z1384⟩,⟨Z2107,Z6014,Z2107,Z2107⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6813,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z6857,(R u65 Z21 65)⟩,⟨Z694,Z4402,Z7789,Z694⟩,⟨Z1410,(R Z5293 u106 106),Z1410,Z1410⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩⟩,⟨⟨(R Z167 u8 8),Z3496,Z7128,(R Z167 u8 8)⟩,⟨Z957,(R (R Z4679 u56 56) u120 120),Z957,Z957⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6294 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z343,Z3710,(R Z7436 u80 80),Z343⟩,⟨(R u88 Z1122 88),Z4992,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1735,(R (R Z5613 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6502,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z539,(R (R Z4106 u56 56) u120 120),(R Z7545 u64 64),Z539⟩,⟨Z1321,Z5132,Z1321,Z1321⟩,⟨Z1937,(R Z5796 u106 106),Z1937,Z1937⟩,⟨(R u49 Z2907 49),Z6694,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z6895,(R u1 Z38 1)⟩,⟨Z767,Z4490,(R Z7847 u64 64),Z767⟩,⟨(R u60 Z1426 60),Z5341,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6132,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,(R Z7192 u80 80),(R u1 Z195 1)⟩,⟨Z998,Z4912,Z998,Z998⟩,⟨(R u93 Z1535 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),(R Z6342 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3774,(R Z7457 u80 80),(R u1 Z415 1)⟩,⟨Z1164,(R (R Z5025 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),Z6548,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z560,Z4166,(R Z7587 u64 64),Z560⟩,⟨Z1346,(R Z5172 u106 106),Z1346,Z1346⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,⟨Z2965,Z6760,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z6988,(R u65 Z70 65)⟩,⟨(R Z798 u8 8),Z4553,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1453,(R (R Z5369 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u109 Z2313 109),Z6184,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3595,(R Z7305 u80 80),(R Z270 u8 8)⟩,⟨(R u88 Z1022 88),Z4938,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z476,Z3875,(R (R Z7485 u64 64) u80 80),Z476⟩,⟨(R u88 Z1183 88),(R (R Z5069 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z1832 44),(R Z5710 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2751,Z6592,Z2751,Z2751⟩⟩,⟨⟨(R u44 Z578 44),Z4210,Z7718,(R u44 Z578 44)⟩,⟨Z1363,Z5211,Z1363,Z1363⟩,⟨(R u39 Z2031 39),Z5986,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3045,Z6793,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z7076 u80 80),(R u65 Z117 65)⟩,⟨Z906,Z4603,Z906,Z906⟩,⟨(R u93 Z1486 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3642,(R Z7398 u80 80),Z298⟩,⟨(R u29 Z1050 29),Z4968,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u88 Z1647 88),(R (R Z5582 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2552 113),Z6420,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4056,Z7520,(R Z509 u106 106)⟩,⟨(R u29 Z1260 29),Z5102,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1863,(R (R Z5743 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2786 u120 120),Z6664,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4247,Z7739,(R (R Z616 u80 80) u108 108)⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨(R u44 Z2140 44),Z6022,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6833,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6871,(R u65 Z25 65)⟩,⟨Z715,Z4422,(R Z7807 u64 64),Z715⟩,⟨Z1414,(R (R Z5299 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2232,Z6092,Z2232,Z2232⟩⟩,⟨⟨Z175,Z3505,Z7139,Z175⟩,⟨Z967,(R (R Z4695 u56 56) u120 120),Z967,Z967⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2446 44),(R Z6308 u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u72 Z383 72),Z3735,(R Z7441 u80 80),(R u72 Z383 72)⟩,⟨(R u88 Z1132 88),Z5002,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1759 u106 106),(R (R Z5621 u56 56) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),Z6514,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z544,Z4123,Z7555,Z544⟩,⟨Z1328,(R Z5141 u106 106),Z1328,Z1328⟩,⟨Z1945,Z5802,Z1945,Z1945⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R Z6900 u64 64),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),(R (R Z4499 u56 56) u120 120),(R Z7851 u64 64),(R Z774 u80 80)⟩,⟨Z1430,Z5347,Z1430,Z1430⟩,⟨(R u44 Z2253 44),Z6146,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3564,(R (R Z7201 u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4917 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u29 Z1554 29),Z5509,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z7464 u80 80),(R u65 Z440 65)⟩,⟨(R Z1169 u24 24),(R Z5040 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1820 44),Z5667,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6558,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z564,Z4172,Z7620,Z564⟩,⟨Z1350,Z5178,Z1350,Z1350⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z6773,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3408,Z7022,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1462 u124 124),Z5377,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6200,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3615,Z7312,(R u72 Z277 72)⟩,⟨(R u88 Z1027 88),Z4943,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1604 u127 127),Z5546,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z483,Z3879,Z7490,Z483⟩,⟨Z1193,Z5078,Z1193,Z1193⟩,⟨(R u44 Z1836 44),Z5715,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2757 u56 56),Z6608,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z582,(R Z4226 u106 106),Z7725,Z582⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨Z2067,Z5994,Z2067,Z2067⟩,⟨(R Z3049 u124 124),Z6801,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z7082,(R u65 Z127 65)⟩,⟨Z924,Z4614,Z924,Z924⟩,⟨(R u93 Z1490 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3649,(R Z7405 u80 80),(R u39 Z316 39)⟩,⟨(R u93 Z1082 93),Z4973,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z513,Z4074,Z7529,Z513⟩,⟨Z1278,Z5109,Z1278,Z1278⟩,⟨(R Z1868 u108 108),Z5756,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z6672 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4298 u56 56) u120 120),Z7755,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨(R u44 Z2151 44),Z6030,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3313 u124 124) u127 127),Z6876,(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4446,Z7835,(R Z721 u80 80)⟩,⟨Z1418,Z5314,Z1418,Z1418⟩,⟨(R Z2238 u108 108),Z6102,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3512,Z7158,(R u72 Z180 72)⟩,⟨Z985,(R (R Z4715 u56 56) u120 120),Z985,Z985⟩,⟨(R u93 Z1527 93),(R Z5474 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R Z6318 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3758,(R Z7447 u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 Z1136 88),Z5007,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1763 u106 106),Z5638,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),Z6524,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z548,Z4138,(R Z7560 u64 64),Z548⟩,⟨Z1333,Z5146,Z1333,Z1333⟩,⟨Z1951,(R (R Z5812 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2946,Z6725,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,(R Z6936 u80 80),(R u65 Z62 65)⟩,⟨Z781,(R Z4527 u106 106),Z781,Z781⟩,⟨Z1434,Z5357,Z1434,Z1434⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6154,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z247,Z3574,(R Z7247 u64 64),Z247⟩,⟨Z1013,Z4926,Z1013,Z1013⟩,⟨(R u29 Z1564 29),Z5519,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6360,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3830,(R Z7476 u80 80),Z455⟩,⟨(R Z1173 u24 24),(R (R Z5047 u56 56) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1824,(R Z5687 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z4183,(R Z7626 u64 64),Z568⟩,⟨Z1354,(R (R Z5188 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u39 Z1987 39),Z5964,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2999,(R Z6782 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R Z7030 u64 64),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4574 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),Z5384,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3619,Z7358,(R u72 Z285 72)⟩,⟨Z1031,(R (R Z4948 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1629 u64 64),(R (R Z5555 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2528 49),(R Z6400 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z491,Z3883,Z7496,Z491⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5084 u56 56) u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1847,(R (R Z5721 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2777,Z6620,Z2777,Z2777⟩⟩,⟨⟨Z593,Z4231,Z7730,Z593⟩,⟨Z1380,Z5226,Z1380,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z6006,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6807,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨Z139,Z3470,Z7087,Z139⟩,⟨Z933,(R Z4652 u106 106),Z933,Z933⟩,⟨(R u93 Z1494 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6272,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3675,(R Z7412 u80 80),(R u39 Z320 39)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,(R Z4094 u106 106),Z7535,Z522⟩,⟨(R u93 Z1292 93),Z5117,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1906 109),(R Z5769 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6680,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,Z7761,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1401,Z5272,Z1401,Z1401⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),Z6843,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3206,Z6851,(R u1 Z18 1)⟩,⟨Z686,Z4375,Z7785,Z686⟩,⟨Z1407,(R (R Z5281 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2204,Z6072,Z2204,Z2204⟩⟩,⟨⟨(R Z164 u8 8),Z3491,(R Z7094 u64 64),(R Z164 u8 8)⟩,⟨Z945,(R Z4666 u106 106),Z945,Z945⟩,⟨Z1500,(R (R Z5450 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6288,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3692,(R (R Z7422 u64 64) u80 80),(R u72 Z332 72)⟩,⟨(R Z1117 u24 24),(R (R Z4987 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1729,(R Z5610 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z534,Z4103,Z7542,Z534⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨Z1928,(R (R Z5779 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z6882 u64 64),Z35⟩,⟨(R Z747 u47 47),Z4471,Z7844,(R Z747 u47 47)⟩,⟨(R u60 Z1423 60),Z5334,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2244 44),Z6126,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z187,Z3536,(R Z7166 u64 64),Z187⟩,⟨Z992,Z4909,Z992,Z992⟩,⟨(R u93 Z1532 93),(R Z5489 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6336 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z406,Z3765,(R Z7453 u80 80),Z406⟩,⟨Z1148,(R (R Z5017 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1812 u103 103),Z5653,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2644,Z6536,Z2644,Z2644⟩⟩,⟨⟨Z557,(R Z4162 u106 106),Z7582,Z557⟩,⟨Z1342,(R Z5158 u106 106),Z1342,Z1342⟩,⟨Z1966,(R Z5845 u106 106),Z1966,Z1966⟩,⟨(R u60 Z2959 60),(R Z6749 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z6950,(R u65 Z67 65)⟩,⟨Z790,(R (R Z4539 u56 56) u120 120),Z790,Z790⟩,⟨Z1445,(R Z5366 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6174 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3591,(R Z7296 u80 80),Z267⟩,⟨Z1019,Z4932,Z1019,Z1019⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5527,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),Z6369,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z471,Z3868,(R Z7481 u80 80),Z471⟩,⟨(R u88 Z1180 88),Z5063,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z1829 44),(R (R Z5698 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨Z573,Z4202,(R Z7704 u64 64),Z573⟩,⟨Z1359,(R Z5201 u106 106),Z1359,Z1359⟩,⟨(R (R u39 Z2001 39) u47 47),Z5976,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3009 60),(R Z6789 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R Z7068 u80 80),(R u1 Z104 1)⟩,⟨Z894,(R Z4595 u106 106),Z894,Z894⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5398 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),Z6226,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3637,(R Z7387 u64 64),Z290⟩,⟨Z1039,Z4964,Z1039,Z1039⟩,⟨(R u88 Z1641 88),(R (R Z5573 u56 56) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z506,Z4051,Z7516,Z506⟩,⟨(R (R u88 Z1249 88) u120 120),Z5097,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1856,(R Z5736 u106 106),Z1856,Z1856⟩,⟨(R Z2783 u120 120),Z6658,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4239 u56 56) u120 120),Z7736,(R (R Z613 u80 80) u108 108)⟩,⟨Z1385,(R (R Z5243 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6815,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6859,(R u65 Z22 65)⟩,⟨Z695,Z4403,Z7792,Z695⟩,⟨Z1411,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1411,Z1411⟩,⟨Z2229,Z6084,Z2229,Z2229⟩⟩,⟨⟨(R u72 Z172 72),Z3498,Z7131,(R u72 Z172 72)⟩,⟨Z959,Z4686,Z959,Z959⟩,⟨(R u29 Z1504 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),(R Z6298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3718,(R Z7438 u80 80),(R Z352 u103 103)⟩,⟨(R u88 Z1124 88),Z4993,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6504,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z541,(R (R Z4108 u56 56) u120 120),Z7552,Z541⟩,⟨Z1322,Z5133,Z1322,Z1322⟩,⟨Z1939,(R Z5797 u106 106),Z1939,Z1939⟩,⟨(R u49 Z2908 49),Z6696,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z6896,(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4491,(R Z7848 u64 64),(R Z771 u80 80)⟩,⟨Z1427,Z5342,Z1427,Z1427⟩,⟨(R u44 Z2249 44),Z6134,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u1 Z206 1),Z3543,(R Z7198 u80 80),(R u1 Z206 1)⟩,⟨Z999,(R Z4914 u106 106),Z999,Z999⟩,⟨(R u93 Z1536 93),Z5497,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),(R Z6344 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3793,(R Z7459 u80 80),(R u1 Z420 1)⟩,⟨Z1165,Z5027,Z1165,Z1165⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6550,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z561,Z4167,Z7591,Z561⟩,⟨Z1347,(R Z5173 u106 106),Z1347,Z1347⟩,⟨Z1973,(R (R Z5858 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2979,(R Z6764 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,Z6995,(R u65 Z71 65)⟩,⟨(R Z799 u8 8),(R Z4563 u106 106),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1456,Z5373,Z1456,Z1456⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3596,(R (R Z7306 u64 64) u80 80),(R Z273 u8 8)⟩,⟨Z1023,Z4939,Z1023,Z1023⟩,⟨(R u93 Z1590 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z478,Z3876,(R Z7486 u80 80),Z478⟩,⟨(R u88 Z1184 88),Z5074,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z1833 44),Z5711,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2752,Z6596,Z2752,Z2752⟩⟩,⟨⟨Z579,Z4211,Z7720,Z579⟩,⟨Z1365,Z5212,Z1365,Z1365⟩,⟨(R u39 Z2032 39),Z5988,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6795,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R Z7078 u80 80),(R u65 Z118 65)⟩,⟨Z907,(R (R Z4606 u56 56) u120 120),Z907,Z907⟩,⟨(R u93 Z1487 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3644,(R Z7400 u80 80),Z300⟩,⟨(R u29 Z1051 29),Z4969,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u88 Z1650 88),Z5587,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4058,Z7522,(R Z510 u106 106)⟩,⟨(R u29 Z1261 29),Z5103,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1865 u108 108),Z5745,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6666,Z2787,Z2787⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4274,Z7742,(R (R Z617 u80 80) u108 108)⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2145,Z6024,Z2145,Z2145⟩,⟨(R (R u60 Z3074 60) u64 64),Z6834,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,Z6872,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4426,Z7808,(R Z718 u80 80)⟩,⟨Z1415,(R (R Z5303 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2235,Z6094,Z2235,Z2235⟩⟩,⟨⟨Z176,Z3506,Z7141,Z176⟩,⟨Z979,(R (R Z4696 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1508 29),Z5468,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2453 44),(R Z6310 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3739,(R Z7442 u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1133 88),Z5003,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1760 u106 106),(R Z5632 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z545,Z4124,(R Z7556 u64 64),Z545⟩,⟨Z1329,Z5142,Z1329,Z1329⟩,⟨Z1946,(R (R Z5803 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2933 113),(R Z6712 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R Z6902 u80 80),(R u1 Z43 1)⟩,⟨Z776,Z4506,(R Z7852 u64 64),Z776⟩,⟨(R u60 Z1431 60),(R (R Z5348 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6148,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,Z7206,(R u65 Z232 65)⟩,⟨Z1009,Z4919,Z1009,Z1009⟩,⟨(R u29 Z1555 29),Z5512,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R Z7466 u80 80),(R u65 Z441 65)⟩,⟨(R Z1170 u24 24),Z5042,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1821,(R (R Z5668 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2680 u120 120) u124 124),Z6560,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z565,(R (R Z4174 u56 56) u120 120),(R Z7622 u64 64),Z565⟩,⟨Z1351,(R (R Z5179 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u39 Z1981 39),Z5958,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6775,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3410,Z7023,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4569,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1463 u124 124),(R (R Z5378 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),Z6204,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z281,Z3616,Z7323,Z281⟩,⟨(R u88 Z1028 88),(R Z4945 u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1606,(R (R Z5547 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z485,Z3880,Z7492,Z485⟩,⟨Z1200,Z5079,Z1200,Z1200⟩,⟨Z1837,(R Z5718 u106 106),Z1837,Z1837⟩,⟨Z2768,Z6610,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z583 44),(R Z4227 u106 106),(R Z7726 u64 64),(R u44 Z583 44)⟩,⟨Z1375,(R (R Z5218 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u72 Z2069 72),Z5996,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6802,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,Z7084,(R u65 Z128 65)⟩,⟨Z930,(R Z4649 u106 106),Z930,Z930⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z317,Z3651,(R Z7407 u80 80),Z317⟩,⟨(R u93 Z1083 93),(R (R Z4975 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z517,Z4075,Z7531,Z517⟩,⟨(R u93 Z1281 93),Z5110,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1869 u108 108),(R (R Z5757 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2805 63),Z6674,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4300 u56 56) u120 120),Z7756,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1395,Z5263,Z1395,Z1395⟩,⟨(R u44 Z2152 44),Z6032,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3314 u120 120) u127 127),(R Z6877 u64 64),(R u65 Z30 65)⟩,⟨Z722,Z4451,(R Z7836 u64 64),Z722⟩,⟨Z1419,Z5316,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z6106,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z182,Z3527,Z7159,Z182⟩,⟨Z986,(R (R Z4716 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1528 93),Z5476,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6326 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z392 72),Z3759,(R Z7449 u80 80),(R u72 Z392 72)⟩,⟨(R u88 Z1137 88),(R (R Z5008 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1765,(R (R Z5639 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z550,Z4142,Z7562,Z550⟩,⟨Z1335,Z5148,Z1335,Z1335⟩,⟨Z1960,(R Z5838 u106 106),Z1960,Z1960⟩,⟨(R u60 Z2947 60),Z6727,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z6940 u80 80),(R u65 Z63 65)⟩,⟨Z783,Z4531,Z783,Z783⟩,⟨Z1440,Z5358,Z1440,Z1440⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6156,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z255,Z3575,Z7253,Z255⟩,⟨(R Z1014 u24 24),Z4927,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6362,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3854,(R Z7477 u80 80),Z459⟩,⟨(R u88 Z1175 88),(R (R Z5052 u56 56) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1825,(R Z5688 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6572,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4190,Z7628,(R u44 Z569 44)⟩,⟨Z1355,Z5196,Z1355,Z1355⟩,⟨(R u39 Z1993 39),Z5966,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6783 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,Z7032,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4575 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z5385,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3620,Z7362,(R u72 Z286 72)⟩,⟨(R u88 Z1032 88),Z4954,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5566 u106 106),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z496,Z3884,Z7498,Z496⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5091,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1848,Z5723,Z1848,Z1848⟩,⟨Z2778,Z6624,Z2778,Z2778⟩⟩,⟨⟨Z594,Z4234,(R Z7731 u64 64),Z594⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u60 Z3056 60),Z6809,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z141,Z3471,Z7089,Z141⟩,⟨Z934,(R Z4655 u106 106),Z934,Z934⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3680,(R Z7415 u80 80),(R Z321 u8 8)⟩,⟨Z1102,Z4981,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6444,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z524,(R Z4095 u106 106),Z7536,Z524⟩,⟨(R u93 Z1293 93),Z5118,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1917 109),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6681,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4354 u56 56) u120 120),Z7764,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1403,(R (R Z5273 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u44 Z2191 44),Z6052,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3183 u61 61),Z6844,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34997 ok34997)
