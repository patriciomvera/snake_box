import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 3691372583) (lf 100067235512366) (lf 3691372583) (lf 3691372583)) (node (lf 117111747289221) (lf 1130538759688732742) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 9445804913718660546598) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 7527136352371890192400) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943849737030778894) (lf 139650191573046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 96766553096206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 1153052355081388120) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879456909) (lf 86871887822876) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 1130500273023090702) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653250196) (lf 114359276273686) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70927023611969)) (node (node (lf 118209782210711) (lf 112160789856286) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 747687708499165220) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 15972810808) (lf 6241755165) (lf 6241755165)) (lf 3350935))) (node (node (node (lf 1155205) (lf 7526956208386795044880) (lf 1155205) (lf 1155205)) (node (lf 3825606693) (lf 117659421818926) (lf 3825606693) (lf 3825606693)) (node (lf 126458200121478) (lf 78074720927756) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 1107982273275953200) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 1179664) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 139650862661696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 792711605648752654) (lf 1712209) (lf 1712209)) (lf 69826975031351)) (node (node (lf 15944596496389) (lf 98966515908636) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 137998641856532) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 82469278122006) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 1261056277933662230) (lf 9371729710346070769708) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 4362592287) (lf 1130511269750145062) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 129755660517446) (lf 778271) (lf 778271)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 6641539514444890226704) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 105565196386356) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 129751768203276) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1153035862406725688) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3154255887) (lf 6715398552731947221016) (lf 3154255887) (lf 3154255887)) (node (lf 97318524526737) (lf 117661971955796) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329734856) (lf 82473304375316) (lf 123159329734856) (lf 123159329734856)) (lf 140204310323415)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 137998776336406) (lf 3825655833) (lf 3825655833)) (node (lf 48933972287513) (lf 129753378816036) (lf 48933972287513) (lf 48933972287513)) (lf 3391773)) (node (node (lf 103914386137229) (lf 9371765739143089799212) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 138000521166896) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976316444752) (lf 16509747288) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3211609))) (node (node (node (lf 13490135173) (lf 7379481334988652527632) (lf 13490135173) (lf 13490135173)) (node (lf 8707709976289488486564) (lf 7527136373262611120182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 936825694213242892) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233580) (lf 8781587036667273412678) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 1130494775330652172) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 7674638249566820237332) (lf 64327403610181) (lf 64327403610181)) (lf 2056435)) (node (node (lf 47832447049751) (lf 7084360459103108497438) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 13288824902) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 11811618864) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 999903581552459926) (lf 116559775957036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 1130512371275055172) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 891802890870915108) (lf 1990887) (lf 1990887)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 105564793733166) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276696404100) (lf 1130534362313244752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 1044931877552980016) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932933) (lf 9371810759746200797200) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318524477583) (lf 7822338327135587500096) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747527) (lf 114358739402766) (lf 7449747527) (lf 7449747527)) (lf 16577880243)) (node (node (lf 936845489248256140) (lf 7822194192156302082076) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772796967) (lf 1130512367651176462) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 134150485868566) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441)) (node (node (lf 7896026205551489900690) (lf 117658348077086) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 882795697320525860) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 108864805060676) (lf 14832804045) (lf 14832804045)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 9371630615761105649680) (lf 10000375941) (lf 10000375941)) (node (lf 1333096279248781348) (lf 139649654702126) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 57729259987013) (lf 7674512144379207122956) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 891820483057057848) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 882783598196326414) (lf 6510223433) (lf 6510223433)) (lf 17114783987)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 1130531059751780372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 8560181045397803286550) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453)) (node (node (lf 237595) (lf 7527082324569524437036) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 1130517866820010022) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 140750776959046) (lf 15101321375) (lf 15101321375)) (lf 3359055))) (node (node (node (lf 1630343) (lf 7822131135164449013776) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 7896107282434980642868) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 738667308461096972) (lf 15638077641) (lf 15638077641)) (node (lf 15906726059) (lf 134148203937848) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 6715425574329711493144) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457409680) (lf 139652204838996) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159329702032) (lf 107762072190996) (lf 123159329702032) (lf 123159329702032)) (lf 17249001717)) (node (node (lf 117110136348821) (lf 139648446742556) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 11007123492) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438467608) (lf 140748495257636) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522845)) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862534705) (lf 1130537658700693552) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709958095056) (lf 135255500439656) (lf 123709958095056) (lf 123709958095056)) (lf 3359067))) (node (node (node (lf 109960827551876) (lf 95667175669776) (lf 109960827551876) (lf 109960827551876)) (node (lf 8707709976289488437388) (lf 105565330604086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 81373390077966) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1071965570348023878) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 7896161310237346398232) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 1130512367516958732) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 891794094777892884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457138711704186634616894)) (node (node (lf 118207768879251) (lf 7084369466302363254814) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1269848) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 11811881008) (lf 1728715) (lf 1728715)) (lf 3522863)) (node (node (lf 3557138469) (lf 117659287601196) (lf 3557138469) (lf 3557138469)) (node (lf 46734412161093) (lf 1130531062973005892) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 8560172045895129923620) (lf 7315726437) (lf 7315726437)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 126456052375686) (lf 9371846805035894243374) (lf 126456052375686) (lf 126456052375686)) (node (lf 12027736550504451858438) (lf 138004547862616) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892455) (lf 8560172052492199690288) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 112159850332176) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 7896161332227578953792) (lf 131403519221903) (lf 131403519221903)) (node (lf 5033746447) (lf 130851414065166) (lf 5033746447) (lf 5033746447)) (lf 16443662549)) (node (node (lf 12013707411) (lf 9371720694350722990108) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 1130533258372415502) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 738672806019235862) (lf 65426781003799) (lf 65426781003799)) (lf 3219847)) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 137999715860516) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 129755526299716) (lf 6510338135) (lf 6510338135)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 6641530507245635469328) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 7822239241346715402292) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 90169349013516) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1098986069003108408) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 7822131139562495524888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477615) (lf 139651399532616) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 8560181040999756775438) (lf 44535388905489) (lf 44535388905489)) (lf 17114783959)) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 10403102742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 91270471270436) (lf 53332287348821) (lf 53332287348821)) (lf 3457297)) (node (node (lf 1269907) (lf 98967589650476) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1130533259983028262) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621446814) (lf 130855843250256) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 7084324422609508073488) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 7674638245168773726220) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 98966247473176) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 1835104) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 129752305074196) (lf 14430150867) (lf 14430150867)) (lf 140753999134952)) (node (node (lf 7822230220957885309074) (lf 94568603549726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1007677) (lf 11811553307) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 108862791794726) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 10551960965571011592206) (lf 7896107278036934131756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601584) (lf 138002668585016) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 876645) (lf 140753327095916) (lf 876645) (lf 876645)) (lf 3539291))) (node (node (node (lf 1006739467) (lf 98965710602256) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 9371864823832450269238) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 6493929531958414721038) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1044949469739286608) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023082331250702) (lf 117657945423896) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 99517816152213) (lf 1130531059214909452) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 7674728321559367811092) (lf 134705007206597) (lf 134705007206597)) (lf 141304358887647)) (node (node (lf 100615582834823) (lf 9371765731446508404766) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 15838961772) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 135251742343216) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 125906229502117) (lf 7084360467899201519662) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266820) (lf 1130537660042870852) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852630117) (lf 792724799788285990) (lf 7852630117) (lf 7852630117)) (lf 3244397)))) (node (node (node (node (lf 4630618117) (lf 5829855753602429288464) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 7896161322331974303790) (lf 7046750245) (lf 7046750245)) (node (lf 126458200129735) (lf 1130534363923857512) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274535) (lf 9076689893756261417008) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 116557896908816) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423588385046542) (lf 747675607227482126) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16443416757)) (node (node (lf 14161436819) (lf 95667980976156) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 16845537300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 792716001547780118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 48932092846101) (lf 7527055302971760164908) (lf 48932092846101) (lf 48932092846101)) (node (lf 864795044384964764) (lf 1130537657895387172) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 778327) (lf 140750642741316) (lf 778327) (lf 778327)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 108861046964236) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1098987168514752568) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 7822194189957278826520) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 1671244) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 1044913185855569934) (lf 123709085556937) (lf 123709085556937)) (lf 16577650871)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 1130500273559961622) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 108862657576996) (lf 53332287348761) (lf 53332287348761)) (lf 3162391)) (node (node (lf 10478164980977407000588) (lf 7822239236948668891180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 138000520904752) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 15570108504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599))) (node (node (node (lf 13490069639) (lf 9371720687753653223440) (lf 13490069639) (lf 13490069639)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 76971719983116) (lf 1679437) (lf 1679437)) (node (lf 1639370194458083372) (lf 1044942872669519940) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 783705509597364358) (lf 7527136356769936703512) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 10403020812) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 140747421515796) (lf 14430134419) (lf 14430134419)) (lf 17181884648)) (node (node (lf 1237015) (lf 7379481342685233922078) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 1269816) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 129753513033766) (lf 1810643) (lf 1810643)) (lf 3326245)) (node (node (lf 105014031999119) (lf 112161729380396) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728433) (lf 138004682096696) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 140753998184566) (lf 1892581) (lf 1892581)) (lf 3440993))) (node (node (node (lf 11476787339) (lf 7527091316375616405520) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 9371900852629469298742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 675618015336906766) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1153035862406791248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 139648178307096) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 1130485979371716622) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 96767089967126) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445881521099733975230)) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 16510050422) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 13959299128) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 125355869642884) (lf 7084369475098456277038) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713432342661) (lf 1130531063107223622) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 91265371144230) (lf 6778560549) (lf 6778560549)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 9371765740242601426990) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964864197) (lf 138002668650576) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443613413) (lf 882802288551723056) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 7822284257551779889168) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 9529917454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 14026940557) (lf 6641602571436743295004) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 137998239203342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 10067050518) (lf 1761367) (lf 1761367)) (lf 17249067233)) (node (node (lf 118209782145159) (lf 116558836432926) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 1130500274499485732) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 16375513144) (lf 15101305045) (lf 15101305045)) (lf 3375425))) (node (node (node (lf 1220741) (lf 7822104113566684741648) (lf 1220741) (lf 1220741)) (node (lf 7046832165) (lf 9371909855430677545006) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 5534689831825006821388) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 8707908134668730171440) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 139647641436176) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 139650862661696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 9445525677347623534606) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386258998)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 1130512368053829652) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1044917583901818902) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 1261056277933662228) (lf 6715425585324827770924) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 8523358271) (lf 891803996086911014) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 130855172161606) (lf 8523603999) (lf 8523603999)) (lf 3342663))) (node (node (node (lf 1171591) (lf 6715326490739862650896) (lf 1171591) (lf 1171591)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 130851279847436) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 127550328864824) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154370575) (lf 7822203197156533583896) (lf 3154370575) (lf 3154370575)) (node (lf 106114751783057) (lf 9371909876321398472788) (lf 106114751783057) (lf 106114751783057)) (node (lf 1008921229187940496) (lf 6493929535256949604372) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204310323383)) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 1130531059885998102) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 130852890460196) (lf 53332287234073) (lf 53332287234073)) (lf 3440925)) (node (node (lf 846763051944411276) (lf 7822284272944942678060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325151) (lf 1130531061630828592) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 17180917848) (lf 141302345490641) (lf 141302345490641)) (lf 3277145))) (node (node (node (lf 13490135185) (lf 7527055287578597376016) (lf 13490135185) (lf 13490135185)) (node (lf 8707655931444491223180) (lf 7822284278442500816950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 9445669791436188024844) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 9076734941847163109446) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 7822338305145354944536) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 1130500272888872972) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972254741) (lf 792714904183635988) (lf 48933972254741) (lf 48933972254741)) (lf 2056427)) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 16845946950) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 107763951239216) (lf 1827019) (lf 1827019)) (lf 3408175)) (node (node (lf 999903581552459918) (lf 116559775957036) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922736) (lf 1130517868833275972) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 90165859516452) (lf 1990891) (lf 1990891)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 105564793733166) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026937276964839556) (lf 1130538760359821392) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547813) (lf 7305793455477668479024) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 7822320286348798918672) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 112163071557696) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436399631) (lf 9530179598) (lf 5436399631) (lf 5436399631)) (lf 16309182643)) (node (node (lf 1204243) (lf 7895981168451274506268) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1130517865209397262) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 135249997512726) (lf 65426915254295) (lf 65426915254295)) (lf 141304291655872)) (node (node (lf 7896026202252887867526) (lf 9371909846634584522782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 1130511269615927332) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 114362363281476) (lf 14832803997) (lf 14832803997)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 5829873768000938803216) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 82472767504396) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 936856480001851448) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 85772107743256) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 117661166649416) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 8560172033800502018062) (lf 5436416017) (lf 5436416017)) (lf 16577880279)) (node (node (lf 83418980840614172431630340) (lf 9371765730346996776988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855784546461073558) (lf 1130533258775068692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108003719927611542) (lf 936831191771381782) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535)) (node (node (lf 253979) (lf 7822230229749414133804) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 137999850078246) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 13959364688) (lf 17114587351) (lf 17114587351)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577771) (lf 109963242962996) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747652) (lf 8560027917512914272268) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 135247849783352) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 7084360455804573614104) (lf 87420906365063) (lf 87420906365063)) (node (lf 864788446912544912) (lf 1753174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 108861583835156) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577896681)) (node (node (lf 117110136283269) (lf 139648446742556) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 16845668388) (lf 516157) (lf 516157)) (node (lf 12691792317210304249880) (lf 96768163708966) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 9371810775139363586092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 1130538758212337712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 140753058660456) (lf 140752589668572) (lf 140752589668572)) (lf 3391835))) (node (node (node (lf 109961364422788) (lf 6715425569931664982032) (lf 109961364422788) (lf 109961364422788)) (node (lf 1433647) (lf 9371810780636921724982) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 666610813934665742) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 8781695123058330501190) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225005488064806924) (lf 116558433779736) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864341) (lf 85221547114508) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 936830091722686484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 115457138711704186097745982)) (node (node (lf 87421443301511) (lf 7527091324072197799966) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 2056280) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 127555160834096) (lf 2056403) (lf 2056403)) (lf 3277107)) (node (node (lf 6778429477) (lf 1409068) (lf 6778429477) (lf 6778429477)) (node (lf 11953940565911115726917) (lf 1130533261996294212) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852597349) (lf 8560181053094384680996) (lf 7852597349) (lf 7852597349)) (lf 3260777)))) (node (node (node (node (lf 80273610948740) (lf 3506559) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 7822338317239982850094) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 138004682096728) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 7674737344151785357360) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 112159850332176) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 116561118134336) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698319) (lf 135249460641806) (lf 7449698319) (lf 7449698319)) (lf 16443662517)) (node (node (lf 14161191059) (lf 7084333436405832597532) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1130534357884059662) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 8560027923010472411158) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 31337759301653) (lf 6641611587432091074604) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 1044925283906158628) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 130855037943876) (lf 794719) (lf 794719)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 6715317483540607893520) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 7896026217641687826484) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 96766418878476) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 936857579513495608) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 86871619387416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 116561923440716) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 9076689875064563744782) (lf 53331750395921) (lf 53331750395921)) (lf 17114783927)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 16845553686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106603593) (lf 96768029491236) (lf 48934106603593) (lf 48934106603593)) (lf 3490065)) (node (node (lf 1269899) (lf 9371756731943835041836) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1130534359494672422) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 134154378182736) (lf 1843297) (lf 1843297)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 7527046280379342618640) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 112162266251316) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 8560081960708442816524) (lf 13758980235) (lf 13758980235)) (node (lf 1639370194860933196) (lf 9002902928456405270596) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 96217938911367) (lf 98966247473176) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 2080894) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 130851816718356) (lf 16309199059) (lf 16309199059)) (lf 140753999134952)) (node (node (lf 7822230218758660702340) (lf 9371720695450234617886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516147) (lf 11812429872) (lf 516147) (lf 516147)) (node (lf 778267) (lf 114360350015526) (lf 778267) (lf 778267)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 109962706092076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 16845045816) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942181) (lf 135255903092846) (lf 942181) (lf 942181)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 98965710602256) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 7896161326730020814902) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 675618013189423118) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1062963868517204048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023082331250700) (lf 117657945423896) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 134702322573477) (lf 1130533258238197772) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 8707800032884510294036) (lf 121510330671253) (lf 121510330671253)) (lf 141304358887615)) (node (node (lf 118207768879239) (lf 7527136360068471586846) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 15973179502) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 140749300564016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 125906229436549) (lf 7822230230848925761582) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702276) (lf 1130517868967493702) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315693637) (lf 9445525690541763067942) (lf 7315693637) (lf 7315693637)) (lf 3309933)))) (node (node (node (node (lf 2483200005) (lf 6420151563962208682000) (lf 2483200005) (lf 2483200005)) (node (lf 3825606695) (lf 116559910174766) (lf 3825606695) (lf 3825606695)) (node (lf 117661167575174) (lf 1130537662458789992) (lf 117661167575174) (lf 117661167575174)) (node (lf 7986864231) (lf 936845485422542896) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 9371900831738748370960) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458745999) (lf 117660629778496) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879407054862) (lf 9445480641351349747726) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 134705544077493)) (node (node (lf 7748434236364146507923) (lf 6715425576528734748700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1130493676355878932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 7305703369191469744150) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)) (node (node (lf 1261038683667218452) (lf 7822203208151649861676) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564735) (lf 1130538757407031332) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 114362497499206) (lf 8523604055) (lf 8523604055)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 9371648630159615164432) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 114358605185036) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 114355115524152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 94568200896536) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 139651667968076) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 1071934784022446094) (lf 114912724066449) (lf 114912724066449)) (lf 140204310421719)) (node (node (lf 99516339658901) (lf 112160655638556) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 137998776074262) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 114360215797796) (lf 48934106505241) (lf 48934106505241)) (lf 3326231)) (node (node (lf 10478164998020038606868) (lf 7896026213243641315372) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 1130511270421233712) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976450695256) (lf 15838576728) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3473751))) (node (node (node (lf 13490135175) (lf 6641611572038928285712) (lf 13490135175) (lf 13490135175)) (node (lf 130304812884133) (lf 1474612) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1044912086343680012) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1062957271447437380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206245908618) (lf 105563317338136) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308936883) (lf 738675560435449868) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 6494001592850987663380) (lf 16309182611) (lf 16309182611)) (lf 17181868264)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 2056248) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 130853024677926) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 122606218043535) (lf 112161729380396) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304816) (lf 138005084799032) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 7305658340891777351716) (lf 1925349) (lf 1925349)) (lf 3473761))) (node (node (node (lf 13624270987) (lf 7822239221555506102288) (lf 13624270987) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 117659958689846) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 9076473702282449567758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663150) (lf 8781695128555888640080) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11879456911) (lf 139648178307096) (lf 11879456911) (lf 11879456911)) (node (lf 846776247694688404) (lf 16845488142) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653364884) (lf 10066788374) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445881521099197104318)) (node (node (lf 118209782145171) (lf 9371810767442782191646) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 16846340214) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 720952) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 125356406513796) (lf 7822239238048180518958) (lf 125356406513796) (lf 125356406513796)) (node (lf 125908377215173) (lf 1130533262130511942) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1098969576328593446) (lf 15906709733) (lf 15906709733)) (lf 3252619))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3219847) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 7527136368864564609070) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 1044949473161969744) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676933) (lf 936845484885475376) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 105562780467216) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 109964048269376) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 107761669537806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 114910844559501) (lf 7379472334386467536924) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098981675319459988) (lf 882790748645785614) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106587207) (lf 127553416003606) (lf 48934106587207) (lf 48934106587207)) (lf 17249067201)) (node (node (lf 6715326495144419672198) (lf 9371900839435329765406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 90170355810340) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 16509747256) (lf 15101305037) (lf 15101305037)) (lf 3408193))) (node (node (node (lf 1351813) (lf 83572547584016) (lf 1351813) (lf 1351813)) (node (lf 7046897701) (lf 123156980039726) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 81373255860236) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9003056039848619868208) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 139647641436176) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 112163608428616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 78071231610894) (lf 6510223437) (lf 6510223437)) (lf 13798700558169410289718)) (node (node (lf 46731190542357) (lf 9371756723147742019612) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 137998642118676) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 7674737329858134196246) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178765)) (node (node (lf 10268893333) (lf 7084360466799689891884) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 1130512369261789222) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 134153707094086) (lf 15101321431) (lf 15101321431)) (lf 3457357))) (node (node (node (lf 1237127) (lf 7084261372214724771856) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 9371810779537410097204) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 135249326424076) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 129749620555832) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 95667712540696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751766673) (lf 1736788) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912656949392) (lf 96766955749396) (lf 114912656949392) (lf 114912656949392)) (lf 140204310192311)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 1130534358420930582) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438565960) (lf 134151425392676) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3473693)) (node (node (lf 990878240020267148) (lf 7896071249239915102252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9371810785588483047582) (lf 1130533260654116912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474257) (lf 129757942218856) (lf 141302345474257) (lf 141302345474257)) (lf 3293529))) (node (node (node (lf 83572548485252) (lf 7822203192758487072784) (lf 83572548485252) (lf 83572548485252)) (node (lf 8707709976289488486540) (lf 7896071254737473241142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 1062926485121859596) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833036972) (lf 9445669823322025230406) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 44531361898509) (lf 112160387203096) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 1130511268005314572) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8560081965106489327636) (lf 64327403610133) (lf 64327403610133)) (lf 2089087)) (node (node (lf 87421443301523) (lf 98966650126366) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 13959913552) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 108863462883376) (lf 2056415) (lf 2056415)) (lf 3457327)) (node (node (lf 8191210140077751713934) (lf 9371900847131911159852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906352) (lf 138001863344196) (lf 140750441906352) (lf 140750441906352)) (node (lf 133056612319460) (lf 1107975676205924388) (lf 133056612319460) (lf 133056612319460)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 126456052433063) (lf 9371810776238875213870) (lf 126456052433063) (lf 126456052433063)) (node (lf 1630279) (lf 127553751547992) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7674728336952530599984) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 109960827043856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 112163071557696) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747471) (lf 127552879132686) (lf 7449747471) (lf 7449747471)) (lf 9224480056519836713138)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 137998239465486) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 140747555733526) (lf 65426781003847) (lf 65426781003847)) (lf 3162371)) (node (node (lf 7896026205551489900678) (lf 1294366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 891802896575283236) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 13154058308) (lf 14832738461) (lf 14832738461)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 6346382602065745772560) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 7084369478396991160372) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 675616913677795340) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 107758045659192) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 6641539518842936737816) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 1638472) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 7674737325460087685134) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 86321931657363) (lf 7822284264148849655836) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 1130534358286712852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553853078) (lf 9076734915458884042774) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375377)) (node (node (lf 1286299) (lf 7896017206044386557996) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 1044926383417786406) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 127557308317776) (lf 14967038111) (lf 14967038111)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 109963242962996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 6494001588452941152268) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 140746079010872) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 7379508360984463310872) (lf 96216999387271) (lf 96216999387271)) (node (lf 105564995960976) (lf 139652339056726) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728595) (lf 114359142055956) (lf 1728595) (lf 1728595)) (lf 17249001705)) (node (node (lf 6641530511650192507012) (lf 7084324430306089467934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499763) (lf 11141341222) (lf 499763) (lf 499763)) (node (lf 778333) (lf 11140530214) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 138001863180344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668560) (lf 130857722298476) (lf 140752589668560) (lf 140752589668560)) (lf 3473755))) (node (node (node (lf 109961364504710) (lf 7084360451406527102992) (lf 109961364504710) (lf 109961364504710)) (node (lf 26941189316623) (lf 109963377180726) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 666610816082149390) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 9003056051943247773766) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1225023080250851340) (lf 116558433779736) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 137998105247756) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 81369766494228) (lf 134704470319301) (lf 134704470319301)) (lf 115457101795695841518534718)) (node (node (lf 100615985504407) (lf 7822239229252087496734) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 15570526312) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 129754184122416) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 10773348927599370608644) (lf 139649520484396) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953868503918762827780) (lf 1071964473856475204) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7047258181) (lf 1044925280483475492) (lf 7047258181) (lf 7047258181)) (lf 3309929)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 112161863598126) (lf 3288653861) (lf 3288653861)) (node (lf 118210990497927) (lf 138005219033176) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 891809489148756016) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 9371864802941729341456) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449665551) (lf 140747018862606) (lf 7449665551) (lf 7449665551)) (lf 16443547861)) (node (node (lf 12013723795) (lf 7895990175650529263644) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1130538755930636302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 747680005273993238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3285391)) (node (node (lf 48929945346069) (lf 6715398563727063498796) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 1130531060825522212) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 134153572876356) (lf 8523620447) (lf 8523620447)) (lf 3227973))) (node (node (node (lf 1105927) (lf 7822122127965194256400) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 9395699724) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 108857557303352) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 6641602569237720039448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 116561923440716) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 936826793724870670) (lf 53331750363153) (lf 53331750363153)) (lf 16577781975)) (node (node (lf 117108525670547) (lf 9371810766343270563868) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1130493676490096662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 11006312484) (lf 48934106603545) (lf 48934106603545)) (lf 3522833)) (node (node (lf 1286173) (lf 7084369473998944649260) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1130537658029604902) (lf 12953575583) (lf 12953575583)) (node (lf 70925010280529) (lf 135253889826896) (lf 70925010280529) (lf 70925010280529)) (lf 3539285))) (node (node (node (lf 13356032135) (lf 94567664025616) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511117) (lf 116560312827956) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 882782497342423052) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 936856480538820676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6420178585566483398790) (lf 7084369463003828371480) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11289920813158069854226) (lf 698136016963354636) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295916691) (lf 134150351650836) (lf 14295916691) (lf 14295916691)) (lf 17181884660)) (node (node (lf 7822230220957683957892) (lf 6715398556030482104350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516139) (lf 11812167728) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 11140792358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 9371846803936382615596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 138004279394360) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942183) (lf 140753461313646) (lf 942183) (lf 942183)) (lf 3375457))) (node (node (node (lf 11476770955) (lf 9371756716550672252944) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7305586271203111387150) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663206) (lf 1071971067906162768) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9731956877) (lf 123155503644696) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1071941932861472780) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 90170020102166) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099734106334)) (node (node (lf 118209782161559) (lf 7896071241543333707806) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 16846274670) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 13153894456) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 98967590576260) (lf 98967723868206) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747322053) (lf 138001997561926) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 882796790993584166) (lf 7852564549) (lf 7852564549)) (lf 3342701)))) (node (node (node (node (lf 4630683653) (lf 6641512492847125954576) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 9371900848231422787630) (lf 7046832167) (lf 7046832167)) (node (lf 126457260597382) (lf 1130538761970434152) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798663) (lf 8560226095687728234544) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 117657408552976) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 123158187999296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407022094) (lf 7305703364793423233038) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 7379508363183486566428) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1130494775867523092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 792716003695263766) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 1261056275853262868) (lf 95669054717996) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362592311) (lf 137999849816102) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 13288276038) (lf 6376054815) (lf 6376054815)) (lf 3211591))) (node (node (node (lf 2617434119) (lf 6346391609265000529936) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 9395961868) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1044949469739221048) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 94568200896536) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 139651667968076) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 1107963581578280974) (lf 123709085556881) (lf 123709085556881)) (lf 140204310421687)) (node (node (lf 117108525703317) (lf 112160655638556) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 1130511268676403222) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 11006574628) (lf 53332287332425) (lf 53332287332425)) (lf 3424537)) (node (node (lf 10478164998020038606860) (lf 100067101294636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 1130512369932877872) (lf 17114325175) (lf 17114325175)) (node (lf 12987084341976450695248) (lf 15972810840) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490135))) (node (node (node (lf 10268844165) (lf 6715398548333900709904) (lf 10268844165) (lf 10268844165)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 1062926485121597452) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1107993268392230980) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908614) (lf 105563317338136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388627) (lf 1130493675819008012) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 7305658332095684329492) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1040507)) (node (node (lf 47830836387863) (lf 95668115193886) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558540946620442) (lf 13154607172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 135251071254566) (lf 2056413) (lf 2056413)) (lf 3457321)) (node (node (lf 855771350710796430) (lf 9371864818334892130348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151792) (lf 138005219033144) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 747687704002871332) (lf 1990885) (lf 1990885)) (lf 3490145))) (node (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 117659958689846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 90169483231246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630382) (lf 9445840965605423759440) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14026940559) (lf 7084261378811794538524) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675319574692) (lf 738675560569667598) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098995421161226388) (lf 107762206408726) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9408965512754617893054)) (node (node (lf 100615985488007) (lf 7822338308443889827870) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 17181139072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 15570108472) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 1026919682631049348) (lf 7896026214343152943150) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 1130534361642156102) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 8560181054193896308774) (lf 16443580645) (lf 16443580645)) (lf 3309943))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 7822284274044454305838) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 1130531063778312272) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676901) (lf 96762929283120) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 105562780467216) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 109964048269376) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436432455) (lf 108861181181966) (lf 5436432455) (lf 5436432455)) (lf 16577880275)) (node (node (lf 14027202705) (lf 7527046286976412385308) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1130511268139532302) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 130851950936086) (lf 65426915254343) (lf 65426915254343)) (lf 141304358772929)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 137999715598372) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 17180917816) (lf 15101304989) (lf 15101304989)) (lf 3440961))) (node (node (node (lf 1613957) (lf 83572547584016) (lf 1613957) (lf 1613957)) (node (lf 7046897713) (lf 1425454) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964805) (lf 7231790286609372577804) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9445804919216218685488) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 7379400274593406222360) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 116561655005256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 7305793436785970806798) (lf 5436448785) (lf 5436448785)) (lf 13798732086115580952630)) (node (node (lf 46732801155093) (lf 7084369465202851627036) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1044920335634071572) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 891795195497594902) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244301)) (node (node (lf 10268885140) (lf 7379508371979579588652) (lf 10268885140) (lf 10268885140)) (node (lf 4228309023) (lf 936839992360697894) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 135253218738246) (lf 17114603743) (lf 17114603743)) (lf 3539277))) (node (node (node (lf 1368199) (lf 7379409277394614468624) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 7822320306140008218676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 140746884644876) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 130849266401336) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 95667712540696) (lf 87420906365067) (lf 87420906365067)) (node (lf 105564995961004) (lf 139652204838996) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734800) (lf 9932570644) (lf 123159329734800) (lf 123159329734800)) (lf 9372058511608756486326)) (node (node (lf 117108525670533) (lf 1277980) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 1130537656955863062) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 135250937036836) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3490077)) (node (node (lf 990895282651873428) (lf 105564659515436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1130534360165761072) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 130857453863016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342681))) (node (node (node (lf 900803498022584452) (lf 95667175669776) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 5534689832924518449166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307430383788) (lf 1044943972181147718) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 44533509398543) (lf 112160387203096) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 891797947766325260) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 882786895388934164) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186634747998)) (node (node (lf 100615582834835) (lf 9371756724247253647390) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 16846028880) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 114361021104176) (lf 1826971) (lf 1826971)) (lf 3506479)) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1153011673150717988) (lf 1876069) (lf 1876069)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 126455515504774) (lf 109962840309806) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839069255) (lf 138004279394392) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 882802289893998640) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720907) (lf 109960827043856) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458762415) (lf 9371864829330008408128) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449698375) (lf 129751902421006) (lf 7449698375) (lf 7449698375)) (lf 2007157)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 1130531059349127182) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 6125057705276382412822) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 139648580960286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 1130512369127571492) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 127556503011396) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 6420169578360718196752) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 7379517383576880857140) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 675616915825278988) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1062957271447273528) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 7526983234382605828120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 139651399532616) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 891790797451083790) (lf 53331750395977) (lf 53331750395977)) (lf 17114783975)) (node (node (lf 99516071190675) (lf 7896071240443822080028) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 1130537656821645332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 9076843001849941131286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408145)) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 1130531060959739942) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 129756331606096) (lf 17114587295) (lf 17114587295)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 6420241635954756255760) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 7896125296833490157620) (lf 103915728511141) (lf 103915728511141)) (node (lf 630859) (lf 792710503989641228) (lf 630859) (lf 630859)) (node (lf 9224444023324234301610) (lf 891820484265033796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938927759) (lf 7896017195049270280216) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995944592) (lf 139652339056726) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 9932832788) (lf 5839167571) (lf 5839167571)) (lf 17248985321)) (node (node (lf 7822122132367603810436) (lf 94568603549726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499755) (lf 16845684774) (lf 499755) (lf 499755)) (node (lf 761939) (lf 107763280150566) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 7822320301741961707564) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601592) (lf 138001997414456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589652176) (lf 135255768875116) (lf 140752589652176) (lf 140752589652176)) (lf 3490139))) (node (node (node (lf 109961364504708) (lf 7822230214356251344912) (lf 109961364504708) (lf 109961364504708)) (node (lf 61026184060967) (lf 112162400469046) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 82472901722126) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 9076843028238220197958) (lf 8523735087) (lf 8523735087))) (node (node (lf 10035389090457605750796) (lf 9371900836136794882072) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 1044920335097200652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1044916484390191124) (lf 117112149942421) (lf 117112149942421)) (lf 141304358953199)) (node (node (lf 118208171548823) (lf 100066161770526) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 16846225512) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 130853695766576) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755716) (lf 1130534361507938372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258149) (lf 7231916401692590342182) (lf 7047258149) (lf 7047258149)) (lf 3195245)))) (node (node (node (node (lf 2483134469) (lf 5756068777307456864272) (lf 2483134469) (lf 2483134469)) (node (lf 3825524773) (lf 112161863598126) (lf 3825524773) (lf 3825524773)) (node (lf 127008023044231) (lf 1130533264412213352) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 8560181059691454447664) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 116557896908816) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 9371900858127027437632) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879407054918) (lf 738668407972724750) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16443547829)) (node (node (lf 14161207443) (lf 95667980976156) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 10403086356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 8560036930209727168534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293443)) (node (node (lf 48932092846103) (lf 7084333445201925619756) (lf 48932092846103) (lf 48932092846103)) (node (lf 12684992669) (lf 1130533259848810532) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 135253084520516) (lf 6510338079) (lf 6510338079)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (node (lf 1053937981860438154) (lf 100067638165556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333810761) (lf 107761535320076) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 1044943972181000248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 6715389545532692463640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 9371900864724097204300) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632368042000) (lf 8560226076996030562318) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 7822320292945868685340) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1130494776001740822) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 107763145932836) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 10478020865789331144716) (lf 7527091331768779194412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 1130538757541249062) (lf 17114341567) (lf 17114341567)) (node (lf 106390194929471084095537232) (lf 140751448047696) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359063))) (node (node (node (lf 10268844167) (lf 94567664025616) (lf 10268844167) (lf 10268844167)) (node (lf 130304812916909) (lf 117659824472116) (lf 130304812916909) (lf 130304812916909)) (node (lf 128656552321162) (lf 936825693676175372) (lf 128656552321162) (lf 128656552321162)) (node (lf 1639370194860736556) (lf 8781587035567761784900) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 711647915559436422) (lf 100065759117336) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282405043) (lf 1130484879725854732) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 135249863294996) (lf 16309215443) (lf 16309215443)) (lf 16510779624)) (node (node (lf 7822230220957885309060) (lf 7084333437505344225310) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516123) (lf 16845766704) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 7822338316140471222316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744817) (lf 138004547862584) (lf 141300197744817) (lf 141300197744817)) (node (lf 1594336947366314084) (lf 135256305746036) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408225))) (node (node (node (lf 13624254603) (lf 7084369458605781860368) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 116560447045686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 7674521152677973508110) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983726) (lf 1107999865461997648) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316511015053) (lf 1245208) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460757) (lf 1130537656284774412) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 91269531746326) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445881521099734106302)) (node (node (lf 100615985488019) (lf 105563719991326) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 16846323828) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 13288128568) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 125356406571173) (lf 98967723868206) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 1044943975603830854) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 891803990382542886) (lf 7852564517) (lf 7852564517)) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 7379382255796850196496) (lf 4630814725) (lf 4630814725)) (node (lf 7046897703) (lf 117659421818926) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575462789254) (lf 1130534364192292972) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 1044931877553242160) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 123154966773776) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 1572928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879004368910) (lf 7674638246268285353998) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 2023543)) (node (node (lf 15944596496403) (lf 7896017197248293535772) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 1130500273425743892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 9076590800270807924758) (lf 135804116164759) (lf 135804116164759)) (lf 3514795)) (node (node (lf 10330573028832560988180) (lf 95669054717996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 882796796832153638) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 127556637229126) (lf 1040479) (lf 1040479)) (lf 3260743))) (node (node (node (lf 4764917767) (lf 6420178585559972954128) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 7896071253637961613364) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399367) (lf 127552744914956) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 1062963868517138488) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080514063) (lf 9371720692151699734552) (lf 2080514063) (lf 2080514063)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 9445804900524521013262) (lf 123709085524113) (lf 123709085524113)) (lf 135805995245751)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 1130512368188047382) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 127554355527716) (lf 53332287332377) (lf 53332287332377)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 100067101294636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1130517867491098672) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450662480) (lf 16375513176) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3539287))) (node (node (node (lf 13490069637) (lf 7084333429808762830864) (lf 13490069637) (lf 13490069637)) (node (lf 6936768500368374268044) (lf 139650057355316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 882782498684698636) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233612) (lf 936857580050448454) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 783713206178758790) (lf 7822320290746845429784) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 747682759690207244) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 792714902036152340) (lf 1744981) (lf 1744981)) (lf 2089211)) (node (node (lf 47832447000599) (lf 9371729702649489375262) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 16845930564) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 140748629475366) (lf 1810587) (lf 1810587)) (lf 3391789)) (node (node (lf 999886538786652302) (lf 7896161321232462676012) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 891820488761327684) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 792723698129174564) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 1490998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 91268994875406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896947) (lf 1071984262045827160) (lf 7986896947) (lf 7986896947))) (node (node (lf 114910844559503) (lf 86871887822876) (lf 114910844559503) (lf 114910844559503)) (node (lf 1098981675319574676) (lf 1130494775464869902) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002017000365523092) (lf 108861718052886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105473)) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 17181925504) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 15838576696) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1130537660177088582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1044926379995103270) (lf 15638241477) (lf 15638241477)) (lf 3342711))))))
set_option maxRecDepth 524288 in
private def p34726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152a7f5c6430ca93fa61448f4288ef11e4203446d88ee11b42b9451b8a3615ca7f3c6a90bc93f9621c86409fc7191433c46a78e661d32351c23506f9175635385d50d453f8630e850708213f7e1e18fdd8b5e07827edc7a11faf3f5c31d4fd98ac611ea7ebc7d30fd93f562fa84e107e114b621d8f7c8a5714ac2b0852c9e3b015478e4fd389a214a27e8c4e307e13f3e31883338092107a198c33106d20cca7e6c02101ea3e7a7e5c00b000e06127e4c007030d0c16027841c86030c141b083009f8f160c7e2c5a50b913be602a8ef89f8705bc2d685289f8304f42c584fa9f7f290c7dec381070626c20c6c02100ca00340594189831a003c0c44f458d663d127ddc02b03e93ee61d085971eb923561a3833906862352660ccc1199e35ec0c98d0299833ee4663819719813ee60cc819519f53ede087814c9f6b160c2e446678022025c75a46658cce176c3324fb3897216142424fb18d9213ea7d7c22b04f93eb630681fc9f5713bc2b94fa980e602ba0f1c36506be16a40f1421387760efc1094fa787720caa7d2c10f030d3aae13e86dd1d553e8e08781529f43052417f4f9f80e602ca7cec56506f9045e0d781170ae53e4e09a8f929f3718cc1094f998e1217327acc3b31eb1173e2c18585081517362e785570b991dfe40a835d0f1e1dfa7cbc3191f2b203c3bac8010ee93e4e2c583d2839306b40e44f918b5217227c7c07301613e36269868c9f1701cc06b4f898dde19d27c3c22f00251bce1d983da8cef0a3c3798676808301042084f8585ae0df27c1c031029d3e0631785e49eff08b414e4b2f97b60b9c5974f7d804e10227bdc5e50dc21a1c2b947578eae07b27bcc39f07993dde1c283ce984f005c00f8c268f37200c3cd4f759eea3ddc6ab82151a7d3dde111821d1a613dd66998d6b0432352a7b9c55f0ae211f27b8c04500cd1a0e37086829edf17b421983ee9edb19e4116837c8d071a0c2b94c21984203a40718c88984330840738c3a9ed7043c0a740b98b5e0f0c37d40b5816a002405c4f69896603ba758c3bb1d613d767ae85ba9ecf16241fa847c9ecb1b7c2d586c50df13d8e0d583a702b6074a7b0c1ab0756030c0ea4f5f8b7a3d761e88f5b8fba1f7c3c541e1835e07821f2c5a707c93d6611682bf05453d5e2bb853d0b6d0f9636f870707c70edc37d41578a321c6c3a7415182a2002c0ab406f87ca0d7c1f1406d80de001c036471180621012387c0050e221c3a7aac6df0d521be42b0868c9ea716f43758f5190121f5276bc2bf1dad3d3e3ec873d90021cf2000c0011e553d361e086fc9e9717fc2014f498c0219027a3c2530c0e07e27a2c3bd0ded13c627684f10ae53d0e314820e9e830b7c1be4f3f8d321b5a79ec627083d3cee16b832c8f8700440c347158e2a1f0c2a346fd8dbe1bf2331c2530cc53ce601980129e6f13442b944758c0a11d42054f358c1a00cc2034f338fa61e5a798c43d1e5f189c20e475982220df238cc7190eb101f60d9807c9e5b0a1c141837c9e57151c77583f09e530214043890c9e4f1fdc3e14f1380f6035a179c2f30c161a1434e47218eaa16f439087e08e973c4c3a54f258cd20a8a791c4991d5b1c743a847ad9d5a1eb2790c6450ce93c7e36f82130c5e18cc37e4f1d8c6a107278dc63304213c6608781849e2f12e42e44e8f8b0e3a3a78ac397038d3c4e40587d49e23051c09a80129e1f04c40a08012838f162c0e34f0d8b1213e2785c63108413c2631a84209de306b47784f078c6a084a782c39107c13c0e2c284b908f93c061c783de9dff134427f47278ff61c9a777c1ad1ddd1ea640587a88e6f1fdc39b47f18ff61fc277ec58508f93bee40287929df318d41084ef787de3bd63f887fb0f293bce3ea87b790161eda3dec7330fad1c7638e87ac8ebf201c3af47238e461ea424e47b98fbe1ef238dc71b0f713bc62c68eef872207223abc7970fa61d5a776c5471dd71e4c40287c09d2316347484ee98ede20043a146f78dbe1bda773c793100a1f9a772cedb1dc719143304ee18c5619d276fc22d053d292e0f48a4a9dbb17842f186749db717642ed86749db3052c20085009daf0e3c1ed434d869a0c6276ac371054d3b4e05481c89da308b41324ecf86c60a9a766c4530ae53b2e02180690012035a764c7230ee20c62759c39d1d653b1e38e873101dd1d063c28733900e1d0238fc71f0e653b1606981e2822f045c0f0476d900e1db2761c4cf0a313b0605581ef04cd3afe316805308393af616b8ebb845a0e4c1be4eb9872a04ec1e948478186211a75bc2cd04c93ad60e481c5072a054a759c2d306313ac60d7816d03c119f630484088cf719ec2ef867c81b7036c00680dc9d5f20541e6878d8e421e323b4c7210ed13aae75586ea9d5b1fe44084eab90221d963fc87648ec3202c3b04ea9821e004a753c1af03c53a9626884fa9d47010c06b4ea18f063a7e405874a9d3b204c3a9c7df0ea5202640588089d370d841964e99871a0f6a74bc39304c13a561e88e939012202c3c14e91835a02b4747c39703913a361cf838503520ab41e880830f1606f43a3c71f0e8d3a2e0d48083037a3a260778741100e1cba1eac5930b79071e0d6813d038d0f4e0d681c686970f541a583d29d0f06a42bd838503753a160d585970742074a2e0c45108f516fe2e0854d0b7d3a0e19f839d07a5) (ReplayFast.packedGroup 6 0x3cae0cc84e3003a3caa40dc81b0186206287ec60121f700940fc50f99e7a11040ba806a9e7b110479e4fe58bfe3f9287bc04b1d5143d608882e286bb09f43b2835ca1e7169c37c50f1809e40623fbc04d0fed3fee2f08ffaa1df00ac0fc50ed87ae0df286ec60d21b943ae2d68ea68d0b1a1417150b18c1a00cc85850e9841e1e0410850e7805e182c17c81faa1cb129447a50e3805a1012870c60d0066102a86fc64d046d437601984089dcf3b9c1f750db8bfe110c818503f806240fa818c02d206143663d287c8a19b17fc86650d78bf20fba868c62721a140d62fc9034a1ab114432750d385ae0cba868c43d0609433e3138640a19b10e420350cb8c6a083a864c60b03f5431e16b83b9065d43162ab8528a18717640fc50c187263b4285fc0a508fd42f60b4811aa167009402390b2a17718040fc50b98ac2172285bc69909f942d6284842b082142ce31486012163084410781fb0f0207e2857c60d03f542b61b58264a157009c2228068a15318340fc50a784a207e2852c1952147402c28487158e2a1e7a850c02503e9427e0238064a13b01242208068a13701243e340dd8512037284cc027088e01a284bc13b0ee70e542c683d2890b1dcc18c447f88fe156c2425095821e409c7d247f785321fda849c3bb065d402e01f900aa1231424688508f87620f72846c5bb21171dac3eb508985ae0bea843c633041d421611a85e4a1070e3417e50818d321a5c20544f589ea102a83fc5df0cbd01d63268075046d41f636685cca0f70ed41f050798d3213da83bc6231fc541d62848d0ea0e7152c77583eca0e30ef41be4d439a8631f2828cfe10a0e4142837c7331d0d41b61b181c89db317a431d4d439db231f40248d3b091a10843168d429fdb3fb43c7506b8c5a1082834c58309f1419e1e190658b5e3a9a831c58508f5418609b811a9edf00647b7505f804e41762ff8406a0b70b5c17e5059877e077282bc39107a541561da81dca0a7089c69950518f3e3c9c2a44cf599ea34e2827c2d9023541360238068a09718bc108801320930b7408d50478b1213e42b4847ca08b158c2e45043808e1fe23d8c7b10f2941062d481de9db33b6469d4cf59a7a142467a503f89ea19f281ec04908353cf60248f3ca07718a432050398b5e079281bc45300f92e365c68b8f0ae540d623083eea05317ec3204fd19a7e10dc69e4f6f88c23dba340c6db0d021b6276cc48b1a710bde17b84f69da718142034ec58c4619043818eda9d6b023c0094eb387763a2e2d48ea690171c2403748078c463c82401c587072a0722400c7030b991fee2c381c48ff30a2c3fbc62f041d1cde39b80048e73065439c40dd809603723f1c1ad1d691f7e1c58e8a8fbb013481447d38b123b620ddc1a90375073e0d581ce83ab06ac0ea47d18b1a3b4a0dec1a9037906fe0d481be836f06a40db41b9835206e23e7c3371d65075e0d581d683a706ac0e941d1835607423e6c3bf1d891bb636e86ec8dd31b7437446e78dba1b9a375c6dd0dd51e3e21a8fd08eef1e3c3bb47558f1e1d523a4c78f0e911cd63c787348ef71f7c3bd47cb8fbe1f7238bc7d30e2d1f163e987c48f431f4c3d047298fa61ca23d2c7f90f491d763fc875c8e631fe4398476f90021dba3b5c8070ed51c4e40387128efb202c3be477190161dc216ac7f705a91ec63fd87b08e1b200c38645d78fc6175a2aac7d10aa91f263e685548efb1f242aa477b8f9e15523b5c7cb0aa90d763be835c8e271dec1ae42d58ed60b52002c71300091c3638680048e2f1c5c0024ff7835a3fda7c6c5871f21309e3708f8c8037006c6134f618b423d8276bc3b31dad0f8e36f83e2a06718a47a44e8f835a3a3a08dc1b102351a36370868c8deb1b7c37a46f98dbe1be237dc6df0df5070e0d681c2838b06b40e241cb835a072a327c6e30c9d077e0d781de83cb06bc0f241dd835e077239dc0510e75401e31890069fd301347f44f65877a3d9205cc6df01713c1e02a8f06a06311c4203502f86e20dac196502d89a2149206ec0dd02da082a815c165002540a607d8068a04f031c00950258d021b1a811c5ed0f2e3f42134c0470512083a131c26306c609a2810c6b90dad407e08e81a69fab3f54775854aa03b01242104fd1803a3f4280dc049203318b420e50178c8a197a23bc60508ed3af61668ebb059d1e061dc8ebc8eb71e043ad50158ab214927ebc45309011e5e7eb8796a02717ac31d50118b563d32807c62b0c8a17927a9c5951ea53c6e032800901b11cee1948f1a82c71cec0b146678b1a199a3d9c8070f653f462f68fd0a01b1d041e54fab84b20b3a784c0551e1113ce2798faa9f3701441948f9aa0171424208500980ee15ca7c4c04f0841191e3228f888a43191c2b9451b8a42146a803c0530a46107a802c58909f5400e313900180921072402c6230c811fbe40287ee9fff09042f984651fd51de6405877906b93ff6056814e9ff7178c33c47fd8046019a3e3c627088210723c9c6b906611a960d2806a8a03008c03244fd89fa156428045d389c600742a387c10f8a20143e987930ffa0fc42e986a48e771cec3c087c69ff31ae42954ff78b1607127fac5db0cf13fce2b485630a493fc61b8829c9fdf0d8c14e479187620cac1b083da8e730074271810d07e2058c3c888030e7111de01684769fdb1e4c27188050f82)) (q (ReplayFast.packedGroup 6 0x6c40d9801315b300941118b48939b491c2b8855f24be11f420e8ad516a62b641bb81b106ca06cc5f384610032004c012802304be2e4c593823d0bf249144e6843118192b5632288538bf6197a20ecb65036206cc57a8b5315aa2bf457785710abe497c23e837706ca097c91d8ae70c6a2b6c5c2885300be1072573c5710abe11f45734b8597ce088c5c44ae795ce2e14230885300be2734212843317ed2e165d38bde95df2fb456d823d1726089c5c24adb95b6088c5774b818c5240a257ec37706da2b54314820f05462bf45b28b6109122dca582cb4904422d6257ec44106092b7e01181a695ab2d4c56a8bed24be2b7c2118bad0ae2159c2af856d1e5e2bf256fcb5315be0ddc56a836517da097c2b885670abe15b423e8bad160a110457ecafd17452c165d685710ace157c2b68f2f17022bf610a8b8c95bf2fb45a98adf042a2b6a56acb65247e2b541bb923f0ae20d945f6825f16ca2d4c2af925b24be11f4582846124762bf411e89cd00be214a57ec48b15f9496e0d881b3084a4974582523f97da2d4c91f925b1759497e0d881b324bb009c009525ba48e19141b2837717da097c92b523f86ee0db491f4b0589162c1256ac48b15a92fb60d981b115eb00940094ae795ce122457a4ba789122fb25cfc25f0cc12e065d38b9f1702118411e89cca47f0a7c91f5259855a215292bc5fb0cc1495631186748c8f18ac323525380623eda928c6451f01493e302924aa49b07bc12f524b88de101a923d24716a549161f38423248a1d5c1f7485381d211844295247a48e2dc2924c07101c60232923cad906ca0ddc132824113d549160d689070abe15b409484f913ad490e34982fea483165c902523f836606bc06f523d87420f3a5d6cbad044608745c04bad972608545d6523b836206cc0094fe182ba074238ac5070e2a3f8291cc08b037948de302860309ed48d62d686b9030214a23c3c7750f0d192e371864b0ae548ce2c5807b00e615cc1b381c8a46315ec8a150b7829642da917c17902fe004a916c5950dba06a42bd876aa457134427c522984660a8a913c2b901e5486e11580c1243548961dd85ad03020782911c57b240148861dd816d03b9487e2d6816f03bd1eee24c871d0f7548762d6816f03c1486e15783ad0cde3aaa90cc3bb02fa077290bc57b24021ef42dd5215895a164c909c57b240248463de85bca41f02fc25681d50e9616fa906c5bf01de1cd639a87e0a417182481f8409241302a40e552078ad2158c294520583aa480e3a585baa4030e2c04181bca3ff178c34e51fd8c1607f28fdc3c1054b1ac42d586f885430a941b582a0a3f304f47fb51cd872a47328fbc6ff0b99475636291d4a3eb04f427c51f3a05e0a7a8f8c5a70e0647be1e086faa3db161c75c51eb81460712106c633041947a626c811aa3cf0ecc16451e5804601a28f1c3b30722478638483dea3bf0aa440551dd87221bfc1ef51db8ab214a20ebc5a3075e1a840eb51d98b0e1c1c8e851d7809a082a8eac175065d474e1d785a30dd547462d385caa39f0ecc16183daa39b04ec0e1476984fa1da424d51ab876646aa343c1130d0e13728e5c38d07bd3e567ca86ec83af05843768e9d03ad3c9605d8f24a3931d9c13e51c787660f7a8e2c0510415470e30381f6a3831acc37c47678ea61d9a8dfc20104ed46f61c89102a3770e3488151b98b0644a28dbc11d038546d6382806ea3670e441ef51b18ec209f28d7c0a31de146b61d486e8a3570b0c74c51a98b4e1c0c2e551a78c161b5a8d2c2051f4d468e1d186e8a3431f2c25285b6a33f1ee428c519d872e02840e1812d027244642ad805700263e1c8bb80fb00f9407e0ac901ea33712f42c285c8a32f02748cb5199845a0b041e082a2a32f0244009519585ae0bfa8c9c563090146462298481231f11f48c6c6050811462e0a184faa313161c74783d3005202540968012a30f1dd43a751858c12101a8c1c62f041946062c383d2a2f30e5c8bc517f90121baa8bec5a70b9145ee26a811a8f6b1d243da51798b0e44628bbc0a10386099412f813922e545662d09158a2eb099412f91738c0e07ea8b8c3b70e0a3c02899c38f057e44ca8b7c4d10a4d45b61008316a2d702840e15169a21e17328b3c44f093545968228480a2c7050c17f5161809a004a88ac5dd2229457e384915d898a17328adc04301bd456606181d6a2af0edc8aac70507c1454e0298f18a2a309b418a4ead9d5a126a8a7c3b107b545362d48eb08eff1b7435082d30efd449e1df9126a2973a740ea47ab8186168436e866f09361eac3d7871d0ed61d5440881d70a221bb28a4c59f089e45028a3c66f0dd54516162806ea287048c0dd51418dd61eb424d513f86e2098289ec4d109ed44ee1b58260a27305241e951378cde289a3bdc77b102539761f485331cb91dfe3bf86eca26b0b0c899c3b307c144c635086e8a25f1c24892512d8b064494895c56109ed44a62d285caa24f033c74551258b06172a891c0cf0545448676d88048ed31da43d7511f820e01ba3dcc7b9102544763189000a237182c0fb51198142072288bc25f0462197a88ac5e30cbd444e1d88e98a22300bc0fa510f820e202a886c1590d3e0cba885c60103ed44262c38eeea20f161c0e4510580a6106a881c3b107bd3da604380bd055e07547b491018e621d4287fc1a51f49) (q (ReplayFast.packedGroup 6 0x3c2815c16b20554bde0218068815b02b497b533b881e366a921c2db24854ce60f8869706013b1e7638750a66f05948bd516d81b632023b0c7710ec2080419e916ca66b069c02280689f8313447e0533387560752998c1b105b23aea987c0d3261d4cbe0f7813f060148260a29208a65b02f41d592b6a65708046a6532981760c728b6d16d06b609da993cea700e64b62992c051041d4c8e2d78eb0a6430df4753807925b13bd677a8654a63f04cc0a28012a63b1d041e8531b9d420f4298ccea103a94c5e91781e0a0cb114c96c4f1f9e3e013483253158f064c4e74f8f609feb17647fa4ffd80523ff2988c37106c60bf2987c0d100254c361b8836304664c2e17f82fd005e4c260978012822f078408b818aa60f0b6c34653058c7e4bf2981c2fd05fe00bc0fc4f5585b61a4c7aa50118d624042980c2d900254a8e32e81f10c7e1a5c95152ff8c0617ec36b52fd8d2e1b5a97dc6970da54be675d82db0bc947267b083ab23914bde2c681caa57b050c95046c38d864af297ac13300251c7e38f878aa5d30a7c97482a2846f11442298236a5e708cc15345718abe15c457e8480a5e336b469d82191aa531f663f8c7d04323232973c3d325ce0722977d08506f94bb605f9268a5d700ac85d52e9809a0842973c02901654b960e483d300523e7a971c741069530866108c331ace039464052e185b60df20e7c161039d4b7e94d8302a5bb0df411885e4a5b72b9c7b152d983c23a9c02580d8a5af3a841e552d58022062a969c4c71b6d4b46021831ca59f14d4681501da03a112a966c04704154b2e05f85a103a94b269258ba701714b1e2d783c30df94b160a481caa58719cc2f252c1823a4afe34c92a0a57b1af42f252858b164a1295dc08701dd435611890d4a5731e341e752b78b3a075295ac78d07a14ace1dd837ca56308c432752af8eaa1552853c02b214d44e61ca9138a55b05842ce81d2a55715a423d52a9828613f2953c14925414a961168e96a5470fdc30752a187ea13f294fc34906954a762f29299040e0cb294dc37104cd4a6635686b70bc9424e16b9092a52f0e541e95295810e489a7b4c3ab1ed1467693a919c9ea71b747a95293889240ea919c1ad2465483e2c9920e9fdb10d47f646678012199a7d0c6991f41482e304920aa4f3162c93c5261876a4982927c591249d49663098ed8a4370ad492c51d5877a47528fac4d123e9450e2cf921a9fc316747f050b58712450a81ac03f2169005e00b9034a4730e2c91c52818b464a02898c3a9226130360248c0ca1af007c86b50ff808a43fa88cc397223144e62c59138a5230ed474547d1835a1f423e6c1af0f9942a61c881c689eb182427a505f806642a2807c44720bd3eb60198fac87c70edc1f1900f0df14a361d78e9f10124a32947c3b524394a362d1928103a61a7c0ac8528a473160491c528b8b02403491c52898b52172a943cf3508ee097a942c3d3039201cc7885283828e072a7d0c2d71f414a061d786e8a263166c898527f8b4e0ef437c520b8806163490552018afe480293ec5a31d3e20240e9830f0dd13f9e2c08fe6a4f71c042ca85baa4f3052493bc69909f546261cb9188a4eb02848e65273814647e2938c15b1d0949be359832ea4db16442bd85ba82af055c0e9526b867a0d2a934c1d5220203c2933c395038d04ae0388015025549962ce815d03a5498e29c85be869b0d341e55261858a0f8292ec5bb24b73d44374524f8a623b0a925c5af07861be22aac44f0afa1552923c5570ac2462e34c918aa48b05b41dd832aa2c30a7c151807322c148fe2838c78a4771ac436a50cb806213cc8c650398b1a07227f3c08503793f962d086f90dea0e6c3348ead03a93d1e3578fe6863b0f0c81c431b863a0d4c18d4f238b423c8c0e847bb8b32133c3dd8516981b10fc5c444f5806213d25fbc045021e06940c54bed808e18cc8584b59836206cc5ac4bdf8c5a19d25b9c5b30e152dc602580de908f211c4304b5d8886493a40bc817103a049441848178252049c40b4b598056004a5a9c62d0cf1174e01585d2969b177c3304b498626142c53d4b1780663d1a582c37316e123a60ba81a68c37069403245d38c0e09740fc4373960a2fdc1b98045036206bc5a4873b0c52410c92f8b79042240a45b98b5d0c360c1c211844117be2da45b0818721fe141c0c885d3162d0dce5fb8b0511d20dcc5a4cb4916990dce5f3802303620d940d6836d0abe0dcc2b680470c52497c108832f0d960bf427b815491d32fdc5988b49169a011c314925f205211040d388e8960b2d245a6804716a62fb45824b4996b2086c10b8b48980b112c0344bf796b22db4112822716932d245a98be7804a3d1a5efc5670ada2eb6220852491d3159c2b681590a4e157c27c8b6111d22da25d3c62b0cf123a658b8b5d0a12138c0ca88e89747189c7f24b93820e13125c6c2a705912e260818b85804201a2593c29101b52bf62b881ad0abe06cc05a80af005a11ea57ac5a303a92bbe7b08ae79d420f3a56dc05521952b663c283ca8e6f09bc4ff412b8e6e04aa22dc45b0ef92b5632d85e4939b181401384452495107691d841d15b22d4a20ecb6d083a491c1bb83650bf6112432085df247600945cf441da48e15c42af925f08fa10744e68adb15aa301256dc1b103662bd44e68b53044634ea4e6cb53139a) (ReplayFast.packedGroup 6 0x52f634584d905c54dfe1d7937ea9770b7c19652b987464ae27cac43f00cd136e26d868c863f0ea47ca831ea04b1b6481286daa97313e427d8695080d52de2648db69cbb1a8472e54b58022002c05854b3802202c2a58ce9f10123c92376c59b0dd94d961c29364a95f0d149f190b4a95b113c253849a9dd304a477454ab804202c2a54c15f1f2d529e16e832ea94b05740cf54a39dba0a9aa50c0bf1fc1527e05c829120cd45b6165916c8cb30ef432c549d8c4e1792a4dc361065d06061dd8180a9333a849565497877a1acc97ac7050df1437e97a8742852b0a5486f479182da1e427cbc3a90d423e5c89853b1a44205b49d89244a92b0ebc965549384be52463038354a91f081414e548d8c0207ea613c691184d522e141902e86ab00940fd427f9d3e202488683711e4909ee13f835504f5522635c81750f262b6c29554878c02098aa42d43d0ad23d9aa41c68f0da91f3e3c387cea9031a5434892c28f0f1e1c1e5547f8d2a1b6aa3ec3890afe04a40dd547b873a0f3a792c3af1e4951e6011814ca55b0e9c956547789a23f0aa3ac16505c551ce31286c6a8e31ccc0dd5187806642ba18cc1610b3a0c648c381d2a8df010c06c4ee99dd20bbaa36c00b001e0192a35c6950bc951a621f8526a7a74f4c6be54678ac611f2a32c02b00520beaa31c4711ae94ff69fe8782a58719c49615461800e053aa2fc2ff005e0bf2a2ec2a3053e01347c5545b801a001c05954598b460ebc0e9527d875e49f257ac3af15e9515e200814b1e1951461df9450a8ab1624241856909fd514e1ca944ca8a34ef4069804503b9513ea19802505f5513609d90ef23994dfe1e78ea126fd4bce31592f30025512e1458f44a89308cc04b9036a88f0e741e554458e62489aa21c6010bfa0c02a20c66901760a82a1fc4d1287b0fd4786543b82fa4692a1cc6030cc107ce0a281f3060150de2078e34a5734ae43755435a30e0c528a5d1d3075e168c8a5543385f650240fc543180863e2aa17c6070cc11bb635086eca85b0b5c34b869325391a8e37186a2a8571344a14c58907ea13daa13c17d02ee004aa12d41f00a20a72a11c3a725950c461d485a325020c440e952e18dc24b82a10c02900560c02a0fc2a3053a507631782109e6f162479b541b87864c9aa0cc00701b1505e0048064a1bf01e486f5415a76e504e010800d015d4ca60ac9328a41316341ca9208a82313642b9540f87060f42a06c74f25eb1cf40cf4667a2720e540d6858d212e1f4433392f5252d502e19f8d7aa70b0eec9c241498d32162c0a450efa81243bc17d510d8b460ebc74f8809221947061de91c0a8130bec30582fea80f0eb4060866f0b3e129c2278768a5670b5c95952bb894e4aea0a4c1491d49501617e86072605500e40986ec846f08dc1be40eba20203aaa00c023029d4ffe1d183d0a7fb202494053fb867e0f2a9fcc04b03094fde1158244a7eb1c149c453f3808601929d6c3b727594fc62d681e4a7df0edc9f6c70523954fae1da8ea6a7d3162423d53e78dfe450a0c0c5ad030207923a3c74710254ec69d8832ea10f4f0c843832ea7cb15ac2ae84f89dcf119477353df894e4f7a9f1c741079d4f8626781578b3a055a9efc0c101dd4f562bf93d4a7bb4edc9c7c021271d45062cf9140a7b70e9c93447e98fe21fa29ecc4891aed4f5e2bf838527ab04940dd53d3843235329e8c043008e0a7289dc171234909761c982f904ba072a1eed13b07b94f3e1c981ef27354f361da83dea79702140dc53c98ac6025403e53c78cde3242983c4d70d561a4c983534d875e168c9a691d2a78b357c1868d86a7170ebc9c553c385ae0caa968c04525a14f060f0804b1d4d4efe1c98145014e070a9dec065276e008c0e153bb8ac207829dccd4b190209d46b753b7804201929dac04503094ece0108066a76318cc026820ea75f010c032800901a93f2e7e5804500c94eb638283dea7571d4c4099280a75316741d7913102c24d329d3c2f106f94e960218f1a9a63089469853a3872607bc0a282faa7430b5c359832ca73f01140c5539d8e6203c29cdc02104bd4e2e116829d1dbe02ec334938b15e94e668c1820d0ded4e5e1da83daa72b011c84353218b5e4c829c9c2a3053a18bc9c8c04704214e3e00680b0a71b008c180538b9d3a474a9b4c3c126d14e26359924aa70f1c2c6c34ec38a6a3b0a9c2c6b903020cba9c1c15903c14b162c592c4a7030f443c18809228d4dfe2d18f62a6fb0834783820b00a214aa9b9c2d7267e1e043709372a6f70e7419f83ce836f04740db53798b123a929bbc0bf0b4249a278fc5af07863c7a9bac2d9021e0bea32cc6c50df9195e34f9280836f01fc0db45d18cb2174432b537385ae1e041dc86e325394dc60b781a6a6df1a649b6c14306014dae31586c6a5370e4c94d82faa6d319cc33892f8a6cf02fc7635365a63a3f9a9b1c6a71fcd4d861e08673053e18cc9634e89810a3a229afc36b04cd4d761c28fe6a6b719a434f92c6a28f167c8a353599d3e4d3a95cd2b910294d5e77c852aa6ab05cc20a852aa6a71e0c9a8ce9f25954d3e1d092caa69b3a740e9510da50244340e9534b8ab215a424153498e660aec9a3c78507a13c968e98f2515e94d165be8b7f0f014d0e2328e2aa327155c8c953418aea3ae2118c6e304620df299fc39303e21a5c17e533d8e3e)))) (q (q (ReplayFast.packedGroup 6 0x17ec366863f0c0217fc9f48de32b42296c0f489eb071e0f7415f8adf2206289c6fc820114fd2b7e39d8adea7d32ab4ad2916913d62b44adb8ac527d22ae4257911f1a7656840f48a5aab73568452d55b7a2d22b4429e95a513d6568452d81e91a794fa69f4806eab6b0b0c03755b387223eb2ad8c5690ab613daad7c2bf07b956b69e6806f071e0b22ad5c5a522dd56a62b085c6a827504c44684af1121504e25a84b315494796a7891e4970b504c5c248f591d623d429e88e0aaaf1654aab53e98b1213dc2b493e9020a120aad3c58909ed566e25e959aab4b0b141ee47578eae0fcaad1c047041d3f562708fd495bf2b7c8265461801e51821eec38f07b95686aa991caa27b160c89e559f837256763de85b8ab3716147ec85c6ab330ed498b559782b60e9ca8755958b063a92290d2370cbe1b8c2905593a16a1a9c93254a985a652a28b1c2d722c556461df85af20ce563e0f08165261d1bde1e086f6ab1b4894419558b8c7a112aac4c57b106d561e1c481ba809b01347a141f783ea07dc00385d904214f2e2c093caa54f1a6495341cf874e073a99bc131266d451e1d691469f430e547d055858b064a22930c38f24c148c61c4923089b70b8426d558386ee2c14328836504c91dfe1d4877e8f570ebc3d55177872e45da84ac04b212927e61d489f8aaef0e14abb557f8d7214928bfc59522fe16ea05bd57f016d549e34c83fd2a4e13eaac0c3a3073e0e74501557f8022053aabec38b037955ee0ba8ff8aaf31b1c36b497b92d244c44bd4aa9aaf22aac2988aa8aaf314dc29e8ac0aaef4f8c0de50bd825e42f2abac5950b2e16444c555738c12102aab8c0bd29fd55be1d09264aadb01447d24f7787423dda999c0bd266555ae1e2837caad31f5c2de5567aa2216f2ab2c6350bc9558e54a85311535551e2cb873f0e663a7c3eb81d501ce16f240fd547103d558639d85248c1f1a5c307402d805a1012307c1f10c1d557e2ca8f5eaabb176420f555b8ad2156c27d5559871606ea4cbc9971025555e92d85bca2ff45fc3ea555586d23a9aaa9c36906be0bf2aa8cf5b069502ce008800b0165553e2328c3aaa9b044c0a7554b87463d4aa10d4211f1d1bce1c686f2a58b01e41be52b380160b6409b9432a27f0e5496240b1816207bc89f9464a0c31354830488b835e4aca40fc88b103d552698f83d2aa5b0e140de494d929a0af4a9655478a8614f441150bd89b242f2aa2cf3508061c443048300aa8717f430082fcaa8317fc204553f8aee2a52a9ecea1281d54ee29f8a1caa7354e44768539158154e629f853111e500b6019802ca5170e2c15b928a9093206429f8848a4bb165492e5537872a4c0498f82feaa6b165c39081d0aa67027c009506185b2418285ec2d92179480e2cb920303a154c61d083d0aa5f417c27f55299e6a54a249ec57b0af224f2a96c83d056e2532a95c57911254f4e9e98d34aa5313e417c84f6aa4f04dc0095007a58e0f0c80381e0aa4b0c0417f839303f14b761c992dc928315ec2bb8940aa470d7c37e5343a68638faa90cdb91aaa087c6bd530980524c22a8fc733247154763028402aa37008c984806a8d7b0ef435e94baaa330e141c1890eaa2f4dd408d55158092544e0128068aa231d2c0e9550f8b2e480c0e9550d87424c6296fc02525ed41c636f82d720e100b61c9802d00624b7aa85c2d9025e046aa7cc04b009a4f0a4c0c57913012146a7c8850aa1315e45465507a6020df26adc27104da356a4cbc7cb0b79214642889970572217aa7cc2bd29f120fe41f82bd2a0d20fe41f82b11089541e1598956a073028c81c55058b2e0e84a81c5bd0e9607524a6c94d05722112a80cae703a953fe1d59240a9fb0e7ca078950956b15e42bb8ab4a9f7156408d52058b2e0e8490254f985620adc427488b8a7e222aa7bc5910a294b5600692d490a30acc15588509e4b202474f822d05820ee479254f58b164462a79d47d0d4e4ab2a78c00f000e0552a35c69128d553be155822b04f10c5e3ba83168c07180c8ffd1ff0cbd53b616994d2a9d705c4102833086470c8c79653f9827a072a8fac58b23e93eb62c581c883fb3eb40fe860708f5035606a93f8a9d3029c09c81c286bb0f0c9c482a503150c96192835c8f9f0e743e754178086505c06b541980125062a73d46d273d5396012806481ab004400780d4a9c7085c69d4c97817e325a1aec1150d110c26184835c8d131a2417154e1a93e01ba18cc2d3074e0c62a22d4450e8953462cf80c129a1535e2c6813929ad3abe7579130a9bf1a648b14f9782c23e5a98bc5ad262d02b61cb80aca947528c17152838b160e5c05392828ddb0ea437654dd817a49a2a6dc38f22054cae19c932aa8ab16b47e9427f877209fa8e1d11b23863eec7d6911128a9479e8f383dea48b491414492209dd30b4c7744df384ea37caa6cc38105dd535e05481c4a9ab1aac26b85249ef718c47bd50658ac64192a69c22b070e1c4a83dc39120f5534633794aca99f0cec17750179db6405aa66c39127994b8e1a292e32169331e1a28cc6a6c74d8c96554cb866e4b5a3e7c3370f9d1d8e2c484830ec61202a64c6070cbd3ba61c48ee928f9531e008800f01b153163588fd2a9871acc37e54c18c962e9a3b1c3f50991154e1c782bf22ad09f613e87690ec6154c38946c58d8a3f4aa5fc0ab04bd) (ReplayFast.packedGroup 6 0x108c42e8955162a2cfc5918601100a2d042128b0b092a30225a0cb07092a2fba59fd5cf1e692c8eade8b22962b217439b8b150c021834ade8bf8962b1cdc4aa8be710ba0094211856f0aba07e41288bf492ab1cdc095885d06de0de40218047053a1b7c33d895517e62c242468bfc92ab0dbc1bc829d0dbe19ec4aa8b0b1627122458949558dbe19ec24a848b1811217639b842306f20d9c42e806d0206041c5b1895508522d7c82f89cd04c9255639b812b0086011c022885d084601b4081810716c60de41b38955168643f413289cd167a109c5a0495596c61b8c3708955175e2bfc30085e50c4612545d9495596c60dbc1bc829d0dc61b842b283750ad625545878b010c0217943128623066a14bc58a8ba9162525565b186e30dc22dbc30085e50c4612545ba485d86de04ac0218565008a079402387370dc60de4370837500ae2d145848ba5167e2f445fc8601177e179414e8bbd0c4a09b419a8c010626217405f895497a304ac39b8047174a087c5e84b458256011c5a2842f17a2087c5d54bd18e6e302a5a2cb4516de2efe0958057008e010c211837906ce0dbc3008805054e13248f082cc968b04ac1b780430aca0114023873706f215ac14e8bbf16de1894311852f13fa2f1c24a8b0093fb0dbc1ba833513fa2be65a2849515f127f64fe8aff04362c0a4fecbd1173a2edc5d98513061e09c44fe4bd1892a086c5ec4bbf86de0de40958043008e0a7402b86e30dc2179430081f117863a644284b2397d21094603412b8846009403483790ade04ac5e88b8901fa01f2095c025084601ac0c880690e6e0de41b3836f06ea15ac009810b18062f445c480fd177e0b94a8d811b02ce513ca0f8265259a27340958bc117a6086c5d5412b9ef62e945748b0917c22c8c01c84e302553dee2138ba11776086c5e64bd18846009403587370aba15ac5e89187181b462c86e4c038e6e108c2b7855d17ce041c0808bf589023cd45e8cbd1181a2fd42128c02981b10c42138bf297a32f845f1842b17c91cde211856f0aba5454ae8873717ce041c08084811e6a2f4239bc423004a0124035951506f215bc39b8c0d01fa01f40098bbf217a40f25dfc37906ce07d40fd860704c91cdeae88bd12ba21b8c2b7837b0aca157430695b92aca3dec3168737086e2eac10e8bbf086e2f02ae8d49d16dd573e2b7855d162e37ec24055cda85e2eeaae5c3790ade0d9ca8a8c0d00d6041c03e8265002642f40fa4b2985ca01ac0c883790ade03f40818b0f15e201f401c80132a36042c594812b09c6303aa4ec6012939559637186e12ac9194e3f78652ab931b7c33a55c78dc21b7c31983290d8d527637186e129395716015825101ee3e7aae1c26f141d570623283eea85f1b8ca174bdf8dbe2f7aa17c253285d2ea61898513175156fe1898b3a97a32f445f284331805302e5e9842f179d2f4621a843717c52ea613789fc8e6f0de41b7829f06ea0cb46058bbf17522f44604830d0e6d56f6ade842d08662f82adecbf308522f8aaddd5bb085210bc5f255bb97ea10d45f045478332151aadcc6e30dc218342f245f18be2138422f83ea97e317b42f58bf0ab6f011ca8955af8c125652ad2c701234556861c881c28cab190c1218654a807168c1d68f610cde1d4ca01559b824a437c9ea54378742165c7af53698dbe4da29f6c0bf095a54129f4c3c327d94bd61db92f4a5d716a41da81e0a3cb056c7b1833b28191d5e2fc8756a27b0e4c75d82310cf11a9602280230d4944b62158da8a0b71b8437185e49fff0f7431286409e67028c23f4ef788a21202726c04300cd37ee128905e9beb09449754ceb88921902020c62100812e1623280191dee3ffa56fc2ed19d50f361a183cc932f4c7474347f58b0a44a21f9c595132e468a1eec3f30d9a1b2c31f85ff07ba2a7c5c28aad0c021fd4562853d0a662b4456586b914fe0cf4894858515720fa46ba47f5a6de296c896834315a214dc5658d870d62107e3808ad287e71b34365863f0bf617fc1ee8a9f170a18042f3862507e60d0c19e8a5b14fe0c04aa982d7267e27ac15b81a527862b7c69e8dbb1ad2090c0808c3c87e7378c7228e491c5a2a7c5c28aad083e228415e8e07059e0fcc55c84b107d238ec562912d09950fce11c801f08b217443f987f51e661c641f981ed09be139c1728ced1d22479220fce4d1c8a38b45568c5900ae2ae4acd8ad10e022b4c3588acb083e50da5c2caad11ee0d245c28d7a98b3117c2328e3b020631625c2c5430a7615045688acb227a2b121eec5ff0bf6180431f86cb0d9a4fa403686cb0bf61b3431f8aad0c0217fc9f488a107ba2e146fa86b907621acc56591b315a6166c4a38dfb158a13f49b7912d023a296c5688389096a15ecace81ba9bf71b2c2fd86cd0c7e18042ff93e907ba37d41d891b3128e1acc56986b91596166c5568b8511421a7c2678dfb15a247848a68adf06c2263419583af02b2055a6fdc57f096a16e43eb8733244651f44f58a5b071e416a6faca7f067256e25c2d5a115961ae453f833914b60e34aa9936f23c22b1429e8ad087bb1b2c2fd86cd0c7e2ab431286010bfe4fa41ee95a115961ae45c293911bf637d42708427158a37dc27e81412139568629b853315a244b45624b8594fe080451383b3236656bcad08a5b128e22845c289eb03d2020c62443dd8d96)) (q (ReplayFast.packedGroup 6 0xdd42b586528c3300ac82f865106f20d9c24782650cc618645fe46638056417c21d9515014a3cd230cc48f0ca200ac82f837906ce099401586190876461c01983750ad612345848653808603d40398f8b00ca3ce48158643a612046a30cc02b20be3cd4052951510c114be2458b12891f12840158b3f088e00ac25095cf21c237ec59f918706f215bc2ae856b091e03ec02c807d2a4d123e01591870942573c870803306ce0dd4a6f909f08f72d6c5b7821f169d0fae79f918681bb1d1c8a3402b8a5e128423d802b06f20d9c1f58601293a009487e948d0c3203741328b1f17fa2c8c247461987d600aca4e90fd04722f84300852f094211ec0958663214e2fec57485f308be2b5c3ca87f10dc61b847f58b1d17f90fae01583eb16c5123e2468b0887d70fac247861901ba1b8c5ef8c1e81bb14bc250847b01b9186629784a108f618645f586070cc655945818bba8c3304ac309852f0bda18ec3f38efb1ede012401284a108f618642e986070cc65594570461986ce15745798ae5091a2c42247c3eb0a5e128423d8c170c0e198cab28bc3175e086c5ea43eb891e2dbc5af83eb009255943058ef90c6a408421043eb96ea14bc22f85e9094211ec37186e10c5a179430583eb176a15742b584f715662eaa1f5c619043e04ac3cb812b07d62f4c2708958891f14bc250847b02560d9c2ae802500922bc42f486430ca6117c5c28aff15ca2be4576860b091e2bda57fc2a90cd20de41b782a315b628541388afe8ca70aa4024866906f20d9c1b7855d0ca62b941518adb160708745d04ae581ea01cc7c78065002604b41e94653855219441bc836704ca2b94231824113b1190e57885e90a5e190c250847b02562c0c3058b15164a49643f3848d160e571457284630ca52c965928af0891f123c2f84b258a5e117c2f486430256496432987e6962b15742b58bbb1792117c58a8bc096072bc4012852f0cd2128423d836f0dbe55940fc8af904a22eec76f845f157619bc50a4af9804a07e411c85e90a5e04ac57c8ae508c649643f48fea95f300940fc82390c2617a4297812b08be3fac3f787e71db12bc6012852f0c8604ac5f485f308be2c0c5e18b2503f2429c11c8af915e12c963058c1b0a5e2fa422f84a108f615742b58b15181d2c0e5f4852f094211ec2ae856b181e2c0c3058c1b162b13dc559c4e115652c0e29784a108f60aa4334836f2aca43ec5d78edf04de285230dc0450c3525665e68bd317b61e3c8738b20891f3bec2474861804a19a409583790aca0dbcadb92f700d22e9458482a7008a09d443081e5017e2562297cb670a5e19445818025009210fca8a80fd12aa572caae81f8960700ac5b1452f80562c0c5fd942f177a14bc5fc8b0f844e2f3a297d42f0c0e2ef4095837906de11249498805174a14bc5fe4b03a93a2c0c5f48c170c0e55945d78025009210fca8a8b2903f52c0e5818b0b887e041ca8a4b03806a10fc78e403596ae08745a7402b805600d45b34af99dea2b5a058c6e30c465722015c6e30dbe2c2c92a8af91606117c230802b182e174c578402b961602c457c8b0308c200aa058caf91606117c230803508f6198c57995c501612c0e01a847b081a04ac58a4b018dc60de41b786df0cea19ec317829c805700ac2458b01044e2c0a015c035081a1fdc570802b008603d46024ae195c608745704aff961e2c0410e8afe9647010c012855d01ea3e3c75c94e49617122401a8af908f604ac37186e101ba307c22f8b23183218045858aa496472be4244803508f6037460f845f081a04ac31c8b1588962a9257cc03517c62be458a8be90c022c7e37186e1163b188c2f246638dc6181c3314b15806a2f8c244848b17de2c1c3fb8ba1043e2f3257cc48917dd2b5e00c95c081bb1b8ca6440b189162c4201ac0350256009457c860b21ce07e45b780b10bda2c8c590821f044e2c7458f942f208609445958b2d15ae496400c8ee6816304ac01a80b1004a2be43058b6f0c2e07e45e68b15043e089c3288ba117762554821909f17de49643f2879b2016125459e80dd160d2c8e095803501622dbc30b902295f300d45b78af90e2b2d3c10f8b5a8003141c000871495f32fc457c80350dad2be630b80b1025618cc39d8b2320162cec1138b39208609a457c4b238c2e04ac7ed4b15979a2fac11395cc961b065c85140b181622c545e98c15043e089c5d58bc10c66410c1348c13092a2c3257dd46d02a5123e3f3925887df123c3be40b1806a303c0588c130dc61b7c33a862f1756087c5e940f9a73a1f6a058cb1517a602c4a178227178102c634f80350dae04ac58a8c1124b2125458687e71df62f942f68afb0bb21b841b3855d06ea439c59293e5003a1a741f7845908ca2bb4877807301f209441e980b0962b00d46074afb8d3e00d48d3905a93fb113c845485d8cde2aba01ac6010892201401a80fd16ea125457d4035804a112401a452f853e570a01ad2df00da01a401a8045032215942068601100a04ac1bc836f0ad63ffc81982a7098a1324297885d0b6627f45e09051179525561bc836712a92c2e31e85e490bb15bc2ae942f1bea120a23dc56f0aba11f42e9847a8e6f15742b5927682571cdc012812b291a461c42e95bb17f12556081810704c9217639b812b230e0094a46885d08522dba42ed5bb17d104ae09580430e6e) (q (ReplayFast.packedGroup 6 0x2ed2429cbd3042e2eaa30ccbcd042e2e82239c02b06ea0d9c17e836f0c524e4419786a515c6296a058cb6f16fe00ac1b3837501621b3c17e40b196fe2dbc05880450d9e0d9c2ae856b08e617fc013900f081213ec0d2806720723eda239c0450d9e2c842b5855d09ee2d7c5bb8b6b09c2291c2138f2f16c502c65bf86cf16420dbc1b383db0aca157436f83750ad60784366832f0a521c2c2e48b4909ee02c45228a2d147628fc51e86a10a663052058cf3d14ae15ac367855d09ee00ac1bc83670dbe1864058847304c2214c56e82bb020621c2429c9a3134e26cc4d58e5d135111ce3718852816300ac371837906ce12f405889930bf611cc5cf499380560de42b7836706de157413084832436517442d82bb13252d2686d9309139a2b744d74b2f867e4dfa590c2e50d9e2b8c01183670aba15ac3668b21008a06940878fb700ce054c81c900f09ed2c86367836f06ea0cbc467802b16422c6c5a54b218ad61594294837506de0cbc5e98b3b173a2d245ee4b1b85d22dda571c02b15c62e1c5cc82eb16352b8e59782e905da2c8256ec02b15ba2e0c57182431789233e3149390915b064c46488ad02c2233a579d4d30f092b760158af315ba2e5a579c23f047a2bca984c02b06f20d9c12f8477183d4b660158b4a95bb090456e52d7943e19bc566485d90ba283a957c023008a069403343d5895a0f52954c3a1070a15ec0de87332a8e4d1a608c345182106e609281b8a5270ee411682d70f024cc40d9958328ca004ca7c948ea4df0dc41b182faa15f00cc82f90c1215d3f261ee86409d6b024ca994e7381363ad272dc0230026023c0a64c658c0e49425accb59083931860058fc8954b12a455246bd8d7a4b0a62fcc651cb6318422f8c5e9cb7118c2328e5498cb39cc63284611cb549a61a182b706953a768a38e9d1ec1495615e834a8927124c84651eb8576503a8f3c4ad1ebd43ae11690ea87df033c91043578b361b7426785770b6e1f5440487b70dd21b9c28a835707dd47962df87d5239320248a3506fa0de1f5a8d3c0cf077e450611682c10545448e1c08345079d43ae1df9122a14716b4580508b8b4e1bd2574c38515d1356e05d8d5aa0a3164c2dc5033857e097a6f9c3b121a5328e6518df31c4d356e6ad93b8a047028412f502182b62c0a5a7c595169d3f6e1c593d49f1f0ebc9324f81857249a27bdc2891ef53dfe8f3806e9ef7526c8a74b858722453a2f9c5f317093d461d6866f018245025c5c02b17222e2c2708b98983f0de460f4f39814a11f277ac5310b6d3b9e06781809db31c04aa54ea1a5ae55ba710c38d211d37ee1d48f5297532ea49184b3f8a7e2cfa580c0cf1601377e230845f188134861cf83d099ab362caa78dae983f00ac1304c1b9d8e075258ec2bf163930666cd8dab0a12340260bc39107b5304e067906697e715ec5f94c11aade3a8491e4c0d8af60e14a1b4c09876e1c148d949fd899e27f2603c53917e255ba601cf5b079d300625285bc8cc70f0c152452f8cc614ba5fecbf11ec12fee2bd87de97eb049c8f24bf38b721ef49184bf18e9616e25f7c3bd0d66526c8474beb8756564a5f4cf61089e030c2528eac97cb0eaca6e4be3877605b48694be18d324aa25efc1e9056e377a3dad47d09d71ed42754bd984562f5e06191c897a31a9ca3e4bcb92b2333a5e4c5a10356133c957956e978f163405181ca97830e348ca4bbf878648725dec58d23d52eee16b83bd24dd2ece1e192d88e831d040dd4aed8e662bb25d8c2d707620caa5d4c7bd0b7d2e96a5687a90e7d2dd66df8d7b05d234f25b3c3bd27412d5e38586d4969f12cc2de4b458d3e2d062ca95a4967f0494acf4b3d9ea216da59cc5131a412cb625f8800965716942924b298d3a1b6a592c0bf18dd2b865708e14964716942934b1f876a43aa58ec3b31efd0f261e48d64962b16a4589c5870b952c4636480b8961f0efc90e4b098aae0f4a583c70b1b851d5e24a8cb4803f007c3ab4b038b2e0e9cab34b01877e3a9a57fc4891ba52be60928cce95ef33340cc8d7895e30efc0f04aed8fae2bb21f0c38d07c12bb62c985ba95d30e8c1e74ae588c63642570ce210a26347230ac615086a408a3f4c7e91b7236ac2168d9c95af322c64485b519292ace5598cff0a16369a559c5090a0e342a4acc4e51992138466a44e589ca138c6ca49558916324a430cdb91ad2089c6bd46638446198a3f8cf35014a417a3f4c7e91b5a10bc6cd47e9886e10ac6cf47978e8e35ac1128d608e8f088c1108d7c8cc714bc1128e048a5f38f41108e1c891f322c2458daa806b111c2ff8804805700d45b3802b230e417c2ae856b088a27344aa8c0d00d90fae22290dc82571fa492c40358256123c01595b907d618cc3318b1700690fae297812b0c720fac015473788261492331cbb1043e2f5a329c43b207914be015860d0a5e04ac25090e12b9e1b8c3708f810ca62f1c1138bd88ca700ac306852d0256128487095cf09122c3c5de4619977a2f2c2838bc08a5f00ac25090e12b9e00d4095c02b0256111c5b7412baba2128401595b9230e00cc095836f06ea437459f852f17f22f3c312862918020cb45d2830d14d914be39b814300d6010c580852e891f00ac82f865106f20d9c24782650c32194c58046198056417c328837906ce123c13286190a5e194e01591870066) (ReplayFast.packedGroup 6 0x6e62bf81b8861f0c3c5c755db871a4f325f7c70517dd3fae2f48fea8be310c42f854a9867652a2362c1750d892fb60158bec9ed3165c7b4461b8046186a360c5ad0d8157661d88f3aa16700ac8594b498e062d22adcc60106a9307e1b38c1ea1ab196c86a4b8f80562e3a59ac02b16692e560158b94972300ac5c84b8380562e0a08bd3c1022d4bce31992f2a53b0ee494e542d877250b23b0c2b10ec11dfe2cd877e8f5706ac3d5402daa3a00b2aa4c3952a911f3e1c087cea16356e485850078b5e401a37cc5ab0d761be2346c2df0d19575e09e80aca56b0e848f54fdd876e1c141524bb79fba2edc83347afa64e47e22a6c39f0a9a154424d87690f5e0d3c95a5313855e570a7d3d36f20be2f82601cc030b75380698987d4997f0b740b38fa699370aa464d8cbf04da3802aeac3c106f9408e1cb9022aba72bd413891d2aba319bc6ea55cf9b62364c22f8dcca7730b4c7cb426f9ab64ee4648826f18fd55de2c09576a9970e84a6592acab9b1ccc3eb83d4ab970e742c98f5ea6330e141d08597181a0f440729318932f0e144cb55c9856a570aae3c2af01822fea8f3c57b070a479aaafc3a32abd57161c48fe6aabf1c04aaf46fb8b4e1bea744ce8926b9570e65180bd1d8d57061c28581037556fe39987d7173949b629b926ca3b7476c2e355bd8e060a92addc40f1a710936267824c97af19a45eb55a5897a45929e3c5a923354f169e28dd8a2573ed42c1912a98631ccc9184241a78e31041208c31047e30caacfc5971ec5564e15683caa7c70e149f193d6a8832bd4a2091d2aacf16543754b378a7e2cdaab2c78b0f960f52aa7c66f0186075a651c5972665326e3348ca304e209bc64d554b901a451aaa3c4bf1f6945a63849168aa6712fc7cc55279b26362424a8c84a2cb16148b255158b0646a2a88c7030cc50bbe34782eea9bb160c2e346778b3a057433b54c98972171aa62cab31b3a37042898d02a95f05d43c94ad98e262b62a56c389295d527621d8524a91f16aca62546589721732a17c4b91f1950362448c86a78f09046a0823d1ad9090612182411a654e861af832aa73b34d46a682151ac10c6619b83189dd30cdc774537f812a029c0095367a61e419a446c4a911194d26043808512214c262568824a1cb16cc87288e4a4a30a8c928829c95cf2b9c0e952d997c23cd49b7527f87420ad498d9332a4a70efc7454ba5974a3f9a8eed3130e7d47462bb853f2a1d472696584ad26cd43de25a85bea1af057429c950e9deb1f2c77a4f73877e033c0ee4f2f821e0f4a72ec70b1ae52ece2d78bb299fb1abc33986f699770efc3784c65894e1cc40764c15855a3de2605c70304b52ffe2bb8bdba92a1d2c1ea4bcd8a7216ea5e4d14313792f1606d93c6976f031c87b4b9b8722161c8838b9b07a52ed675393c125092eae2c88b36974314c42c887d7166d2e7e1da91dc8d8313640bc85288d771b0435d85e4973b14e493644878dba121c244876b101a1b9a5cdd2eb16c64a425ccc38501064d24abe4b97868a19da5c6c70122450b8638082e096ef08b45bb4b87845a45041608b77853a3b44632825e8e0f169c38383b70df11d061c2874115d12dd627d925309ed22b63378f528f6b47243c147999d3e3a1238cc5ab0de91bc62d48e8b21ee078235ec6dd179119de1d08645a81a074a275c4eb03750b861d1925c84b7161c8e8424d8afe04a43da41ed849a096c1be40358b4e19ea00dc0350c4617ec6758b870c46191433a86230bf633ac322865f006a495c12c8f7304ae092c33b86cf0d9a2d1c220842317ce410c36f87050de20df416685e50d7a0a449b482e10d1653545bb81ed0ab6162403e801a83db1b7c21184f70ae6114c00dcb8b29ce08e422c90671d220544660801b115a17e486b87990e3207b446a8b751aee36144ac8000915b332467e8d7505ce22b25c5c06100b6004a5c3c6450c4619d483b83c10bf6197c33082591e8e1be42ab946696ef188c2fd8ceb1a862d1c22086230bf6191483b86750b5653549614b6f80320fc25b1c073005243da5aecea716b70d7c0e44b4b8bbe0b5c2f085d925392d26359927e968f188c8144683809e106a278c68309e21a7259dc6b30db12cde2bb85ba9643133c2c88516963716948164add82ce05c475a4a558b2e54442dc4a3b8b561ac437a4a35946632ec2458e68946712242468cae945f03f497b49ab804e10124d4c02b13522f3a4d3cb4705d22cea30cc02b0a06141c2848b9b2b8e2cd2058caad016218644d38f1d1815269e4d3842f00563c744d4c225171d269e01582251721264e19b947a90a7447429346198e2a02c2239c2c100d102c65bf8b6f0d9e02c496c8b1b16b50c3e5ff82e9179d02c65b780b116fe1b3c366847300560dd41b382fd0ade15942ae856b0c3217fc013900f1746102429284fb0d4a264c4298481061e040497b8d4290a7009c01a802b06f20d9c1b7810721b64bdc1338b8c861f214c2b2836f0ad614941ba832d0aba172418749938aca0dbc2ae86cf0ad617fc013840909f61a943668ba30a4a0dd4239832d00560d9c17e86e30dbe19845ae85c90e160b1497b8d4310a60c3e1878a35145e14dc519430f861e2e74adf8bdc861f085c5db830f166d18661ba8b6f16fe1b34367847300560d9c17e855d0ad613dc52a8b8b0c32214c2708bdb042e))))) (q (q (q (ReplayFast.packedGroup 6 0x72249bc22d054d24761b48ed491bf03ec97b48cd8e06422a453c8cd123a229c09488de923b048c0938936919b24744668125148d2b9631283dd19d5292607a93b693a307b40fc49558b0a17242b192730146463cad24805838607141af87f38aae07823f7c66f17b11f9e0ca81991a311f761c0955e8f8f1ac496347a1875a3aaa3cec381165d1ce62c38fc48e530e5481c470d8702532a37dcddf186d1bd61a1928a8d4b33546ef8ae48cab12b46db45f3872641c22f7c3c10df50c9ea3583268ba3417c01784fc8a8f2af47f3894a864f162c7888ea485ef3be4ab0420da306083437a426983de4c02121c32706420df211ec01304663e1c861820e842b043401b870c83b32c240f04017802e372417b81d9042a005c1348dc883b3005c6e481d90fde351a0ecc2431b4e08f46ae80171b92076417bd2c51ae10766adb80250fba0762121c7e7047b005caf28dc883b3041c5854017802e35740ec8d47042e36120eccdc12136369c87e81d9002e357410a8d97047a335c87382431bae140c29585f509c20104022810f0c361e748cb8efb0bdd08f611e86231ba6426c6d380250a8e0bdc2248a2f2be1151e11e86231ba6426c6d381d9042a365c27180171aba18848528d0b1b0a011408e90fd2b720e4c0128dd705fe17d416c82d726023cac28185d1031e125403480c7192508f67a4823d2136369c87e81d9002e357410a8d971b0a1744281852b00821e743cf8efb1e4e151c66b90e7021e186c6eb91970bea13842f7cb6f1889151e27185468ba3361411e84491b6a005c6ae909b1b4e188487e95b90726076410a8d970486335c00e84e303322c3468582f71bae13f417f8fd505b20b5c0c58063095a225a17bcd85033236d400b8d5d05ee086c6b842f7842a365c271801d03b237d45f38ddf20e616d43678dd88487361400b8d5d2136369c31090fd2b720e4c0ec82151b2e2dec8738dd709c22c346858bf721fe40bc445423d889236d484d8da7008625520ecc2151b2e108c6e084272006369a072c2ed003d035602581d901a9005e10a8d9705ee335c00e862916f242cc6a385d1188a17bc64980710be636d423080e5047a35c48218dd3002e02341218dcf17021104af3401788c217e439487270fe61e5432a80171b9e108c5c0423d992631146da82151b2e118411e92490e4e1e5400b84311b8117ce10a8d97089240a46e78465048608546cb8ceb0bfa36146eb82e709ce007a2f7c5d1188a08546cb80470c523fa43fb8d711ba617bc6da844921a240a46d38dcf2bd217ca2f7c4890e71174610a8d9716f242cc6a385f9008e3d0c314939107720c1c17b8cd700421a942e88fe90fee0a4c07a9161213a41340328da70846059c6e08d0b007e17ba352c4491711174664980471b6a174435287398f8e369a352cd0b006e08546cb8b792166351c2fc862927220c1c17b8cd7081a10946e085ef95661ce22e8c02116f242cc6a386292722011c6c290f91b4e08846b884952086374a17bc629042a2de45bd85d10a06011c9c880231e7a37047a183b91566043c0d2861b21fe0c8400990951d4e08cc2b085570ac60df403e81c11cb60bdc7b545d1808e008c7a185d10d4a043c30d84490882004c0648db512aa369a2e8c0471e8618a49c883b916f242cc6a38d85218e0cbc2e88449088236d46d3848b19263fa41108d708ba3008c023862927220b740098f4316f242cc6a38dc1042a365c82680c9170e201420684270a5629240f489d0842b174410a8dc88ba357bcaad8da715fe351c2e887a10fda17bc21186170c75174657f8d472bde11146da8dc10846556c6d386170ba2402c2458d0b1926186c07d82231ae12bfe2e88aff21ce375a57fd5ef0846556c6d386171b822bfc685900b0f421fb48094affabde11146da955b1b4e2de402295e51aba42c43178afeaab72e8c21d955aabe3125464955ef8c72556e2e8903f0dad2c2e4aa8db48ba317446a382151b921fbe1128d848fcf3c746ae45d19b8257bc6b882151b92174421784371b4e2c2c6da45d1abde35c42e88da7161610ecaad45d1abde35c45f38dcf0c1a429c62295f1004e07e411c82151b92185c2f4863b0fce1fbc2e8555babde35c45f380270c1a07ec85390dd1e6a162424086992ab557c622c84631e6a11146da55ef842a3724962c2271b09076606c81d9258957b60138406900b3c746d34215842a324c5d18da70bfe111c40255e7892a369a402c805092a374a10ac2151a8e00cc22392f71746369c22385ff2bce20146e94215842a36d42218027145d085610a8d5d17461fdc57f8da6842b08546b895eb808603ec84c5259804e4962af4c4271b81579e24484951b6a03f46495259809210ec03442699b8218e42118d9704d2369c2258617020e57946ae90431ba636141128d4717ce373c92c87e70fca3bec3cd878f2016335c30d8d0a84d310fc6da82691aba579610f8d8484d3410c31a8dd304d2123464955e38d5a0b7c19741b78ac615847b381b7287951fe1ee947e96b7077c0ee855716b557860058007031556feadf9230a097059c82555df8a5e34ea5c3c3b906c20b7416f9197170d57761c28f5c8d8b16ac36255c7870a1e0c3c28e9f0e663a140ca81ba8ec30e943b05177a4ea45da608c4ad2b8d2c862988b2083db00ac0f64b8f87023042552c4a51549) (ReplayFast.packedGroup 6 0x14a2b33d187219213da39ac5bf0e6a03cab32c2e30461598e32590d4acc31344a35935107fe569ab2fcf87206d5976053922eacb7156c03e526b857a49aab2cc175218d264e1c08992ac8305ccb205657a6fe072ab2ac1732ca7012429356518af22aeab27c3970ab2136452383d3014e054a7cac0491f295936563853d155d43c62cb90f10b79592e2c98f5cac2b3a442d984c72c2959261b593c11f0d591e2d683bf1d4e07840bc930e92fb15dc2bc897c862b080418a564589a216248c55643809214aa7abc4af1ead59060b48012912b129444a563f8756030c8a45639a77e58e2b1ecf8706f958ee42f83ab018658bab1cc13b217a473404a801302e6069ab1bc3ad229158d694785ad076a07840bc8b1f076a4f041cb80d9264e002458495a083830e5c2c58a4703820f4ab19c09500fa156c5235631812a55228bac3972c620aa48ba5631914a16543748811102a1d943c6963110b621ac100866f04f558c61c083ccac5f217c4449149110158b6a74921f02de14ac3608fc3009e15640098073148d4476293911d0a5158ae8b7911d1fa51c862cb8721194558a6007800702a52bee0118afaac4f23c429f8abe9e9f3d3c0d14ec789623b1aaf2d5e5053958962bd93ec970f0e145c356239e8e1bdab10c4c7017e021461d960b1911587e35492c2ac3b049c0cf535387424d4ab0dc3470341586615c89e6ac2f51fc7a353c9877e08b41cb94e903b2430c987902b27923a9a0ecc165025a0762b0ac70b0ca9584e3808b80ac2316142e184b91da9583e022818eac1b1b547ff86daac174e3c7c556098e124a22b03c141034d58168618561025a4122511c3a31445580e1fc847ea9d30e5ca744feb87aa1d2ca11412b82563faab00d18709051a9e3539222849f0924127837cabff1b3c18055fd8cf24b1aafdcfdb15813d063708f4093170e8c1d0898a9977161c65d55f9a28e2b3275bc3931d6d57de1179426abeb0cfc53d4cd58ac24012352c6a519a957ce2c284b922f957c657a910101d93b1e7638af4a03b112c318901ca9a3438c38887fa94470e7c5115449a61e51225bcc2bb16f11eb6a6887ad228d025e77887d11f26025ca1390c2a6331ccc96dca572462250a5c0c4ad17014aa619f92da85bf49c453e40e3a5524c6407180e92a0907b6768825f16ee0b7c0f655ef85ae4912af4c15920a9579e38294cca3af475c105805120a9195e4048656ab1f0efcac79252a29319bc25291489d5b1654252844f1ec2030c3378eacabcb0454ae94e9587460e0c8a382ad1d29574e028818aab6f129488dc66f1db1379e1d082ad2a7a3d823bcc34703d2379a188c3af0dba06ac74f880906221de22e8c1f522361742ab0c5791801557e74f90039012400aaaec2bf0de5556e3ea8c00a9f70564a474df38d7237caa65c6992855532634c8bc0a6a31ad435585e4a57b409c7535285870a05842ce8ae6a01305bca474da7876a16b49a88b1e96a705c405441c18382051c8048b63250a013c6d341e58b5a48bc0f247198d324af237cc69f25e91aee35d86f90e320f045a940a9812e02a400954b387ea12ecad8847ca91b071c1af921c9fab3f54292518f838e47e41b0835f0136023c8c75071977a028c2c694d7025a41c2919d0bd239a015c7394805900a487c09c812d204d3a962d6913909a2162c0d692331d4a0f4c27c81c50d2a0d7c1b383fd09e2078403b922ea46716b42688135028e4024919922f002610546d350098b5a13442c581ad03be3a9c5ae922f06de4022801d0030dd545ae1cb916a900b05bc90e921f100a0da41af80cb07a653ec73953c3875e483a9c2c2e71af54d465b181e0a66f4c9c778531d8cd20ad42a652c582de4a2e09d81a6a09f13640bc8133209d47562c9849888cf129c23351b182ce05c4739518fa66e409c8b0d02b03b92d6e8138b5aa1f312942dc507183920d7c81381dd16ba05ac838902aa04f032c81350d1838e535c86850f1a6a21f5286cc2bb07424d4ca0750d1a3f20d8404b93372056004c1af804303b9430e1df930f03b942c615d870ca14b41cc1dd858b03ba3a9c0bb85631ce61bec7fb5073819648627d6cfad20cd3fde7888ff6a0e3158c37d4fad81963eb2296c0492aba14b23f9c3b50fe6415a836c701079d0c6e100831aa0270564a4d500b858a444a803d1d32007123457a4fe98e122c4a7ead06721e2401a7d6c0c71e222ef27a4c5a51fa53c5e7878013080213e24aad4d712a93b56058857299770e5c747809507a6029c65d4eab898a3e32182cfc30a4e1ad41824e5b8e0602e26fac33f27c5377e16b93849bb30b5c8ea4dd7a1b2119a6e9c5870b91373e2c294c89b93161478b4dc1870a4d8a6dac4a10b99369e2d6916e83470d1c0d14d97871a3e126c2c0c1017e256a2a6c0c1073e12b42c9854d1ebe0f541a791b10fa935c62c987830f161ea43e5849b0aa216e26aed30f03c9351e2df8735244d2b661d186dd04560e0c56c4d199d3e2024ae94d0b889e1eaa5c0cb810aa23d4266bcb7b19271ef4ae24c45aaa64f0a37dce7320da01f2352c6a50df530de01494b3029d2e262d4942703c111be237951c930b16542cb8984970f4c740de4b81875a12b44564b7b8af22d3a5bcc3832abd2dbe14f80fb054d2c360808b0b846601f2584c013029a054c04a8fac95ff00bca464a47872e)) (q (ReplayFast.packedGroup 6 0x1f843c687d70e661f543d48593095a0e1435884b5258e19a445793d723ea0f442a6839d118122bea0883d10a9a0e744fd48a78fae1f84399878d26ba0f4415a8a14903300b44a347ff855203c2362c593089e129424c4135826a228226bc0c32a0904d609a802d09ae1ffc4538819126615ec1ea87d50fae3a7c39995c52b0e48c408e943f12e623645ed9423151e1b145304819826a229c26887ff09ae00b42568593103215ec1ea87d50fae20243d487332b8a561c918811d287e23647e1869f246a12d453091ad1269229e26b87ff103215ec1ea87d70e66210ea3e8a94903300b426b89308fff135c5204737856a348226bc135005a296c26b89470af6038c1ea87d70fc21ccc3c6935d1d0e51f49188993023a1cdca1f88af11d225aa39bc8b111d225b2372d3ed1201135e09a802d09ae15d42d681af128224f4268942b2cc658ec39b946a89af296c1ea87e10f1a264c9128a7e896b419c05d816f0d624b1c2958669081a127209ac135110e04d4446802d026a12d4ac485970b7a1f5474f8e850fc21e343eb873309ae0e042f3c3432479135e0ac8831070a3a1c91e811d0326069c40e44b5805a04d443884b52b12164c2de87d70fc21ccc3c68e872462264c08e84d7103223a442144d793261ccca3e84d709a2147691a887e89af205c43d816f1d4a3fe225ad589106220ac2c985bd0fc21e344c9958c826b12b409a85b3096a0c4a239c57b12650c4e26884c91b6e1c2c2d586b1291e149402990192022597a09ac4ad026a16cc01684b5099236dc38586b10b561b9423983131e9a19cc47a85e70ab215a426b84d902e62b542408f8b0156208a189c5b30992036c189816902e6208c05587fe88e716cc26488a71b5504d62d9802d096a13246db870b0d6216ac09a96611e9a229c47a84d72586179c28e84731b36291454345e7a03614aa239c5e70a0605cc28e8d9b08e63cae15e8d6688e706942398ccd004e35e46c584271e5523d6294852502e64062453c5b30992054466688f5114d59862d984c92cbf036cb1643138b6613241898ea50a55593e229922f28ab5154b1dc6b52cc158c652f8ac928fa252ab0ad0dd04c53c1e2648daa860b05bc2d68304896b12b42d984c90b5a12d47838db6a8230ad450d44b5895a16cc264802d096a3d2e3858db6896b2efc25a8151199a229c6d5853d0a8623aa522cf4b0fd124d65478a452b8a24d27eac4b30e413c1e268870b106b1ac47ea41358b6604d23ffc2cd1841187e0d894108bab1ac438543139a02140c00b852b1e0e354c01e861f062617543ff875b04060acc1668d669047597c04c8012902f205c41a8823024621baaead0dd231a099a25ac4b5155923d62a188f49e973d2c2138d8aaab71b7c11695d4a40b0e5c009937f0272072a42fd50f07420eac42f4f6d81864812523c4a51125132e2ec85dd0bb60b8c7b641358996504c6d5402d805a0e5c523858b2506523c09a813d2c8202540e54135a91e1ac42d584d10a4a014c2c5814925060e5caad81351611556e1cb83d2aa07165ca814655898e1952523c3972ab6291c0b99614948f291c016561582d24dfc0d281c2aab700b435885ab072e556c52392af03860f4c05385590a4a014c0334a478d6216ac86285290a56291c26c804926fd556e01686b10b560e5caad961503860f4c2ac852500a651b49bf562f895a58b66c28c88ac2b16ac358861b2ab714a4b18964ea4b73fecb328678993f361464f51f5856a23128dbc07b08ad46162598ab8a2eb1fdcb394fc189662a2a440cfdf02b246dc0cf479d85c6178410844c3ab6e219a0e0ce9d10c900b6b0a88a5005a1e74b0a8e910b6622040e0917525063f04449888f104e12bc26151758b2a54ac44c8893109a21cc4478381095e3d5c3ee87d516820aa468c887f04fe21a27add57b1d4b3c74a574b4187461f543f0927d0f1a41b20e0c1c111020e8c2ca802d0f3a5854748952b1132224c4478f570a7a1f84170878d0d3e58b48fa4881ac2a221a261c543098636aa016c79d1d22052401696150b6658e4261881f1132224c44783e9095e39523ced615114a5854748952b1d4a1e7444383a3112621cc1c0888116070d0c1e748818b2a2c0a3cec5950f3a5854748952b11022d049aa91850ab2155c449884d251a556a5a0c5952a561a7c5a088130f96300444948818f3a5854748952b035a211444093732c752206b0a8e9124b61a7c9aa9185218a05644404ea58f3a3a44b0a85ad243a3ac49e4921f29d24b14b16836b073602ec34f962f298e45d404a8b8a8f3b5854452967502924a0c2c596151d2254ac1cb8ea51f260f4c58484152cee14ac0ac81831102209c42688730f3a21fa581cf5b18012206422888110ee1294581567782921a7c35c96769d4b3a94b3a5677aa56496c1d18b41102a1e348fa525b8b2a220443b83a924b63002b3ad6152cae2c1a44dc8290a7e226ab2bc8270a7e2262b18c52b218a1054b188a46a3eb209c8918872960f16cc5834fc19f8247d28c2c397027642f4b2b50c58ab243127e0d1851f8159ce16b833495ab197456a565facbe004ab38c577113158068b99600acdf0e8c5c650cb899211f48658480a41703e42df402d872e482c016566d8d920bfa9d3c02b274d27e61d183ad13f1597604a965cacd718f431f85e49abb0efc6ae566989ae) (q (ReplayFast.packedGroup 6 0xb458f88b1161214ac3668a6096131104530cd8518f9291649e85d514352616a1f869c92e3354c6b3821d1b59211e2ec907e8adb15b4423496d8bba25ae2f08640918308b49e88069004a4e6a458c02d1dae00b446088b100d9255e867852a926b2f2c6df84e71b1923062d984c91181236693e8d7a918300b4036928f2c5d22c694780da8eb306c43ac48afa22e098a453c57911cd206e2cb8bf119451d6e3408b288a533a443ad86ff005a14a4a66955d0b6612b426380db1035226e6718e070326347240fc60b26a1206e58f962c8eb73a44256852902922ad4016955d1fba1d6c1c79639229e0f6c1da881b118a207c4ad475b9d2216cc25684c71b6e16cc26384ad005a14a4aae93bf07ae1d6c04a95992cbd1d6e016955d071e0724ad085590aae1d6c44d80da8eb71d6c98f80452ca5226e01695a1071e07242ab861b03c122462ac90c522a61492432c2650c0e097a42fc045277914a674885288f471e8c4ae4529805a3b5c2944849840a060c3c948478ad652f41be45298a5220fe2d988a6906b004c9bf807c906715e450b481f8b2e16f43ea8e9f1ec62f6c501481b895a1e8c39088198af22ae23d1cb81131d1d6e11796328d7700ac1c7824921d9188656d8629264a3fe22eac9850b7a1f5474f8ca3130514a6016838f0b5a0ed494781e1278259740bc95a1161200bc294822d206514a6b1a802c87f34774a3e4203871224ca0e0c2d30246533a071c1270a7e3d3c2dc402d805a2282020c44f01863f92016c02d008202ae20f8a9e8083080c01686ff0b5647ec35882a506be0dac1b6804109a21624b31852507f21aea020c6b10b6600b437f866304063a448fd8529095a02ac26480410382038c09541c1952607045208bd1126114a64c68a27095a130e2c982b517c90fe634a86d10bf6180416682608407080c54f40ab805a1bfc33191fb0155080e016870115a600b42d984c7095a1bfc33191fb2cbd07065048ca312ed00b60168a9e826b030ca81412b952614fc46d404181b6010464540ab81b602aa071cbbf217a4d5406d84c281ab1cc43ed83d481573224020c0bf0182255a01cc027089500b606a802d026a4c1c11680e3015600e40e080412996370c1c98265013222bcb2b403981c6035401680ab07f204d498381c10072010632d865d2cd64d4436c403988464c1c5bf822d04d6140c6e884b502562c9c147828b192a4cc46af8039104610546d4862100821e8c3ad8203067a361a095c42308b208e46ea90d52cd604ac6e544b587263b021fcc135005a035407183bf243a14a2055c4b5005b2dcc36f80d5026a0f0499885ab01c600b498390110d624b0c1fc80ab05ae4cfa055c697002e16cc05593050dae23d42ea84c90bfe17ec372c559255502ae0f88017045a0e4c2ea865d04ce3a5c055829110460c4c7fe93388bab164c0f895890b66131c52385bd1a761f5c3f087330f1a17542fd8dad107221341118c0c8bab08b41c982671d2e01fc154828b2a5a0d2c6a9830d10650fe609a80d5202208b4833964705224f3a0e0c5b3111a52da06ac5b307f203543858d87059a52249be8d730436357a06ac3f901aa04d407185b30e16370c29480db192a206c29f8543108e532c44d81c1109114a66e188352cad0fe606a81350d620fe485e8bbf01b6130c0b9964289870e4c41181ef015604fc93782cd04bd0fe609a86b10b561b7c06a839307f2134441a8699291e0c4c80287d3026e23021fcc6b10b561b7c06a8135260e00b407195890986175406d82cd07f20564b2b885f107e35a21fcd0c5240e14ac294861f082a104c4118ad501560fe49a545d581c64894b2b8827281621fa261c0e30b66207c4468f0681ab038c1fe85b3026a03542618dd90e15130e07185b3098e291c6bc82cd26fa359c10d8d5281ab038c1fe84c301aa00b407195890b661c2ca478159148e164c2de87d51d3e3a1442544c381aa00b407195890b66036c2638a470b2636ac64485bd1092206c3ea853f1d3e3d8443244b581c60ff206ac0e301aa0ff62d984c7148e36da06ac1350b660ff406a870a87fb00b407195890b66131c5238dab07f62244261889a87f7419c7ef804b1e350c4e268852500a63f4a071c02d07fa12d42ea88b1127a0c4c1fd838501c625fc7f38733131e1f5c5a743fb927a1b92189c5b3026a1754983869909a216aca4786b12022149425684c72586014c1898b6503e20fec9b9936f1e3213f22eac1350d3213441c985b32c8a50ac80287d3103202c409b85d50e1616aca47852500a623067c380131e3206cc1218b66916316cc1fe88a7a30a036c263962c906b16b40d7869909a250ac80285892b4e1f4c05884f32cc6593a1fec135096a16cc45383fd0e16206432a43fd877e16b426886df20ce4cc4987883507fa42da453c135096a377c01685b301aa56043858819128e0e14453802d026a12d42d980d50e16206449e83d4903304d434c85b3285612b4a5b40d59bbe16b40d784d107261b7c804948f0d62419c1e192c70a4a18b406a93271fc60dc475b44b5896a20642bd80e3131922be85e8b8a8fff0e8c1ce8970896b2064256857b07aa1f6c39887d70e6654b403f84b5077e08b42d681350726591c75381ef01761ffc12f44b5903215ec1ea87e10f1a0e1409a8ddf096a56041e8854d856a289a25ac57b07aa) (ReplayFast.packedGroup 6 0x25861d88d9691fb0eec5c448d781562b423ffc3a10ffd231e1908aca8a5b10ec29648c58086292244ac3b9169513c630484f0890f167c243485787422b9a1abc53106ad0006213800090670e4c94948298b3a301a410c57b0b711e8605d87a08eeb0e7c1d0895a805b00b455c472b895a2252387c4ad104119662bd83851805154619f8bf0826b25e4acb8a68805b12940164041894a2a2a016ca27026a00b405586ff131a1ac42d58041157104d609a8a26879f0d141c092b8826b0f3c01681352ca23a744c044d7870a3a1c0c9923c826b04d41e7802d09ae446c4c744cb8af256da1e7c3cf0996165c1d08551106616f43ea87e11d3e1e340e98159118a49c48918a01177627da2a8c4cb079e16ac35884d70aa22ad4268948f02b2149420680c31e45132e016898c879f282409ac02d1516164c2bc85bd0faa3a7c7b08976824323f485a8960823f36c48c18d52818b0eac09a403ba47242d44d2402d805a02ac46b802d95722a7c01d802d018a048446385790b2630043f0878d1456047c1d18b8d1bbe27da090c3cf073e20a40a28120879f20a41cf8774818b00b454f80c5118e15e42c98c010faa1f843d4878d0cb2047e4cf8a0107064dea062c02d153e00ec06285790b26047c60083831f7a1f543f081450f521e3442b8659056a3a0c4df40c58af2164c60087e10f1a22fc45e402d953e00ec2bc802d29ea051491280c52b020f3c46384cb0f161f2c2de85bf0b2a54ea265d12313ed0f3e0a28775024315e42c995b718021f843c6912314bd031601691190aba0e5c05081c3244a05140d783c31fbe419c5db87c702f200bc01884cb24b622bc2ef80ff0cbe1a9201dc03b018a231c48c85790b2630043f0878d0fae1ccc85a8a2b13ee2ba419f8ddf14010316062839f0af2164cadb8c010fc21e344a49123070a0f3c19f8a5f1bbe2a0a062c5792b6e23ea01dc03b018a15e42c98c010fae1ccc48c9239133d0316a8c80c5023f0e7c2bc859318023d7c3ea87e1055a1ea43c68659079e0cfc4de40c5873e54642bc85931ebe0ab445d403b805a03842bc81cd0b26113c60087d50fae1f843d487330f1a19643e38669092e2c9c01d8c21118a2464743952d0242047c04080c50e1e1caa610c8f7128e2f961cf8385079e0cfc53f48d385624a7a414c39f0af2164cadb8c010fb61f84398878d1052448c45f885913660ad46ef8be4917f0e7c61048299052234c45f4c21855a503a60acb370f7a4f5a5f8c38528f5235e37f866291a7021c15793de915b0eb445646598b5a19640c0866917e11dd691285ad028a235c46988fb066e0e041699149228e02ec407881503be1dd43c6815922a23de25e8c383182904ae2c98b270e3a1f6c09585b6828b16b482781450136023c813922f03bd05162d6904f028a2d6c917902717a12cf659e914697e302ec5934145872a05140e14be5917e3a0c4e04bd19d4e0dacb2d8b5c97974c1c34b85e496cb486c15d899c969f33146b18d6b0c2a35a2101d51904063efa59fd48926f90c8619088a08817009c20546898d1258f2417c82f0246216a35fc6bf29752ca679a928704c12c9e2c9916695bf0ba456f4b099aaa35a410d8d7a95af15ec59f4a618bf6521a522c5571fb1284e2ac85570a4d26166a994e31af1019e26888b1107e019a461c22f00f922c6013802309f120fe022804922dd207e7cd852687af0994432865e864300b41909133005a0c841eb806e8c9f22a429f893e8c43381c70f821f1be1110e6dc8d55043a35a21ebc3d701b600b47ee867b06420e3c2d9862121aa193c264844322064df42248a608887094c12886bb0c0259ac21e844326a253547f9855709051aee36c881f0db5193e1eb80db0642361456b462187ae20fa2eac6b51f9114a69e984e589ca087c69844e59a7e085c6ab44db804e55ca1ebc02d076a3c04190c3211dae00b2190c321005a010c06d9419251e0192190c8b1005a1bfc2948fdd064219ec27290d507ae4a3ca44805b00c24df441184d9217a05a42ea86cf0d9a136cb3545d59eea45cc86491872856250425685d5087e149c2ab85630b1e58042de807f0fb61cc46c280ec8bab11fc03f8c9f056636144ad95f114510f5e0168fdd0cf6139486a832111621bfc294838f229e51b49be83d7276a2c9ca7280490a561b2436693512c76218495183f7128258a44ac84ad1982175446144e5864222c401686ff0a523f742d984c7095a1884947864f0d9e1b3422384410a56186c66684fd1b561394522464f898e1884a44937d12e118869ee8c2087af2c7c0164321916200b47ee838f07ae0c84a44937d00b6018433d8621104606c40b481a7164e044435d46218b66131c2568c891b5635e45b28d531b62085c10f82751a7636b4129824904a256e436784470d4a4e9c5f0895914250c8601688b1071e16cc32786b91612427c56d8621008e009c01180251ff21b5c225820f0642131c2f085d905f62612584c02d1fba1bfc58f838f1162193c33d86b907ae14a42d98793205e52ec022861b276e53940328b0904ce009c59486cf0c7a112427e8ad5095a36ac4ac8a44965318dc2258ad5098d193e0168b1f11623f742d9937d28da19ec9da8b2704a6092412894e5009214ac366864f0896131c9a585270aae158c241464f8a5618349a890d50c9e43842b1916e964f)))) (q (q (ReplayFast.packedGroup 6 0x20248988a670b2214e42bc85bb0fae1ccc0d78931216a48e48198a41138e28243c085651601325629c85910af216ec3ea8809226229fc4a385790b2214e42dd87d70e6642d491c8c950586444c76b89ae992b164475b9033133931f606a8acd01aa2a6406a8595128655843ea87d710121cccafc92db2472287caae89e692bf035464a8acd154255d4669898f0af214e42dd8f9b18fa3b5c4af4cd3aaea263c2bc85390b761f5c3998f9b1452252416190b52226297264ac0d50af2325454c8fe512ed14362868496992b334c06a95750a7212948f285390af216dc3ea880922623f944b7895b0586444c64a4cd381aa55d46698fd92ac13de60cb8d8099a703548278cd3058625144c3827f1ef1334e33d92d71b0206640cb8cd321fe341a827c0d52aea15e42dd87d51012413c16192d723a62622827c57901aa55d42dd87d70e66444c96d4fe787763a9c0ee85571fcd40ce2bc9023894a2cf2809c4a520131a841ab4ffd819e50947b94fe7a0e642940bb8e730fc6008c0e2450d8a1a1df26cbcd9724713f961d790d69fb326243ea8e9f1ec629f27cdc3ab21ad3ab69b9837b10653a5e35c83b9035a0e5444a82d7260e431c42486a30bca05eca16940903e6004c17e823314912ede15c920a8f330e142bd859707421e642dd8c03176e543a698c3a107064aa2690c3410341135e1d982c3182d035655c802d81aa135c2d6802d16022a2a06ac5b309ae035469086638dfe198c46b4d21805a135c2d68b011fce16b458088a106423ab44f549618676587206ac8f701aa00b426b90110cd2419c05d85931a62558206ac4a512c2348426b85791f36035474b838311460aecae58a8081ab15e40c080bb1d2e228c15d808701aa03ba7cdc9611a4215e42ca85bd0fc21e347cd8fd907062de45c6833f10f92ec6266877c92c334845458fe4852725841498bb09fcb348426b802d1fca2a7c7f3c39128a13f9669088a11fb2251c909859515a53f66690832113d5318e7948c629f37489426b4d2189ae16b4580802c8e5f1cbc45d44d789ae23da397d2391151135e4c68f9b0dfe00b48fd8f9b0b66135c46b472d93da1c044e344d79fb212cc26b832113d61cbc94a85971a421cb2397c4d706423e6c4f584b30dfe4a543978733247246f44a34f9b931a3e6c2bc802d0b2e3f6425985bd0faa1ea48088669017e2c9a7cdc98d09ae2a2c26b8fe50642228c2bc85971f3616f27f2c5970af216f43ea8e9f292a3f6626b88a09f3712cc3ed873113da02fc04380ec9f0b202474f9459288205649ab4ea587723e1226bc02d09ae1bfc8fd84d71d4a02aa768c39701420b04768865f072e08b405088649f2708b481144d789ae26325b2c0c9019a004a26bc5972ac2135c2cb8f4e89af165cab08b650742165c26b802d0faa1f8474f878d1d0a07548918159017607b435c90c7135e301e15b940e83db0ee40d68397045a028416081ed22812d967528a9e89af3a9426b802d0dfe47ec05544d79d4a00b45b284d7180e300226bc5971f3655842cb87d50fae1f8474f87330f1a3a140ac84d71f263d3c35c90c69f37165cab08f2592621f5c3999239138d2d965b2898c9a3b54b447f4b659d4a00b42cb8b652ac21ac401690110cd216ac2cb87d50fae1f8474f87330f1a3d8c68e83a11d0a448c0ac84d714fe2eec4904d1d8082165c2bc8d1c96cb165c79295608f330e147cd8b65247a1cfc0cb87989e4b165c3ea8e9f1ec629fc35c8f249f931654ab04f9b9d0e0e145b2819924793c961dc87d50fae1f8474f8f250e661e3455183a11d0a448c0ac84d721a624927c9c3a122462482752c02d07660b0c60b8ea49f170e44ad98f931ce53a960168f8b131a251c16183b31fba2b4c2cb86ff07c2296c918873f1d3e3d8ca2c8ea514fd22b62cb88ac9f1700b4161898d1fba2b4c4a3859707663de474f94b11ec60dc48868a7e9ef315e439f90b52472296caae89ea9e9f1f54690ce9f1a4131f63ea87d71d3e1ccc7b18c7c9e9b19a45934a398faa1f5c74f87331ec642d451c4f1b8fae3002783d19710c93c061d2820129dd09f605d9636805b289c0168fdd04fa2b4a5f4c59717d12fd6256881a915b14fc5fa427d957222b4016827d064222844f58f69131a228425989eb0dfe0b2483d8eada52a251ca8f872e84fb0eb445686dd0dfe00b4756898d244a498458f95db14fe27ac05d8a5b089e1294337822b05560e1c169827c86370d0418d4ec1875a1b74a764eb7871e0b148a748ad915a2ae2752d08f0d72404a456c4a5144e00b44568fdd15a53a5e19089ec9be303049064dd19f46070a6d4c5931b2f1ef4ab04d558cde263a644cc8913d934c63ea87a9164d34867b18a7e9a3b1ea474f81ab089e125c20685250a5613340ac877d06b2074a08fcd6704e2047a671d59714fd047e08f8d66993f18bc992411f84da047a64ac96517522402644c7332472251a63ec92b2472270240fc81f0a49308647c853f158d301e3eb8733129e48e447f48ad8af222b241dd3491076022c42c4c018b2655824afca032b2e257a5f8c4b310492ede0c9906e906b3e1c41a43f38e020fca5d5c6ff2c212e361d1906c97130e9c94249d18b1252ca303c60713a12d962bd95c6969703845b24b27894a2c9a573c4ad111907061c481c0951712b45234a4985ea4e9a4fbc5311755) (ReplayFast.packedGroup 6 0xf0caf2831c83730f0c0d786df045a4cc416080cf0f020c74ae9829c824300ec0be86df0af2035456585910a7216ec3ea87e11d3e1e34ab786c307260484116898d1116251c1c2937b14fd048609089470af2164429c85bb0fc21e343eb87b30e661f540dc8a27158a1a642f98be48d8715e42c885390b7604ae3eb8733025517ce0d785f30d864c42090c5790b2214e42dd87d51d3e55bc3f0878d11a6257201dca9f02fa048401d882b0e0a579c07080b5096616cc2638c62905f2e9c33c862f2bb120ae01d80e119a6231a09ac5391b55048601d812118fa25dc2bc8539096616442dc87d51d3e5282090c0e102fa12cc2d9870525a500ee090817d01aa00ec4158135153614e441783950af22a6c2c885bb0faa1ea42d783c3110e419c9e0844f094a02ec063849b263e19a40e192c70172026c980966c905f15e44174135905600ec090817d01aa21041ca8a990a7204d416b8bbb16ce31840288fa5286504d62bc8134908315e454d882f8b2214e479285ba905720ac01dc03b153e05f4af388a1072205f441788410af226347cd8a26905f05f406a83910b26558441788418e0a44d2417c7d51d3e20b65108f61131900ee090857901aa00ec0be80d5105a14e43828dc2905b4c6478d403b9532164429c85bb0fae1ccc01d893086a33f7c83395e1212a070a18ac3a5062904860908351105603544164249849249ba416c5791532164429c85bb0fb21cf44168d2114cd20b60af8a6690574fbc0be40c5894a03121a8c12102fa15e406a882d06a20e5c41585910a7216ec3ec873d105e21dc436815f2b2e25844228883078616bc5da482f8af214e4417813490570d4444e882b105f02841cb8fdf29ea57846e8482b8af212944ba43518af220ac2c885390b761f5c3998350905b45c40be412b94b648c44a3412182fa0484095955d110a1b7c1608832825704ac54f46c38dbe0e4c445822f077a0b5c0d7823103e207bc3619427258e45d418e43fd9f3625e2095c1210256402c0be83fd27ea21321fec5791f36219a095c12101aa402c44e412182fa15e409083fd025620b42c885390b761f5474f888503da02ec0678fe112f120b606a8a9a82570e5c095482b8af236a4416412b857e20f2090c17d01aa04841fe882b105e1acc42092c70cd222140be857929ea010483380bb025521064af882a905f05f41de85791472579c1a388411f36216a415c82b068e28fa1fec579105e164429c85bb0fae1ccc1a8817d109e1c141fe482f82fa0354497412182fa0354090882f153622142bc85910a7216ec3ec873d072e0284440895f8af225dc7cd8a0892a3165c70095609227030ca7f482f82fa16cc4278705098e2a2c720482b909e2272090c17d01aa20ac2bc85910a7216ec3eb873302424fd41a8ca41246224c20dcc1a9099e4f540dc812506a120ae44e884f153104862bc892f0242213c2c885390b761f6439e87d70e6620bc41590b5108120be7cd882f14c904862c885390b761f6439e87d70e6604847cd8a6513e2048c489492f913a30042bc87d70e6620b4427c38f058a20f6382908e905b24bc85a8a3e8aa308cc75244cb938222fc50142e1870627ba11ec5910a72300a0becad312be05f45bd87e10f1a0d2492a417d94b2257c2bc90210aa214e417086a112a220b453f85790a7249ec3f0878d0746301c16b8395035a15e429c82e10d3e3f9441e83bb21263cec0bb817d0996213c351942d05fa4654a2f823d149120b62bc853924f61f843c683a3180e15e429c927b0fc21e34416834915d125464af85790aa214e417086a114fe257c2a885790a7249ec3f0878d0746301c4af90210aa226ec2bc8fe50996254464a899e85ff0dc41b182fe937715e429c927b0fc21e34a8c8349171915468108a5912be03547f3855113761e2c3e5913920d926ee4dd89e68aa315443c587cb1f9115462a889bb870657d45c64551937615444854fe794b2257c06a8fe7214a1e2c3e58fa120d942964af80d50746301c4f44fe79fce1e1439989432472279a83fc96f234e27fa836c57920d93f9e1a48fe6a043257c06a90210af22b2c29c82e120df1a8453f506dac4e49ea810c8a114b20b5c4af83930af2035456585391fca0b8493d869f0fc21e3481080a1267e4e8c836904f115d41b61c9802b131a222cafb9092a04315e429c927b0fc21e34810904f85524a7a810c5790a7249ec3f0878d074645fc3348fe5209e0d24810504f8a7249ec819c7e10f1a234a810cae9123243ac4804fe795d225127ecc78b0f96558252cc95f0af2035452c853924f61f843c6966f14b5296625285950af216f43f0878d2cde29626fdcfa3294e054a274c75902a50c561a0831488b7057c690435189d20d4422d495f92be37ea7c5c6a1233d37ee45080d51596334e29c84b30b66131c6d54c7d81aa2b2a4afc95f15a5299629c94a492eb25d48108a6492bf257c54f4a39858a305a4afc95f01aa28e4669857914fe0ea463e8cd314fe0e442bc84a51bf6473c96b4cd3a0e632547c5859519a614e48198a2699a71654b139033143d32560678fe698fb14e4350925c947303542bc8acb1fca26324b3c7d70e6642d451c896692bf257c63e8c95154214e42c885790b761f5c39983b5129242d491c8a5d13da0e3416283da992b31f44af8c950a7216442bc85bb0faa)) (q (ReplayFast.packedGroup 6 0x1ddc4a38fa1158a40cc59b47778af6577228cc8a114b60f1c0d785b3005e29fc513839d056a146437f88d70cc602e492585af15961a7c35785910a720d3426684cf158a162432586788a330ad4741878b0f9636a45568b8115a614645ce89f7128e4a9c562451995964c743e3434d867e057c28c87bf0f1a1ddc1a64e41895a4142700c4ad24c537463da8bd09b53150c87b4d5d87423a82389c5ab20221ac4a4087129a431bfc9c488d6890b0b4c1d294d3090934661d5915899a7162478b4c9f95ba1dfc75a4c95a32632267f185d91dc531f60b394a698c70b4c10092ad02c250d2603c3f51ece114423f943913a1046e1b0811a97fb002c003818e97e7323c2458da096e3403c35247c380961f0c5b84be5a0021fa25dacffb1fea1a725c3c05f00b2004a5add5e11f6d2626003814c919b547446648d3a43e42f48134643a05615642ab81e103be0da40658643204d04862cd81208cd70e1c115866a906b032491447a186c24e823bfc2dd026245ea3bdd3fd15d11d9e760880c89d715fc16b908905fa047434784ea8ebb153c28b4235846a3b8238bd30126151c4ea1588f48ddb1d9c7d7467f8bbe19ccb114305860a487a336c37105b64942114c44f0cde08a2335c66f0efd195e1dd93b08baf0b04116917685ab3ac4910858f0f4109d6160822d17690286050902716b605ac41a427382720712114c6dd099e1dec37641eb87463aba086c2d3066e3e5a044c581170d020633d95d0806f195c7c2400585620e142d183a30dba0f444c487830f0a1e2446995c11d3e20243ae8081011251640ea91d32502043401b866d0cd609cc13a8717000a1c4c188867f0bae0b540f5834304512f368fc813d2362069a5dac3ef077e3ff21dec3bd29852ec602b8012974f0b5ca294b9f825e04fc0094b8d9e8a1acca4086d496f71acc1e082c1045a578c19792c306c20b747834b27a58647ba579c5a51fd1127e287849e95b31bfc8944a5983de004a524cfdd159528e62d4912e93e3168c0d586dd17624a32464c33d068623224ddc58309f51d863b089b78f06267e1cf82b1067a0f2a4c4c3a30e7e1ccc68c934692eb0d8c11992e69103220420c49679ce6072218cc6a1063125861cf833705a62bcc079495f855a0cdc1698ad892bb477491c492f855a1c32495c3371711234e2c0952c919b438413348818d062202445ccc509c635a2440c62d1e3a0a82181c6010605216e38191fa8f0f1ac4466431b867e0ac43c3831a909f0d1c1f0484186760f861f090b4907b0d1452d482f8e0a1acc41e8f452916193441747698166516c0c3462f8d664b1c5b3862f05ae06bc1de86df2279107e29c859507521a8420f854f24b917ce2bd8fe4805f00bc55c441fa262057c7c542df8dfe576a0d0c879010626da020ca49007708cc009402f805e00ec20f804118fa1bfc9c485390b2215e453f815f21f20cfc3ec873d0341010601d80d5159615e4020898c816f00a405b412b81761da2079c383073e564a020c4a5105100ee54f803b005e2e7c017803b094a035456585390b22251c02086ff2bb617ca020c02f128e035456585390b2200ec37f857924c20e3c45084b30b7202143ed87d90e621cf4079845b0552423c53f403b805e00ec095884112ee035454d815d0a721bfc2bc82df14ce0e9c0208a549083263425280d5005e2b2c29c859707221bfc2bc85b922063d3a3d9c39122691cd66c2886685bf1acc7a282df002d04ae01d8a9f01aa2b2c252812a8dfb3d145b38c9f17750b7e33482de82574fbc29c85790b2204ac2dc45f38af216e43eb873317e648e44d743e18246437a01dc0d52aea00bc4c68acb0a72057401d83e1094a16cc46b86ff0af216e452a87db07360eac1d78731145217cc45082c31e0917ce94a89ea87c300bc2d988d70dfe0f84259914511410f8601785b311ae263406a8acb02ba14e437f857914aa0eac1d79133145100ee01780d5159655d44c6815d0a7215e401d84a50b7229543eb83af191100ee4c6815d0a7216cc46b86ff0af20e3c2528a5507560ebc01d82bf145100ee52a839b211e0f8452a83af00750c5616983148a1b0edc359949b22050b7e0d585910af2113c25285b914aa1f541ac87a90a1907b62528bfc82fb0aac9fb412182be1a84761403b8b7229544b383a7125500be36180d502fa00ec0178121159616bc0f68b01151614e44f588a10576021c39a41ed944e04d645f89ea8243035401d857903da2b2a017c57901aa00bc3c587cb10562b2a017c0d502fa00ec090802f07860e5c0d685791596164429c85bb0faa1ea409a82df045a556c37e929f05524d842f980bb164e19a497446fd872e06b4aad822d0b5e0f0c3598f4105ba4b1c37e92c3209e219237ec0a7012a509c6ae42df944e0e7c8918a5b05be0d447418a7e86a30ad445042df8d662eec5b38c9f258d04d61a890670d6602ec7a692c6805f048401d817d01aa00bc06a85b31596131c5458134805f00bc2bc81ed8b2214e42dd87d51d3e55bc4c6402f8b2655843ea8e9f0f66287c768867105be0b0436f83bd0d6607b406686fd0aae00ba3d9c5932ac21f5474f87b2905716445e642df85be26223d9cf61130d0d461cb80a106a100be116839701423e4c06481cb005e1d6400946c38b263f62090c947024203545658b9d0fae1ccc91c89ea8be7) (q (ReplayFast.packedGroup 6 0x14f449c4b37981a0ac60318aa4826b02045138a9f131a04d498a82b1073e0f441c28946826b02045138a9f131a052409a923315563db455bc57715892aae562853f11ed04d62cb839f0642030c0ea8e9f0f0604d2479ce9d158d23965cf830091c725dc156894e91a70e0c93f48b782c22952417cbbb292e2d9c417856704851ef619e8b888e5f0aec04191c88d1712b42cb85b926b21f52288c5972abd124e28884928d1321441658e5c8c5f44c4350880f0e36121a040c081144d0d6e3de922284fb09f490f41c3835e53a41cb81d91d624f04a0d96490d12070c1be92c71ff643d218fc68b05c502060408a5a85c312b4438427b895a20da13cc7971a65021e8508f748103021c04093ef153d03e639788e4810f020407c862f05c22b4c1d68595063e05641da8e99010e0b14154838d07be1bfc9478fa7116e1ba413c880f10221c6c3b2924f04f629d218fc3b51d3203ec82a427b93c219bc78042798b2a0eb437488110eca4b5c53d820104f209ec1ad80bb2bd20c7a45bc08720de0eb42ca83b51d32021c162838d07be1bfc94792d70dd620443b28a7b1e02279a170caa10b661c2c170488d8d42299a28ac53115250b8646982e10cf619bc0558a99152614c474044878af606a4267853106ae121c28a462f8c5e2b4c45083b523961bfc5c047778a62485a317c0810c5e2a823b0ca930e331c64542462f815618ba24bc3b502861a6492392a10fa64f0403442df8aae3f349f54121a26229a207cc08101f2048424b82df128e125c3b091af1d051d868d7802f156d125e46d802f0e5224c2090c0f90102048437f95db010203e405581218242125c317cb811109125e5508121871a048447c88a90a0a209489c85951596125c4538761228e1eb44098ef511c5125e89c86671d22125c98491431172402445b4121871a00bc317877722720d343338acb092e451c5c0880f0e3629fc09088968eef18bc5c088368c5f00bc1c6862f069a2522317c02f076a2b2c29c8949182e3bc4154807f114612b46f84505869a035224bc3b529f248621a6c58d20ae369c0e440f981f21bfcaed80aa8637113c9168505092d03e604080f9063623da11bc56f046d0c6e54f857b076a0e3433d83db058a2b4c1d6866f228e45fc6c0880d03321ccc0dd838b13d503e6450831b11ee030460884ad0dfe15ec05589eb118e14e40378e41055203e218dc31b005e20945c08e8286370c6c45183ad0cde451c40987cb104a164c2bd882b166e3d4c56588972996223218dcb8115a502868b5911929d204b42ad80a08103020452d42e19f4e05161c982e081030204513408787760b5c9d84081810e02040a2823da0ce3f7c063805d205505160f381451d22251c317839f070a0d3411e86ff249623dc53f8acb0d3e057c18d423d91ee0e142bd839f14fe2b2c19f823c869b18bc2d786df035e1ac43e38ed111ee16cc1e38663073e29fc6fa8ac4828b05140f3c02f11ed05162d7839f078e06bc2d987292a32051437f86631a4202e492588f714fe2b2c77089470d3e0cfc0af85910a720d34acd84cd158a1624a6041458e521ddc0a2839f11e622ac4a285910a72079c7d68946828b1ddc2d786df073e06bc0a286b10f8e5464768894111e606bc36f85af0f8e1ac476881450c9e592a479c2ad12191dde60a839f1dc2265c08e87770d324a842c9839f070a0f443c587cb0af623dc7ae8b9d0a862aaa3bbc38507a21e1439995390eee16444f495fb11e53b8615689ea819712ec06590271d6a580a60ac1af0dbe16bc35887c71da2164c5628c1511ed3b4679b94cb06263b0e80c8ff29d5f05dc8304ea194fe44c44a14081878e02ac0408ad29d1b0cf45404e83805e23e25f1c22f206d2ece34c8b5189aa04dc8024b2189162c8255bc595115605141ca913920722ad4a9c902311cd190e75c91cd0136023c3214081878e16cc385808091a7017446949d5859621446b947db8af6248a3dcc5312b391d8625988e48e6f00847d4472da8323e7a380c6a122621ee4927451985620cf40f543099fbe05948338bbf0b5e1b7c0d7858d21a22ecc03d857309ba17842f186a92bf9021e0438a2684630e4c0d783bb05ae2f8c99f82312531021e52d808711410b8634c94df22c61b6c36a82db28e5021e28c808705c20f1c2d983090dfe1c045698d21128e492c53f83850d3e03043b045478a622b12184c2b50a32021c17088c7073e16448f3894685c304ec8e69297014e02542ab902b28de077a043c8a114b60ad41cf8519078e16cc04382cb05c21bfc69080b91e3e29fc4f58669070608ac8338b5516a235846a580bb06110b861709097239a3f3483342e1aa321cdc3c2873313d60916911894683cf54644a08f5c810f146415a83c72c260b842a3872d04562adc55e85790966021c4ea813b258a0e5456581c71d72164456485570a6216e43eb87db0ebe1cc412280ef03ce02ecaaa82fa93ab0f1c4ea872c956f425c4eacc111295151eb0982e1056a0e7c4ea8547258a0e5456581c7156a16447af8f5d096614c455b4547aa321cdc3c287330a8d2756b0990972a321cdc3c2878b0e661f2c7418acb13ee252c2bd8e8d1d0e49b44f2811d257e2752741d5190e6e1e2c3e5964512820f523dfc69926f1146647b88a10a320f1c2d98d210a32296c5138ddf073e0ad456585910a72) (ReplayFast.packedGroup 6 0x9a45d9930e84d32ddc34c83bf0b66419c7538f4f0ac250a413441e585ca03cc020817f077e1a640d7937300a205e61c9822d077e06bc09b80d101a64c3ca83906100564dd209bc22d03c901462c4840102963bfc27f95e127750106020817f22722fc2020c04105ca03cc6098050822f51c43eb405185ca03cc0bf8699008204dc02891ab077e16cc08b870b2c19045e2c483f52b4e56c42b0856b022d04de2c481370802052c27f8561160104de06782d71d5e50ec3e6801280a330540bc404180820354017870f15961644453913902fd01060bf9139026e0b3c0bf82e501e60e3495987d3261e419c17280f302fe16cc3e98bc10d320e34959930f00820efc9f590c30ac64b540c580af00a21d8ca0283711dc904de58f817f0d320b9407983bf0b661f4c09b82d71d5e50ec861930f26ce004c3858233053a1cec36a413782fe1f4c2c4869905ca03cc14c836303ca4c3c26a8137105d0a6617280f302fe16cc3e98bc10d320efc95990c3261e4d9c78382db0e164c0c14c92fa97831a641df81af0b5a532c5a880b1261e3bd479b47d38d321f4a020c38d077e06bc16b943b17820bf4a2f804092bb1a5c6ef48a7805e229c4ae4bf18b262fc26efcf01258602e258fc2e51e2e03ca0bfc17f03cd0a4e34992ee82ff0a4c0bf8ddf163d3d36351942c84d316cc2648ae71b6d05fe0bf82931b0e2dfc17280f3077e06bc7a68b771d760c847a980d101a60a241348d5f042e35227a9c3bf29ce07727a6c29302fe576c17280f3059e428c58fd5391b8505fe17280f305262dfc0bf83bf035e08b41c98ebb2662079406880d3261e09a4a5f41e5877e50940ee417f9ae6361c11382211b9643f46a44179819e0efc9f8817f02f207943e6ceb519290b6e122930306e20b6c9b582a28533550c981429385ca03cc2d987cd05ae50ec33382930e1616bc8338b6705320ef2149c2d7077e06bc1c686a3285a2f04a2f82fd1ed600ac14981dc8f9b2c7c17280f31e020b940798c130b5e1f347a0cf4100c93c0634b86930d923c0258fc2e501e616cc58f91ab0e152c7e17280f30b663d3458f8f4f857e1c2a58fcf4d05ca03cc167838d163e1b3ca28946d21fa50041804b1f85ca03cc1df8f4d28da2c7c0ee90c3051200942944b1f859e539c0228b1f29ca0a242944ee59dca0a9a7a6c2e501e616cc379870a9e8353949c64f3b895a2282792c69f090d00ee01d941e9a5734ac2898e5e9e3f0e2c2bd81ba97e300bc45390e512bb16f44ae87d68e1f2fc43874f1b95ce36aa78bc38d077e0f6a783c3712bc93c0696192c69deb114c0f24b77819e0efc0d782c1045a0e4c87580a525c22dda750c2c1045a0e4c9264c95846640da60ac4d128ad2e76451894911e748544f645dd8566570a122c5dd0bb21b1a079c8f701e60e3412286ff2206020409a8503031226340ae85391a0520bea9783008c9319243304245826a14e40798a2701023a047cd8577105e0ec412283fd299223ca417c3ab1f3649943a988130aee15ec9f7882f0a0644e4471cea1129520be56493a914ed0ff61c686df105d03ce09a8a27010203cc47b802f07fa1bfc4c680ab0756499474f8783153e238c4a383850dfa267c53f48e3931a0eac05591391dea2e721fec3fd11c626343cc894687fb238c23983fc91c73a4401740f3826a289c04088f7182a00bc47186ff131a02ac1d592650e9a3a7c3998783153e54644f5894701e615ec0de833f105201fc53f84a1238232547a248e391c615ec5f48473121e3b841d5953d2add238e7cd88e2982b263447b8f01227202ac60a4f01931a0eac0179139182a3bd454f8b9d973a29fa77ac6ff0df930561d592651d3e1f543c18f9b13ee54fc45f89e291c7238c41587e10f1a53f44bb495d8e6603e22a7d50f02c229fa122c3ab0a063e6c0ae854f02ae1a7c869956d1e7504d6565802d826a091422c802d144e3a0460a86ff1dea3c04919894712ba27aa780c8a11ed227aa77ad14506410abe6c288a0848b0abc7408135144e305412286ff00de0b141548ef50fdf1fbc4f54ef58dfe472c1db838d00de0b1488183ab01863d843a8876513da369c540424595720c842cb909711424ccc4f5874d0e66091260ac1351d02289c7ee8e9d15a50abe09a8e81182a0aba6f9c1d31ec605646f98a7e982b289c60a80d5235e3f7433d88f71dea150c7808aaa9deb165c77a8f6129963a7c55687d509523b442dc4ef58dfe165c983894712823d843a68e9f0e661f542dc84a915a62b1455694031fb61a7c4f586d921aa59aa60acfdd01aa46bc06180d51dea305429f854311e63c06a658aac9deb165c1d581d50ea6204c920857b228e2522768c57b128d0abe09a8a271fba0c8445089eb0b2e4ccc3a6873324460abc89c8946855f0abc3f784ad156e308440d4e8380ba2ec2740c081131939762ca84a916791efe08e87be920348544804df5a4ce37c60318aa899370eac9208fb90176326a6d3c22b055646fa60ace9d11f52fa62bd890086db456c0844135944e020409a8acb0dfe0db44c680ab136f2ae451d866917d10db637f80ab0dbe1ac42d58f65054a28ec1b6839b0cd23b444c68a9f14fe30544a383851ec23a7c4db4c15973a48cc190921b17b227aa5cec59711ee2aac19f815b24e2191474f811d0f0602b407989ea826b04d45654b89927e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab2028c051121e014432785971282125c2dd87d52c4a19d433f8acb0dde0b5c3a583b9221a272a3a5c2d707661c3e88689ee8ddf165c2dd87d51d3e4ab44e086dd07f919fe33a864f00a2165c4a084970b761f540998667137e23644f746758c9e58940288497138e0f041c69155055212b405f920a80a319d41e0864f0b2e250424b85bb0fc21e3495a92170faa3a7c0708051159624c4956838d0e0a455453f865da8962d9a24bc64f128219fc24b89090a6214f448589050cba2f6c4884497ac4a1a4c24b8acb0d5f14c44f1449782663f746ec84968d272f6c4f6467fa42a19d433f865d171119fe5658531127d19d63279215128219b65ed89488c9f193c09f89008ccf1ae4b2c465da60e1ac432e901080a34c1c358901100a2197698292c28c9f04fc4a7460f85fa00ac17f45f3a9324ad22a8d215124d125e7f589b489274d3c43f446d895a43c222dc16110ad0d6e15c87de82f33be40bc821085ff0b5c89d8b9f05bf06cc2a842dba39a425c059945b031d04fe099813f03433dcc0b581651602158c1f780cf077e01748158b0d007504fe0d083bf026604fc99181ef20ce03440698b9f06020bfc87e86d70db61abc3779391059e0a7a0f7c69312b904fe099813f05ae05b489d922101a22e7c0d3413f826604fc1df921d03de1a5c16d90fb1b0e352411282171b96233c6af413f825e04fc0d290c285b706845b9425d9d4e08cc7ce41ef860200940fc90bb048a1b5a0d0c3bf02663a64af793e90266068475c909705be47320d0c13323564a3c1df91cb071a06bc2d981ef25c20b6c49e8a8b098e02d461d88a106b60974494808503410d6e41d8aba85b70efc1c681af026646ac94791cb03de4b8424b894105b6097453f42dba3562e7212ecacb0d420ea4aab801709422b9c36686c70c66407482f852883df0efc74c838d06e208cc14281dd02d62e7ca27413391ee010609982e501e607bc37f825d005e0b6c02093730ace470405542db819a02aa020c133005e0104190818903de1bfc099825d0082231c17280f30156263436f83c11eaa0574598806d254619fc96190d525f109760f786ff02660b9489980f283df04cc17280f3005e097406688c70a721b7c0f78b690f0107be17280f3026600bc12e80cd1d2207ba066c6df07824cc41c982c1014a0334ac1955a83df010417280f30266557446383210a7206240f782a906b614e45f4882b0fb21f8439e878d253e116c4b441ef808204cc1908189118e14e417280f32aba09740f7807f05b60d6e0ae8d0285b72fa441587d70e6634744bc41ef87820e4c116958304ca219412f955b0cda07bc9f940cd872608b416080a505323a841328865019a004a12ec13305ca03ccaae85b30e164d142d982e501e604ccaae870b008211b412e850302ba0624686425d88da16cc17280f302665574017870b118e029416d879904ba44e434c8dc30a86274449c425d85b604cc01782e501e60b041c9822d014a099412f846d0b66557438584930b1a0d6c12e960c89271e644a0864f0f32565c49442db82660b94079802f014a16ccaae870b05b61a644e8960c85b704cc17280f308da557416d43fd835616ec3ea8e9f075e45fc92e8af5092651621adc2990ee6016498f41498aee23b2099c1e700820b94079835b02661bfc4c68149015644e43b991fb023a23dca9c8a9f15960d2433b414982660d6c37f839505ca471c079413391ee17cc1ad81490ee604cc89c846d24120e540d695390c1e0ff4671460f80820b9407983b905ae1a8ca16817f0466004c87f91a48be70d6c0a4846d05ca03cc74b8597153e29fc69889ea87fb165c2bb953f13c634c453b414991ee11b41ad8149159646bc45083fd156e3e849538a7f155a567c3a58da887fb14e47f2959715a60ff453f414986b646bc23682e501e63f740a48e97156e29fcacb853f18422f6c44b44dda60a17921adc04105ca03cc1ad86ff131a137405591fb11ee251c4f58a9f159615ecab788290e9a12a43998aad1fb63c7c9608ac489bb0e348e3435b91ee0d6c23689470f322a7a236c04113190d6e47b804127de0d6c4c68acb128e17cc569435ba7de2b4c020898d075e165c4a389eb1be61d343998fdb1e3e1efc56242db94fe2a4c1d3815b23a10a6611980c908a6024c03e426989763d9a066c0cd0cd9079677c939102f318cc29541378b8219d2028c5b309923c6a020c13700820b9407981e716ee0efcaae80ab0dbe4cc40d7822d07264b844ae9373064205e4028936682f30efc0d7822d07264b84aae86ff01561b7c2d780b926d2492c998865d03e20f7426e860f08da099a09bc2e501e605e409b41b986b6208209bc137114244e44f589472446020c2569444826f0b94079813702f305e4020417f85ae3a9401582fc82f346ac60980aa826f079c17280f3026e034c333859302f104de020813700821bfc17280f3077e472a0bcc947158a228447b89eb010612b456b4137a0ce02aa020c2e501e605fc34c804103ca04dc160817901a63d020bcc04105ca03cc0bf81e5026e0b0406a81af26e63d4a09bc0d50b6604dc0dc90eb035e4dcc1df8393045a4b849b5955d0d322d5a09bc1af26e61a6409b80d301a205e4941953682f30e4c1169421249a05e209bc1af26e604da0f2c2e501e601040d7937302fe1a641df805103ca) (ReplayFast.packedGroup 6 0x121e090889d13ee1f5c3998037107251f443842d5890e0b54317921513c118be16a8121112d121e49f82d5824215dc16a86a7090e51f439987d713ee2b2c947854f87aa2212243c6750b2a02041df864f0dde18bc0b692210a9e1a7c565859513ee3bcc243464f806e4a3c4369215134918be01b864f0c5e48544d6462f8b2a00dc29892170c5e268a327c64f11391bbe01b8acb10da1ddc4d24675806e19d439987d70aee1bbc94783d511111bbe01b86750e661f5c4fb8aca8d4f0b542bb81210dde15dc01b86750d4e1ccc3c287d707aa49a442c46ef8dde04a41a187408ddf0e8c2bb80370ce62e644d746a7806e21d490a89b28ceb51f443a920113650b5616a81210be7252c33a890e86af55944c942d5961e2b2c2bb8b0f0b26145c2dd87d51012238c16a89330aee2c3c2c983bf0a2e16ec0b69221099e1f543db88091296153c34f86e729ee12241ab454f9ef60cc216ac90d006e048416a85930b760cd63f0878d24d10b564818831124a153c5bc4121847a068409082d1877617ca090c12103421a9c16882d50d4d0b460d4808105a21bbc54b8335140d1bbe90f80810df21bf419b86ee8dfb48741b4816f243e15ec3a0811d23d21aba37cc1a9143a279453c82ad12c203ec5aa42d1810206a437c8a97140e0b444e146f983521be45618a7313be257c50c46f9958e1b04377c9b91d2a27ea360d1311d26264a353c121127d132e9478aca824306844a382d5010251f439987850e7e20243538121243e48940408993099616548d1869f0d821abe02e90268d4f0204a3e87330fae27dc3c283890242288c581467f806e365c4d646759072450c48c449b8a62129422785b70faa1ea43db849b26b6493a0f5c33703d509f6483827d121519ce01b88708c9f164443a862f10d5145613d85910a29153e25688308a2f14c456542d586e206a40d0854f158e145c4f0822b0cde0aac16a4517958e4a3c28b80808a9f0dc40d08081251e0ed42a785f3a4424ec402e82dd204d153e56985930352153c53d89e70ece57e22a7c62f14fd145e4f08a750cd62afa28ac5b70faa1edc248c6f9249d0dc60d08a26866b0dc4aa542d1952219ac5314281866e2f42090c593035202040909221244a05b41dd80bb14122a8436e83ad0cde1bac406880f10221c6c3b289c70456534c14082d115322a4c0ff8f25066904862c9808103522824090921d07362a8433784910dd504865508a0903520484248c80d138e3b04533437193863b045314121824257e216dd147122d0a4e3ea8809226229fa0bfc2d722761a8ca16930d02fd023e0b08700806f023c17280371d01023e099837126820b940998371006e04d428182931bea0a4c24882db05ca0dc401b81350a06023c17281350a62289c2c88515070649fc44b449185b60dc41728133006e04d414985370a6212449338063139d12461728037026a14c41b8850313c6023e7d0808e85b70b940998371006e289c09a8503010242a45d384910a6e14c494582db0927018c553437182660dc47d3894086e30a4c1b882e5006e04d409985031f4e37c21b8c2e5006e04d4149853106e2289c4a38133027e3e9c44c44918756153a1b8c2e5006e289c1d58133026a164428183710a2e2eec0ac950f03a63a7c3c185f30922546424944919f4e12422f9c7050df9145e1728037026a145c29881331f4e278228bc3710a2e00dc5138f6d1391145e16b82e5026600dc09a838d29be145c4fb89e28a2f0ec416b870f0fa90dc61728037144e04d409983711f4e1aba249cee107a10dc61d5950f02c226f2149c0371226289a13fd341128104fe353932c811f2b2c54f89eb00a21e0c74f92ad092500de0998fa7006d014695a88a0806f04fc4c6813300a2023c01b80b305263ae42ba8acb1bea09fa149c13300a202cc01b808f15960a4c55b827f0a6229fc2f9889685270144099808f016600dc56585110d5e09fe1d0854e816704ec1ca81ad05ae0ee47a6919481374ea453f4037811e0f1c0998051246600dc0598ab5013502ce85e813b072a48242c6943303960b3c1b8409b87062a2ca1b82bb114100de04783c70266014409d867324663a5c85e8597072a144416789ed006e1f542de867f1515023e0998051072a02cc8e6808f0136513402b9300816704cc0289341027602cc6048673159609fc28a851684ff0f0436f813b072a06b416b8895232a502414940b38266014409f93410c9e2b2c05982cf0cea1f5474f92ad154209fc53f467593ee2a4a059c13b2b42425ca2d80b3174e063c945464f8cea193a33fd2090b1a50cc0e5837186d20dc49e880a88ceb04cc0288e9702760e542d98eb92b42425c1d9928b0ab2155c87782f706e23f3401082a71db62a2c26381f91309193e4428bdb1541145e2cb85bb0faa3a7c28b45118aee278a248c9c30a622712188d01f1d0d08ee2cb857b168216f41d0851080a327ac33a89470c9e250402888a1158a165c2dd87d70e6646acabe838b0faa124454f8fb9055208ec569827f062229fa248c5970b761f5c3999559023a1f5474f867309223a140ac8acb1776145e9568a7e892346ac2cb85bb0faa1edc74f81ab1536133c9568a691776056428b950f24060d64248908c8ce74c1c35890110ce619c49618bcb28861b5a33ac13f1319193e0288ac50a7a04cc450849780c6)) (q (ReplayFast.packedGroup 6 0x10c3b192370cc2177c164820f0f2100ee1838121019e00dc2d98291028200ec0df91fd0592475cad686cf1ee906fe149803b0102048414883b5019e15ec0df81e1034e158408e95a707ea2b9c0ed41bf807602040908291076a41942d980cf02820a4c81582ad272e0d9c0df81a52541076e12e9586837f0e242bd8589035e00dc2d984c915ce07f469d825d037e076c03990cb15be36ca156c12100760b220dfcea70ac24014ad3811d07fe06fc03f82ac84bb15ec2c89210807716cc0678121052205041da83070a0600dc098816b02ca40ac9878233192a3a9c03f85610aca0b44348825d062e00ec2d980cf02420504098816b060e0f6436c83090c7a08449e24317a5e61b1a168c3b5019e0a4c2bd83070b2204840d78037200a569c08e83f515ce0b4418b939685a358341ec82d0852304842d9870b13aa033c1df829103ba034c0688f0f034d0a4601b80cf05220e642d983070242050412e4291824216cc1488688862f0dfc90881be8613140c2d984c915ce441473c8e650a0e39f216acd2d1cee142473142d186fa1e74a51429382420a4c2f942ad8ec6192481b4293819e048418385030b66050409883bf02d605945fb930f1d4e1584a1e8068828305042008061099200848234131a18604c40d3425d877e06bc0b2902b261e1a1412e4291819e0c1c281827d0522430c09884d520090a461df816517ee4c3c80285611d4d09f60a0840109f9048611e812104e729fc0d0c3ef05a10486090827315a6068418b827d0b2a0a4c19b86fd13cd09f6067918f1216428c13e82d4834304841398ad30b2a0a4c1d480cf055a06a40d082911d822034374869f28ee2b2a148c29114410ab613980cf231e0c24090827315a6165414980cf066e0ab46e882d4855b463c15642d5a31e0a4448a42ada146250a149c0cf231e00dc04090a3123e19fc527429180c60a42139c121019e463c1b88ad322622034408871d04e6243c2bd859113b619bc81184a50b220c6a139c0cf231e0dc41d2826b01020b4c5699131101a1b74a6981a9128d04860678121244241cc0b680c70efe01740094121819e0a4c090808120e20ab416a8273228e203418481a9062e3b0453e928f14d10c5e4f4928f13910c26499928f128909ce1398acc85ab00dc7de95811dc24e0456942ad819e0484149808120e22b4c53f9131101a251c0d48ec113d50a4e0908a26852313441824281950229b4136c5371cb907ae1c081ea82432c047b982990ac205ac0b28cd2819f2b141488121019e09b47ef815920ce02ec9918bbf2bce2b2c1498081055a14c42c88577095a126c14042ad8b2215dc24d8a16852704840678bbf05262b2c7ef826d02b2419c05d85910aee126c4494293847a033a140c5770b6e1f844ed8a8d14de1e3414042918242033c5df8c13159614c42c885770b6609b47ef815920ce579c2638a8b0b6e1f543db924f0d3e4b1c14888a11fbe05642bb859120ce02ec24d8f2b151909b6838811b0611033e56280cf02422b4c156826d05262b2c090921f243a0d7c97285590176489494789f90b2a15dc7e1869f0dd2204c3e583d510d258dc4494293852612b429885950aee16dc3ea880922620b54758816d077648842ab872d25ca3bbc1b08317168a0cba16ac49114010a4e2988a4705a909b61568ad3019e04845878acb0a6216542bb826d15160a4c2db426d9d6209b42ab813900420712156c0cf0242163408d82ad243e4874a63835f01520722156c12115a6033c565811b055a228428a839105924e5a28acacb0a62046c25683178b2a15dc59e8a0a855b14c408d85950aee00dc1d18fbd055a2d2c7ae42ad878e046c2d982ac85ab16542bb8b3d10d10ab633d885105961c2c713866f10cd046ea6b811b02ca5124815411b877e430c0f0812d03b2158408d4273a51e2a8a054c043015109b6758816d2c09033e5628121100a2b2c09082d50b2641c429880cf092214c42bb859320e22b4c89888130f9616dc2528ab8819f048416a80cf140209b409080cf20e209cc1c883b503b228a438081590fe6415409c902684e728348098a0484db048416a80cf010241c440283812b0209cc15689e51336277c4eb89b9228e1a84b1b82d3066e07ac407826d062d0ab64028ac105aa033c0408a1b14ee0ab41c081eb159109ce090880504e6279c16a80cf0b2641c429885150aee27bc59e84a513b514564d0899920262652139c12105aa033c040880504e6145453e833717a21ed45674515819e201450f427385aa033c040859320e214c41398515092315dc53784a50921145615685310aee0e0419b81eb17a22af48d0878a89232cf4541427385aa033c838827285ab033c75890730776155c9d8836105ba259a139ca7f1452404c50a40cf96023dcc06785570ac605ac0b28e730df609cc009412185aa04844f144878e0a5382090c12105aa225c90a893e85ab121c16a9067006e4a3c1e186b10f8e0e647e18295264615b2243c2d5078616bc09084870a2a2b2c2c889f70faa1f5c3db873328fa12443774515890e24c42bb82d5078616bc090851703c22b2c0ac8514890f121c56585910a6227dc3eb87330c5e51f490b864f806e26ba317cacb13ee1f843c6862f13260b5499189288c5f2b2c4fb87e10f1a121c16a8037120647ac1ce9323123512460f081590921) (q (ReplayFast.packedGroup 6 0xea020c191008103ce17280f2826b0b9409a411982320c7a18dc09917c500be0c8802e81c715dc07142eb8aae2242156c0110df50a4625e8954847709d40404121807627aa08bc59702422292047c3ab144d00ee08b803b242a228201dc063022e4854450803b0476023c01b8fdd0e0a17446e18d49159614dc525423b955a045c156838b0af6165c04780370ba2296c0f48d351a7a352419c853704760ebc18d86cf1a8a0bac14881ba86373f4469f8d3b044e041c699423b950207dc56641178076023c8548946811f023c4f0831b0aee023c01d8117181208ec34988548477023c18d8117007630241c891af239e27644f6963f1339045e18d808f0076193c08b823b1fba2b2c2988371121d08ee42a8bff13d9045e047831b0c9e24341c481170a7a08ea1b8c389022d0c6e18d808f811e2b12123d09b0a55023e01d824718120ab42bb808f11422f6c5694247855a00ec1238371070e0e0c7ee8acb0a62045c4a34383848e485415682470aee19b21b8c037242a2482123c2ad011e00ec01b8871070e091c7ee8acb0a62045c41b4247806e023c15688710b2e15dc4528837024251f208bc5770252045a0bece2d1c92139c676408f958a023c031853d1559045e2cb81170b75023e047817d03ef52bcabd80631e3905f611b808f007600dc0be82c3167e07a4a90910b1a7905f611b803703d22c240fb8d3c811f00ec1b88c0900760dc426b82ad0b2e06ac11b8387070615e45698acb158a289c36e808f099e29fc5c282a903d205f47ab849682fb08ac3ea87d70efa1d7c123845d02f90e0e1b8803b235e2ae21b8c2ad046e165c4a089470b761f5c399947d158905c63598f450a1a0cb40b887f8807700ec54f43358af24fb201dc9eb00760ab42bc8383094a0adca1b409f8b2a027a062c57901890cbe5138a7f125e296a01dc03b15710c4636e81ab13fa27da01dca9f007627aa06fc51127d900ee15690d90076228204fc3a3180500ee54f809f20720d8c5de812d29ae028c939858d00760ab41d083110a220cbc05d8b652a06128403180572322037a188d03906c62ef409694d701460e842cb8335065e02ec0ea8e9f0f060c4219acb65065f40dc5d84325875e0eac506431d8af23f5218dc03b129d0c5e399923915710c4645f8a26861314dc601430782ce1dfa168c5bd0faa1f5c74f873306223a12090c73f0e66034cab4409f813e048418389310243027c09082d12c4a2282168c03b129e4854425412185a20482183c9c7242a2212168c90d21b220da103c2a3040e42120edd505286e09c476c409f953e27ac156809f1bce289a0b2caaf1d3a283a067c1b303b5027e156809f019e05944ec8037135e0d0c3618f768477018c4e9420f870a0b420b2c2b7166d033e04f8037121a248449d83351801027e4a382ad019e059411d809f041e2b2a04fc299046e24ac18384bb180e29fc04f86b300e90c1e29b8aac8477018c171823715a608ec5658f5b14fd0b8e29b849685a3215c285877a841f134438940cf855a3b442cb85bb019e00dc10789ae855b00ec4c642938756030c254950282cb059454f40c5818a289a148c73f0e663a7c3eb90030b7908ee1c2899304761e0a13ec34317bd097619b845a82cb05944a3823704ba27841c2947d0e661e142f3425d82ca251c11b825d056e3034254849284bb0e8409482b7132d08de01b8a5a841f0e8401b87e10f1a503c15b89ae82cb00ec01b89630242260ca3e87330f0a49a44a74121807623fa069ce9f1012401a067c3a10b2e0e041a18c0280eb53ac1dc8c7d002500ee01d80cf024201d42d984c715161c146db40cf80760f0c2d78121019e034c3d7812100ea2a2c03a8121016a034c01d85b3098e0b2c4288c511142419c05d89471e522fec4ec40d382ca034c06780d11e1e00ecac8802709fa083ca4092c682cb419c01d4075807601d406781210b6606bc36f85af07864f047ef816503b6134c2b4870525ea121ca3f83e3264e1d8a03ac0cf024200ec2d783c300ea47e408d9326841f5204588416ba6963c3203ac16b007601d401b839902423f7c1e186df035e0c94990416b80ea00dc1cc812100760f0c2d786df019e16cc7ef81af02d6059419281db0d460df42b482331e1e40ac20084fd287200843b14075824200ec06780370b66083c963839907861b7c0d78c891ff601d411b831d298e4c8c171423782da51d203ac37d046e01d43b1420f80764b1c067948104fa56420edc5890ae6114c66941bf87fe4b0a01dc03b0996033c01d8acb0b5a05bc7e9948d041e06fc0ed84ad127a1a7c35c83f32aae0ea42a889b483b7083c0908a47041e033c01d8121159616b40b78fd30d3e1344293840d037e165490f80bb243a2c3c1cd86e910221c7424e866f0d8a218a0dfc121041e00ec56580cf0e5652340ed8593037e24420edc03b1596033ca4681db242a252a107c0cf00762b2c2c481af0b5a05bc26885271fa6515437184510a35076e09088a2837f15ec01b885913ba26cc64985bc8077048406785b30076076c854870b0caa06fa0edc03b02422a2c2d984c7016a16444a381bf242630ec04289da837f0484450403b819e434401d4141802e18c47c4403b837e00ec53f816d0242033c2d9814102621a220dfc0cf0076162409085b3028229fc0b68eb1244204c42b085631f52) (ReplayFast.packedGroup 6 0x51f434787330d1a1b4c3eb966b036a16e2115c171182626341d38161255a1d3c38d8173092d0286050894682e305c40798a5b0142251c0b888f70a7248c409187430e7a068a0eac57b03a907b629c884e82e31bfc0f6822b1d6e01bc88182a906c2195c513898d0fde05c4569422b82e207b41158a2701021bfc03782c50142251c4c68a5b1f4e2b1453f8531075615ec0b092ad27c229543a8874f0d421d9438d89ed16420e0a115c22b144e08544c6422ba3ae289c0fad32b14fd05c60f683b70dfe01bc1ef836102e207b437f81f5144e1bfc1db91cb131a296c10ac1db14fd07d683380fb00dd075629c81d483db02842d989470af607b407988f70a72289c52d81d517d629fc690898c83db0b8c05089470b6607b4690898d144e3d8474f87d50af616442dc8063036907b60fa898d14fe4ab474f87830142251c54f838503d9076e19c81da83eb16cc11e88d683db267c51341dd97b2289a0edc3ab18c5013e20d9105009e07720eac15f108105ce29b81ec8257243c0f48922814307542c885b3014203cc09591af11ae23dc29c81731f5a26340ae8a27153e296c0ed8345070204746ae80ad1dc105ce050812b235e23dc29c85b311ae075407985910a061bfc0b9898d02ba2b1452d812703b72a7c5cb8a5a82e73f7c9c48bbd2bc23e8a095c1e70143075437f80a10156289c1c891b3220605cc1b483b528a626340d58ad314fe296c4f586dd0d42058419c84848143075437f80a120e2425c748898d0256289c4f5832f04563b845eb8f44825702848d78a9e814330240ea8503157215e40508643069a018c513898d075629fc6fa8aad02c212bc52a40a183aa028478a918f179a263454f832f13d5028655c81d50b222a7c5138ac50a620e7c37f84a5089e076c4c680a113d63b8411580b920ce19a409541ed8b2212a4207875d14a9076e2bc81ec83ab1bfc0ed81d50b2208544c68cfd03ea23dc099853902ba55bc0178a5b0e9e028c1a2871b0cee049c562823b036a2ab4414840f0eb907d637f81db19fa140c2eb89eb04ca535c84b8a5b00c607d4556841903d256ea132c6ff03b633f42d98ab9094a018c28184c1155a106499d424782ce412211dc26907ea1144a3595b0842b1bfc3d98a9e83b71bfc3d980aa83ab16cc60986ff0f66235a0bcc02d11ed05960619500825300b4459411f805e239a066c5af077903160f3802d824203142bd8015058a0e3c8e783db06d20dac1cd80cd014a018c12f8265023e5244172826d005a04a4250810901762aa4920412982420054162838f236a473c1ed8a271d6e4b34062811f073615eca81867b1ab5047e0908015058a0e3c9cb898c819b018c066801502420b141c783db073616cc8e78eb7018a15ec2608aa5023e289a066c121002a0b148da838f239e19ec9cb803b00c616cc24884c11b6100ee6aa895a802b2a7c11d80c5024200540bc8459014a00ec066821502ca1d343998e87023a12840da9485158a04a452d4165878208b416083a10b2e3a140ea8159017605948cc41b589522ab201dc03b018a08ec00a817908b2076c03181b50af60a4c55641b58952283a0bcc2b102420a041e0822d0582165c062857b2a0a16f405d87d523323a7c742815902cb015c5bd9392802b08ec2d98165060a0b4438580630029034e3ad896b0d39005609082c10076031422c822d03b60a6405285970af6034c1c9809d2182097c432865b002a16ec55496410d764d44123401587420e142cb857b0faa1f5c3f08e9f0e661e3474281d52a5a3a1c00a83d081a70484160822d018a165c2bd80d30b762aa4b268f5b00ae0174b069641219205e412f835f2715034e0da87d50fae1ccc069963083b7165c2bd81da85a3018c2d984c1154a3d2a140c2b1018a15ec2cb85bd0faa3a7c13acf61144d059609085b3050213440b282c1045a0b44052964505321c2c031805700ba58346698f0f219259048f4836104bd08562cb80c50af600ec0edd505181a16f43ea87d71d3e1ccc742952d1d0e005603880152492085439241658502031411d81210b6609d433d90d52c76076c385867b070a15ec36c86d50d2251acb3586290c4e0594513912d1935076e06283850af6289c0ed8ad2850308ec2d982d1060a1c2c03185b3039a16c409082c1028a0a64058812105021284b068695014a560c2c4805700ba3c3c0fd904704c611ac278430580c608ec140823b09520592168c23b05620a062cb80c50af60b4213ac23b0562165c062857b0b7a1f843c68f7700c64b641a1840084db0e4ca6f423b8476048413a898c847708ec11e898c847726342d98063060a1c2c11d8a0915420314182857b150a09b454c423b8b26048411d867b018a15ec0d095810612375442e92d70a6e0a0419b8658861356040628593071219ec2bd8a1f0936280c50883370611126e09086c120fd0c16182921f09b21aba249c9f9141a0e945354491894a25fa22ec66f1411047e08f950288b71ac447a8a3a82e70b14782836b22ed03164a381211d22175c0b980c515711006513895114a105ce4a3812101422632067c6df0b561344a47816902e6033c66943f3a1c623321f7c3b923e50f8e1d086f4855b00341564383874a369a1b8c3910a09093e015824e864b0e84192434da4ea2e9a04ec09d1d4100b6281802c863f0e441a6403b8472)))) (q (q (ReplayFast.packedGroup 6 0x5840598a93159609fc0b98a7e8107028406a813301de22842cb86ff128e11cc04189eb118e04fc40d85b9144e1f5474f92ad14fe1974756413f81de14c429b87608107028406a813301de228437f80832626289c8fd8161152608ec56540ef81aa1bfc07795db131903be06a813f01de028445081330dfe0c840a2827f2aba289c4638ac50a622fd209fc0a101aa228409986ff13d604fc1d98fa723662b144a392010e7e3a7c0bf8acb0cce09b20bfc0a101aa228409986ff13d604fc7d38ac5076646cc4a392010e7e3a7c041838b071a14c4267823b255a12842598a7f157205fc2758aeb0ba615c209fc0a101aa22840998135144e04fc7b48947212e2ae2077d3ef01ab296c047c0d5011e02aa056c127127d023e0ed8391014203bc47b802f0dfe023c4c6907b1d225144164408f81de23dc1a381db014200bc37f859703d227ac46380ad0a72057408e9133011e19120f4c1db072203bc17288f7005e163411c826703d20d1c05088a1277a010c64b41db81de23dc4a381db131a0ed40f6426581423cea0f6d2310e861cf4091857b014222841a381a3033616d429c81591596231c9f889eb01760d6a0edc0ef11ee251c91887430e7a1d14398873f1d3e048c05088a10dfe328c513913313d6020c13240ef81421bfc0778391236601bca6691030766263453f8a2703da27ac0ed88c683db08e416440ef85ca1bfc03781ed076644cc1ef89eb06c207a4077924514fe0ce48508d3481df03bc4a341ed8dfe251c05088a1144e07b49e6838f182227aa136d42314fd03be05088a10dfe07b489989eb131a488c3a28731010612b405f82b901dd07b64c685970af602844508a2726661d3474f87330faa5714ac3922328fa2ae408e89eb158a231c0f68aad287a135406d831b171508ee2c8823a84d301fc8e442679f7644440e54265834616d491341ed8a6e39020eec0c310d106fe794893b0106276206ac6ff037e4e240f68a7f249602e40ee86690d3e028446388a1153e12b415e80d4837f02844508265131a0e849658e9f0f0606fa132c1ed153d09362c593f8842b141c00b41dd83da16cc0ee866301422b2c37f80b90cd2492c34f938913d6228453f8a9f057612b406a41dd83da26344f580a111421bfc0ee8a7f042a47ec56590b1153d08560f689eb0142228437f8851049a2b2c51d8669042a289a126c1ed0e1a2a7a0eec1ed131a028445086ff1eca3d14565866903ba2e345628ab70a6208f63458a9e83bb26344f580a110a2077211dc531037107b637f81ed0142121cad64215994602f41d586ec83db30240f64201817e0746077910103a107b60f6838f22ae0afc0ea823b0dfe0edc15f93990142075410a895b12de0ce410080db1b0a326210ac2bf014207544638d85095a0aa42c8821527b627fa11dc98d0d661bfc7a282e504762ed436a423ba3821acc7a282a916761b5483b862328d6193411e826700fe12b411d423d8aae15848c38aff09f108eeae18a2683ef0edc7a286b300de440c1458e9a83db3f7456581d50dfe07b40fb422b8ce25204b0b86d483db27ac4c689470af6488c256873f03da3a7c56292ad171a29fa0fbcfdd159607544f5898d128e04fc51341f5808a061a0f6c5910f7251f20eac0a111410716259897e82e714c40b941718db21b6c3058f4681ab1f3c9948591066e03543e7878302e235c20dfc38106860af41e541718a121c8a06ac381288d033e7dd91110389028606a80cf01421bfc03782c302e106f669e9385199d035617280cf01aa46bc4a381bf11ee48c439f8e9f0ee2075453f80cf037a48944c686ff00de0b0c13a41d5837a033cacf898d21460ed42d68a2727060c520dfc0cf037a1bfc03781f70586289c59f81f481ab06f406786ff01aa2ae403782c5058642843328b3f0a52041c0808b70837b028456540cf81421bfc2d988d7159647ec0678171826a296a067c5b301422b2c331898d0b2e235c37f82a506be3d9453f86b10b5605c406788f71ec622b43a681d51589033e0b886ff0b66235c0508acb037a0a941af8f6514fe033c81c8ac5128e3ba4347923a82e31bfc2d988d701422b2c8fd8171144d06f62d980a11596198c4c6859711ae1bfc152835f1eca29fc35885ab037a06fc47b8f63115a1d3454981d58e66523c18992311e322f1c4a341bf837a1bfc2d988d701422b2c8fd8a09054a0d7c331898d019e2a4c81c83f9128d06f637f85b311ae028456591fb141205c633189b71319028637f81712b6a02820b9c3a7116d028605080aa82af010452040a1845605c437f81570142296c0b0c3c117c24dbc7aa92470c1a2c9a0abc13314b5028611581710dfe2b1429884cf014229fc7a286b30ce2296ca1686d4814305c4609898d014215ec37f8cfd04560f041d3816114aa055c34f86f714b606d43388f5509b903e660982c319fa0b9428180f91e8a4704359908f17de15842ab836102b231847db81e702e6520461381bf09fd05ce0b98531290609320b9c57b03da23aa07cc23d14fe0e242bd81d529e60e9c0b092ad11d61d343a787330e3606f403f80f9047605cc47040f9a55a1d34399913301f108f645981d512dd08ae11580a10dfe23dc918812303aa1d0c39e8a7f271226341a38a64845705c4050857b0dfe16441158a7f1e8a470435986710ac22e345628531049a) (ReplayFast.packedGroup 6 0x3a74051808f010600b40798015026a055e00a8aa0826b03bc52e80830756165c1c0834502c903be041802d002a23e206ac20f1af5028e00a808301461e8c42580a3944e028c0418b810167005456940a38146219a055c0832bae0482051c0831d3a028600a88a280a300bc4124015810602ac0288037026602cc36f80ab00a2020c01b83c1266204cc06580a1002a231c2c88a7f01aa03bc7488a9f026a263404180a2826b20dc3de884a81df020c54588190b7903563ea8e9f255a2632059c1ef0165032e1c982df05fe0b5c844913b14b102ae04180ab005a03cc028c05114b502ae0288081019601044b180a100a2032c0208a270156020c2cb80d51f7e49fc43840cb80a202044c68051144e02ac1cf80830b2e032c06a88a12c4a49fc15a8ca3017a0c741a787511d3e1d943c1827703fe2d9c0778e91128d03be041926b14dd03560558051144e020c4389625063a248c7488a528197165c0418037024222d4469881c815701440508083015600b40798a4081570144050815700a2020405080d50156032c4bb40ab81562372065c1350196140c0288a270142020c077957111b6290429b87192ac504d60288081014254240b940ef81422212065c0510142020c09a88c70242232a028c161031603bc041857b295a0e7c91887330f0a264c3cc95bf00a2289c565898d1dce29fa028c08301de00bc0c8805105ca02840bf834501960f0c7ef906702b2062c2bd95bf024648c4a5692e307c22b2c463874306a614fc3e3922507320a543b794d901f215b4347858916e905fe05080ef00a2020c239817f24621ccc3eb854e81df23dc04180a1002a03bc0b0818b0af64c8c04188a106ae29fa0c5c051128d05fe05080511261052605f81dc81df032c066c08302f1032e0288161131a020c45080a3ac4a251a028c08300a2031405181b91596020c0b080a300a203140778fad171e2632051c16101de0d140418051018a00b417281491fbe2ef47d18031019a2b2c5de8fdf021e16bc1e193c120ce3a44580858d01461ac43e38c8901963b0c24140cd810603145de811d1fbe043c0ac85af07864f047488b01005a140c29c818b033e033439e8c890fb23ccc2509262829305840778345010601440168381156e26342cb808307422aac60140ef810605e4028c0ef00a205fc2d78161035a1b7c4508149005e0d140e581c3010627ac15d834b0f161f2c70041cb81062adc4f58aab0576554472041c395961ac479b87c7062611442298ff30c5a0c9a0a4c05102fe23da077c05102fe3a440f340df8576253a028c05101be020c090898d02c2020c2cb88f707020d145c7885729f62b2a06fce9102c226344508083066a2ae2028c0ef06420584450898d0106037c9a9805081df2b2c0b0808303860484a9c898d010604842c88381171e0e8407781491eb9070e7488161156a020c4c693ed114106e635885ab035a1b7c2688f370a4a11442298313064e3c443169523178d05fe1e185af05ca1b7c04181212792070a0b9c083110a25dc5048fc10e4105860508a9e828b020c7488120827f1ccc5d040f9912e0aec4f040ef904a0aec45d40abaa1254fcaeb8472814302ac2a98083046e03bc0508083018a3f748d78083128e56fc56540ef9fba020c050802d11e21c1404180a1018a46bc01680ab01f222a2050c0ab0aa603bc05095e7027e020c01b80a110e103be0508fdd1596035429c8083006e0b8407785bf0faa3a7ca508962827f020c01b8921242a26ba077c0830ce503560418121006e2342050c0ab090e028205cc0830242485445e40a181560edc050838f057e4552050c0b901423f745658539010627ac4c684ad017e2eda05cc0a105ca02e41c8802f0b1a1c1413380830ef2215205cc0a1032202ac04187051fba07dc56581892b7e34340ae88fe815702840c880f3015602e40408a27005e46bc3ed8fdd14ae020c7cd89628173028401780ab235e02e406a8fdd1285035604180a1005e02ac8d7819101e6048c3828fdd01aa4e247ef8b5b19b103567ee80a124621cfc74f882d0173020c05095bf005e02ac8d78946815729241db8083014200bc05585af266e020429c95bf123209ec382938925ea16fc494869f0faa0b4c19d83a502be3b22055c0a11fba2b2c29c8083144e263445083ab241d02868b880a0811f020c04740a18106048447b408fa35e0312041c0ef01560284041808f0dfe296c4c683950102492c05c81ef077e04cc35492c303b207cc9b340a1810603bc04780a10dfe16cc4508a5b131a251c09980810cc607bc0b08acb0b262b1429884ad037227ac059d32f2b21020e07780ab04ca02cc0ea80d50266020c07786ff157215e409f8947028a47ec0b0823d0a8e2b2a0a2ca27026a206cae4853100fe44fc562413f81062ae409f80b383aa0354099808301de1bfca84814502fe47ec0598161159629fc0b98a9282ff03bc5138135103614c4549913f00fe17720a2c083157207540e680a10b6658844a3413f874237040ea408381420354450813301060e8409f83951d22163409d89eb03960aec134413f81060354050813301de228437f89470af604fc4f588c7028a289c0b085470479051605084c3114104fe04183a101421cbc45040838142035409980ef11421bfc04183951d22163409d89eb039601fc9898a2723f6)) (q (ReplayFast.packedGroup 6 0x1fc747916c813702f493f82b51836023e37f8db481070c1c5a981a68103005444f402f944e00bc1c08037114201d42cd898d017a49fc37f8b13006a2f1203ac03718162b4a017ca27005e2a7c1c8805122062634337814903ae29fa028ca9f00831c2401bc01515a100be0178c0915a500be00a8a9d18162a8a016c339277100560598051074600bc09980a3010601042bd8385005a005489886a1101a2054aab87330f1a54b407483d0802b00bc0418037026600541188a7e805b014402080b3005e020c09980a3005a44c440a878d067a2ba2016c02f0266020c01b802d002a08c443e4051805e020c01b80812aba2a7a00ac98d010600bc099801500a2026c05140158102020c0178037045a55741c980150b661c2c5be8b7f1d49014600a898f0142020c0178133005a00dc040955d002a2294b128aa2805f296c020802f00ea15ec04180cd0a7248c439987d7011e02cc2ca85bd036a48c43998785016659bc39f8083018a020425d83f5159650ac54f83b30586428c02886950d224214a58898c811f020c0168aaa80a3104cac5402f80ea023c01780410af6020c028809f118e02e4ae69230813f14e447b40518af6005404188270a7214fc2a1923115962264447874309a250ac3b7868f022e070428e884c805f02ac047802f00a2020c66b811e80a3023c028402f805e027a055c08f00ea028400a8083114a23ec29c8128811f020c09080e300ea010405988a1014614c40418081153e1b04b12898d158a037453f4075810601d40478595008215ec2dd87d70e6648c406640418082251a047c08300ea02842bd80ef15da48c203ac0ab00ea023c079857b010616542dd87d70e6648c40408827242e3b5c45e40f380ea023c00a808311f622942568ba8811f023c0558075008222ac01780e30256470c09d40e39dae020203ac075015503760b696070261027e02088a8811f01044a08083011e16542dd87d70e660374918816500822504041808f01ba0e2403a809f010601044a0808f0b2a16ec3eb873310860376020808f127e03740208941010616542dd87d90e7a1f5c3998165024e068a06ec0411282020c06e8381013d037604181210082020476b8932811f0054050808f014603cc563408f8142023c2c988c701460104041857b0b761f5c39992312b0e51f440b92171171023e00a80832b7e023a050c04102c1023e07988ee80eb020c0408ed70241010604780750082296a047c083002a01d404783c7068a16cc9c34097817e21ea047c0dd153e023c0508075012e14e456588c7026a16544c689eb075e12b405f8f80812f037454f80a100ea020c04b8a7f083e0ea45658135241e263204bc0e301ba2a7c0508075005e020404180972786263209dc3471a69038e03a819115562a7c1c880810766028403a802f0b1a01040c8808301c604d482b87d11596054c7d194a920aa07842b28759050a453c53f40e3931a037405080832785037654f808f114102ae00a8083160d02860508157095a005403a802f010602ac54180dd132204d47488ef1159627bc03f85391a8d037616980750676038400a802f0b1a020cacf88ad0e9a3a7c564876d0faa36a42df8ab10a720fd44638acb245627bca15811d070e0bba055c39101c201d40c8808101562b2c42493bc8157020403a8015005e020c29c85bf0fb21cf40558ac9012e26440ae961a815701d42c880e2814300544518015011e2a8a04bc391012d01d647b8075014203740a280ab0102020c09093c9014604ec4c083a3010607148379556827704fc040808302424f24116839712ca06b409d413f815602040418121279207144c082bd0fb904ee09d908900563a92055c1450102020c09093c902e60714055813e82e715e44be90a912e504fe05185910102020c09093c9002a16f43ea88091dae25ea055c081010604849e480ab12ed037600a80a10102020c09093c9131d02860a280751032020c5ed808327da06ac05180830242020400a846d095a02fc1ea8359074e54d43ea80a1089e2a3c53880ab857e2e12050c7a90b221df428791d480eb020c0bc88250102020c09093c9109a02840418081035a048405193c91dae037409f83a3275205cc055952b00ea29fa0b9c0a3010602849d48081035a048476b80dd0b2259c40b98e9126e621e4188887a82e759c436e8591010621bc29883fc827f21b44229373275221da06ec0830146221c05083a301ba02aca9580750d8229fa03ac08302420e5c1268095250602ac2c58081060e01d4902869f2aae016ca0940dd814659c41c08083113214c404fc343013d028e0418121005a231a040ca27010602cc5c0813f0166028c040808302e603744a34173814605cc00a867b027e00bc059831f235e227433785391b7905ce00a867b0166020c2d9870b2ba104fe0598083170204fc47b4165915651f4476413f810600b445040f3810603ca09ad28f06e104a646388f281e704fca3e40a3944e04d404180a3005a03cc4b18173025205941d68135002a020c01d9567101a30c447f40dd81ba48c20b9c0a3010600b4079813512c604a40b28595026a020c0518173011e25da0b9c66f079d04a60518135010604a20b2c135002a263a09aca2701063a7404180a3005a03cc09a80ef02ca005452e4165a3ba48c209ac13502c300544a441358106) (q (ReplayFast.packedGroup 6 0x7662fc85f71b2907567178e3f08c23172061ca0912ee075454c408f92ee168455c844f1262160454c8a091542030c04787aa83ab2a84aa78a6681872ae44988a0912ee2a8454c81a90b02113c36e80c28227409c82040df94b625dc5508a6727722a62002c063020200dc07d810703ce230c74180df021e044c09781d9233a08e40f581d5000907ae1628a9e83ab169488e40df820203ec083803703ce230c74181b103b2017416082c503aa069c06f8167022a0f14127929b01f600dc08382c5233a04040d3805d03ce230cb2081e981ba2a7a0f3c55b2089037e06f8f912cb640aa0eed0c51f8907560ec81a704ae092c03181d5016203ec080805d05820b140f3855b0abe230c741902b03b9079e12b824b00c60754058803701f6040408382c1058a3e442e485630ace230c74181dd82ce0454ab541db8b0a519c8cd41d9806e075e083880083ab00dc08391f6839708bc048807d08aa0f5a056c0ad14b5054e26884d902a5071ea8e9614838b16a4aa341c387424c6c95b41c1a18a10fc7e241b98e12576a0dac2d70c1e46520d1c6cd175906860d88cbf064631f208cc11906f9067e1418242831700b45798aca82ff17645a641379e4204da0afc15d02be25ba0bcc41d16b20ddc1b28b050ca2098457e417386ea00ac17d416d973600da0b2cd9f091632320b0c8472051055e2248b928293111c7be41458332005209fc48b1b4504ee21a8eed0f1d04e66dc85091b3d005600a8fec826b00542a44133802a12da095c0150a8904a600a854a8147160cad28f0f0145049e09381290256086469185091c6d04c65a18c0f0a122fe2095cdf70a123452094ce43043237e2093cde321223782090c07301ea52aa08fc5a51b91046e84282a2822f0e1480693d6821b112440040ef8e0603bc079c3c121e503beb0f91f081c70d7c85640df86d608bc8b040dd802a2b4406ac0d501be03744c640df8e06173425f91a90b06449c92592c90bb63ffc3ad40dd928e03548d4858316922b2c5628a5b29e629fa06acad3000a251c56580d501ba449c4c640dd81aa06a44c68a5b144e19ac13940d594b6035437f85cd097a0f8c55c4005800a2b2a04dd3ab28b100164a3800515a612f42e686ff278e0372002c947000a2b4c89381a10352166c04d86ff2512561455c8a2714fe15d41148ac48137449c0d08385144e146453f400595a6251c00280dd0dfe17344f584bf05822ab4440840f0135037652d898d01ab0d0c06a4005800a1bfc2e6898d1572289c25085811a15001655c81a9131a001451340d58b360352061d147101a2044409876b0e3a1d4c06140cd8b0a3ce2061c59b1a3219bc061849e818b10fcabd40a9953e00b456580370b0e027c062921f243a2c3ca63835f220e02a497240c5813e00b456580370b4a161c2e586ff131a43644f540b99ac2352c10f8d6a815759040098b8b0a56105c800409f805a2b2c74880370b0e3f148c4800d001e2e2c262408386a221a2016c02d005f47b401b402d94b600dc01791e3005a00dc2c392890106302c04f8ad28147401427e856108e21722016c037005a3a44017811b0dfe020c60580ab153e00bc08d8e91014502ae05c8aa2813f031454f402d806e1bfc041802d019a3aac04f8a9f0147028c53f831901be07aa04fc037019a3aac01686ff0106302c2c38aa1019e0b3c1c0809f015502e645289ef057602e2066c037005e020c54f807500c20314059c5a92b1d027e2ce825d14fd00b601b8083181600bc65d91891e2a027c023802d0166031653f8319131902ce05982a901732a0c386899081672ac45648533161100b601b802f19761bfc0418c0b154229a40168978814721fc086884c81432a1c2998a94813f028401b4083806e020c01780a31d22535ca32809e814700dc041858701724572041c02f006e1bfc03a859b014647e409e81a702b2071c1bf80830b0e3c544ba83b9229a0b3ca2e8669153e0e8c37588150f1a4d344a683cc814700bc0628e9129ae02cc04fc2cf25ee027c05140b3806e0314a6b8e910b0e372425c856303fa02ca062c037229a302c2c3802f018a03344ba82cf1d960ee404f829d05463b7476d91210d3a1b5c19481a7027201a2066c0c5098a01d42cd80370dfe00bc1dc8503072e08b48c4820529d61a7c3668fcf1182010c15482a70cd21b9c40a878d019a0e049ff40cd8fd22a1a062c0370b0e02e605080cf01670b3c54f827d13d502868c48e8f012a0282055c27d12a5028ea6b8068813f0ee41028ff12275026e1e48d76805f00dc8f6802f13ea00dc60591ed005e026c5cd839123c20ec452f89652a9e28da04dc0a3006e302c2c391ed005e026c944809f14be4f9c4d8409b814600dc01780ab0166028c01b91ed005e25945218fbf013502ce8f691891d1e3a4404a800f00fe2e2c4b28a4314a6293405e82b51d8d02ae01b8c0b23da00bc52f40a3806e47b40178872810328740f589fa805f00bc04080a3229a2e6c2c392891816027c5008a0b0dfe28ac42881ea814700545128081810200bc01b914d1736161c9448c0b0dfe2a7c15a809f15a607ac5e4409f9f1a46247478095013e02860078b8a813f3a44262408190d2027c0408587005e45349448c0b10fe0d4437f81eb1149027e01780811736221a041c13d01061fea04dc3a10b3a0f1c05e82b50136) (ReplayFast.packedGroup 6 0xe0607082bd0701013e02782df07c3477c01b404f809e00da068c24113d5013e92980d1077e4874059914d01c20aa440583e1009e0f5c96f88cf00420f8c15cc2bd0572271a1f1cedf168e098a1f0c00b17150f5e01383aa82c7058c09a411f823e00da1b0c1291dd60d821eacdc9006d036625f80368097036c06c804b25d50f066c783c11b710bbe03182ee81ff00dc2c385a9020a03fc5ae42e58b4a160c2e584d12b2a13e430486c9293a0b920a5c2cd15a6168c26880370b4a2a7c1d085830d7214947a4815902ea23dc0e98e9f0f060f5452d9277029641e48668f3e87ab00dc2c18a9f15b2448a1e7c2d707260014ac1822d013a43041dc860704bd0f3682f90630ba63bf21e5c38d1efd032e1dc80ca8383070429543c986d6524c07143c792b224d21e2c1b303622e2a133cdbf04ce34221d5c3ab1b3e36e419b8d8e87870f0c1a983591b550f0e6c6832f1b150f061758dac877b370c6cc83591b950ede05f88a084af009c12b43ad858236721d5c3ab069a0d646c443ab9b3a0cec6c643a99916321c19b8c84874f009c20283a58b0652e21cacded1bd60cdc6f4438b8b4a07fc42981dc84db156c136420f841e076a1c4ce111c2e0cdc70f43879c1e0d34705438385be22821c0ca070566220a09cc1391a090dde7248e31066e38e21b8c4230c7504d6211813486cb108c1f8436188460fb2095c423025504a6211812886b7108c2084359886a2ab21abc4b115590d562518aac86a710cc55643518a762ab21a7c53315590d362178aac869710b4556434188562ab219dc42915590cde2138aac866b1094556432f886e2ab2100c5a10401076e25e81da864f54cc30d4133886604ca0e3d0e3038d0c8e07a8736815303840544321ab02124a0b9c36702e505262ff8148863f416c96e426999e609a4614431d8b0e1fec01187e28633003c4c443038332317a166c03710b61e1c38182cd0d6246e48948801027643140298f31176a1b42175c43115590b3601b85ab0d621c0c5a49511059a1b6408683030b8e09dc22d82ea86071ac438186d9021a0c643fa84c4859b1ac438195bd06d20d7c3c386d9021a188c320869706050b1e163800505990c663c387030d6244a409d8b2d1d7e431218ac54115590c4e35596688623173401b430995c214242838d1e860b12e401b42ff9a362b842858e1881372b4c04d898c830b043c0c286b91f4904ee2d2813a85f712ac55642ef9e6a55149b684ed0d360b96458840685c7173c7e242e18b0a00da02ac0370c6a01542d2842085bf0af416f419598d6065463942df8566282216cc045273e3acc0c342d3800a465c5b2810885a3222c6b142c592ee057454c42c388c64d0a0e5c025009240f42d282c3072601a4035919b217a072c00942c3a00217641aa42c1881e2ab2060c59f01820acc3379407069e2e92122c24525f90ad60ea8c5508be315a158c3e91559032e99880ca854b1ae416b86d92bb2550c81d42958b0a4a22149c7f5006d0a068af803684ff45a401b427daa2a00da13dd1f7006d09de2ac95a884eb16948ed4273868228b2136c5630b9509a6232846319e1099e2848da484cb1ce401b425d9f8a00da12bc4072b5e1012127c1ff006d09362e480368497169401b4249900200da121d127006d08f6032806d0092112a0f1c5870ff60f4c9d9804303c508ee1af82a2846f13342aa4235889e119a118d12502a108be14e8235054107f682d92ee83db010403741d78f2e34fc8298d34826711847b787b10265048e44d87e71986065c66f40ad94b6048c056413f833235da09dd0150b950446271813a80332a24042892c800b00dc00c8669000a396c00c8ad3058244da002c01903da45e416082c50552075c102803b069204fc37f834b0f063a7cab792d70b4a001425f954703fe4a340888948800b0b040f6801903ae00ec162820506920aa409f86ff06961e0c74f956f25ae16948cd885d020e0404002884702c22f9209fc1070b9904463ba838507961e0c3c28e9f0e664f5c4c18f611435001600290bf01ef1a9455c40cd88be2ae200cc1d70031031e12b837c811b12f40664071827e324200cc005058219ec6c9823901c2041c08080fb1b62310c648801908c201c404687270f2a3dbc6e3909b027d00168bc8005020e07f4063919b1f6a13d48708f8302a2044407b420588ba2a82063c2c1006a16942d381fd018e07b407d90ff0ca60814114cd071ef236f2102c03b25ae0574637849519fd07fe2ac90b883fb07fc0fe85ff201e052466a919a83fb07fc16081fd230e0812107d18d2b49081636b93950a5107fe08381fd004e03ec0f686090b9e3f1432981ff068e296a0ffcd791906122c6bb41fd8202041c0f380fb1186009c1c982492672173c2e4856103fa1a6420595d52b4a2e1c12982d92a2d07f601385cf0b92158418084fb04a6459420540f787260bf2063c005035e16a4063810501fe12f425f8e8b03be078c79a836b03d60eec1f98ed30b0657842688520818f4f1c0fe85a91f6a102c30280f70122031c0f58e8a81ef03dc01388fc81ef009c30485ff0c0a07f440086d7048a48bc98b904101ee07aa0fec60d0066173c7c841f79566392c59c8e3483e7232446a88ca83df36e40f78e6f0a1634a20f7c5070a1234ba0f6c00511ed07ae1af935e83b307646a285f51a6d))))) (q (q (q (ReplayFast.packedGroup 6 0xdd42b5817305fa069423341ad806e15941bd856f0ad615742e580f300560dd40d6843f02e60bf401182731ed6119e293847284e700ac1ba869905f906b601b856f06f615ac2b2855d0b9623dc079843f088a06b49f28272835b00dc47b836f28f2008c008810f08ce1bc456581ad131911ce3648397a98a2b2a139c0ad163106b60ae8b32814f00dc8bc809f014e0e5c9de40a7808e029a0a9d181006d029e01b80a722f2027c1cb81ad02a64ef4024847283e709cc0f94473806e45e404f8ed7014e2b2c47b8273083f35ec67d85091aed0b0e024906a81cf039c4504153806e029c0d69179013e161c2d2829b0046054c2938f951f890a6e01b8397230106b601b9179013e0e5c65d85871e5e4ed2053c037072e161c1e98037014e00dc1dc9179013e0e5c0d6829b006e3a3c01b841f058645e42c391250b9a158486d84f70d96186c198441f858614a457f90e70db50b0e01b91790c360cc43669521006e45e404f88f7006e45e419886cd16920ee404f822d083e4fcc16181fa883f00dc8bc87931596027c1cb93bd0092107c1958d111a26087c687441f832e049a195c127044a085c68b40a7814e3a3a14dc41f1f460dd4195425f860243fc62241d1800a35a20c5c29b021105b681e8d7681d7231412f40bd8012001c0108ff680ff0214615403b806e062c47b91d901c20e440b68473057e01fc33d803b10be08a203fc037221211cc15f818b11ee01fc15480e102da1c245798f9916262b2c250858f02ba02f439a81d0817b02f4075932c88e70384236c2c9076601048d9418b806e03840c5407b834a51a2039c07b00e63c0a235c605081506d61c980cb036a1b8ca16446789b22c8a041c54d0105045e08b88a088cb34ec19782eb1bd11176881904d0f41116e1568e8288af38dc0a48e2888ab0d046bb442f8e22101c21784f2868b0e7c1a28aee88a70b04791431fa67e0c7a0cec535024a05747c7874f0e7a067221bc2c11c2910d626d830086132b6c40f42ff86120bfa139c34904e50f0615c88a087332c5401b435788ca2ae219cc3e111410c5e9c794b5030d0c361a683371ad6403c6b142f78b0a3f5a045c6230c82448476283dd01150ad65a48036839712f401b41a1a07a40042ec82e2829740042ec8005039643ea08bc357157104166c883371b4103ee186801681e71bfc2e28ed48117422c0798ff4800b001407d8aca81131234a06400584fe2a7c16680370b4a022c044827f000a0aa408b85871ba6466c56c81051572200c7de898d15a654c4597844f0f0629fc4f8814b0afa2b1208bc947011206844c686ff020e022c1d082a9158a0d2408b41a1800a546404482cd006e169415481a109a22634a988783251a2b4a0d0c947000a5464045808905522634a9887850e664f5c5624107a37200da080d09b1aed03ee0d080370202200c07d8107011600141e089472ade27ac18b874c83ff118c55c40fb811603ec0d0869903fe0fd41a88b51020e05742818191011207d468141ff806e12f489540fb81f600dc08081da81f703ec281852c81f700dc0d08729097a140c0458191011217340ff8c611ed603ec08095a517ce0c043648017056a04fe665813f1b390ad6283848e83ff00dc25e808b020e057407d8cff1a02122c63741a18116041c13f800505522a7c7de883d1ab9041e044898c811723dc0458107034200dc25e81e70b0a0404031805d08fa46348b241a1800a3e9a083c08b00c6041a06fca6714b60ce406f4107806e161425e8fc505220ad2045c8f7011607fc08380370b9a1bfc0f382f704fe00141638399020203ec1dc8b0b00c63a0c05881a085ef00dc07d8101020e017402b9107025a079c009836300f907fe04588f700ae041c08080fb006e00140ff81e705ee3a0c5cf824685ef0b5c03e8b0b06d60d8ca2781a5210d07a62d28ef905ee2c8a045c8f703d209fc1638107011510ce366852483d3040447b803704fe0b1c07d810703ce2c2c74181e9025b04b43fd41e9800a00dc08388010862018c02b81ff04fe0b1c07d81e7161603fc2e6903d03d20f0406a83010d9e1092218d0a121fa091487d41e980c609fc16380fb006e041c0f38b0b00ae546c0f442c39db60a9a15ac0dd078103fe4d58f0f074d022e01b81e701f60404031805d161659041c54089820e03fc2118ab9056a022c04442b5800a27aa044c037056a108c55c80ff048609fc15488010b9a0c8437f808907810ad601b83bb01f63a2a07fc947006e03fc7c641d583aa0b0c15a442f8bb60ffc22b43c184fe2a7a1dec3bd0b8a0f0c1e0442d82ea10ae35c90c4884b10942158d8f066a367a215c35306963622214d50d1eed109e2838d7686db114c1b644259b36362c19d8dac88474f1c01b441f845a0ee43c084e8871311a4279438787120e1c19d83591c2910661608d64882f0d7c7f744119ad2141c6b244018b4a55fa1fec3fd1969039e20080e705ab0b54695850b0a0e3492200c401081f103c2858513195d103e91f8c74831f52d40c74401996632f42848c7a84e707cc46a827287fb32b42848c7687c30f8415e8a9e87f3008497b43f387e60fe465b834119610fe6197834d19590fce65a8caf069632e21f8c3f1195232bc19d8cb887e30fc4653835919610fc619b834d19550fb605f897687d3008499a402d805a2b2a1f1c2c11b35) (ReplayFast.packedGroup 6 0x11ec8c580dd0409037e06f80f71cea0d3473040f7865e0d2c73440df9cfe39ac1a08e7a809b0354002807d0212023c0648311020a092c1ed84550aae15840f686cd0d9e01348c584f701ba069419880c281ab01f402b8063020a092c20d805d041e26ac07b83aa811f00140f68e8300fa0c4437f810504960f6c22a85570ac2018c02e8057011e083c1838f0f09f61a6406a80de811f3a0c002807d021202ec082824b07b61584031805d00ae03fc04780dd173e542c1d2815902ce2ae40968a7b067a05b2096c12d13060d542278452825b0ac422d408f88362a6417e82c10a26397c78780a080fb015c03181050496106c2b185570ac201740e58a2f020601f4096808f161603fc1d54513874a2a4c289845b869e3632096c10300ba018c517812d08b5023e03e810506ae447c0e5805700c6092c20d83db08aa155c04780dd05de0eaa03ec1cb020a0d5c88f805d00c628bc12583db08aa158c002808b0a2e19043148625054201f40618005054205b413780171d1a287c35089fe8a2f17f41ee86d480fb040c02e8063145e40bc198807d02ce3a0a19dce351c5a0cec72181611c8a316455c45159c6a38ec19a8e2c8a272a4c1588ab8872b0e5472a8e4f069639621cac3951cbe0cec7384395866a0d4c73340738442089c1ca403780e600da17bc2f7006d04b609680368117022c01b41a1834200da288d07d006d03ce079803683d307a401b40ff81fe00da287c803006d0ef61de803684af095c01b450dab5600da0e0c1c1006d0f361e680368a0b2c8c01b43a5874a00da1d3c3a7006d13fe83480368803100401b4295852a00da025c04b006d0c9e1938036863b0c7401b438b871600da27ecefd006d13e6831803689ef26ec01b420f841e00da136c26d006d13d66e78036827704ec01b427784ee00da118c231006d09d613a803683c7078c01b41dd83ba00da279d4dd006d13c651c8036837306e401b44ed9ba600da089c113006d076e0ed803685c70b8c01b41e783ce00da275d547006d07160e28036811f023c01b410d821a00da077c0ef006d028e051803689d3466c01b40b3816600da046c08d006d139ea68803689bb582401b44db997600da26bcb13006d134eaf98036899b45f401b4291852200da265c5ef006d13268b28036898f44ac01b44c3aa6600da260d289006d12fe383803684b7096c01b44bd963600da01ac035006d12eea3280368973494c01b44b7a85e00da259d2eb006d12c69488036895f478401b44ada20e00da255ce8b006d12a68948036894b449401b44a3a29a00da24fd10f006d12768bc80368937410401b44978ff600da24acec5006d124e7c6803689233f1c01b448f8b9e00da243cfb3006d12167c8803688fb3ed401b447b9f3200da1f2c3e5006d11b6781803688cf160c01b44558b4e00da1edc5a9006d0f4e381803686f7172c01b43798b8e00da1b7c5c5006d0d5e2e18036861b161c01b42fd86aa2ae20a5c2eb1c51041601b919b00c601740a581051aee0bf46bd4105806e052c8cd806300ba04146ce830d1f6a36ac4d583351b190c360028a2f061a403c430430d806e322c6ce83ab011612546de4105806e052c8cd8063000a0dbc081830d18720de41d58d8902c20d5c08243799aca403c1bac2271b3d0c3602e8063145e0014186834d066e0dd48078f35044234fa1bac03707560ea404584951b250dbe01b8fb5063f26ac187c30f1b360cdc6c5430f86820bac6c440f782c203da0a5d09b006e466c031805d029617347da85c90dfe26ac1de414b806e00145178f1d02963dd20b6cd7b02da0bf61a683371aea41746be42e5806e170c20d84551af1035601b806300ba0a448cd820f248e035216cc1d304c3366c1978d9e83a70d041a68dac839b07342d081d2839b00dca8a81cd2b821cfc1308e9f1f1e2b2a0e6c1cd023a09ce01b8191198207d463084d50749098639f8e9f2ade2b320e9c03707421694172811d2b821cfc74f81d302b258aa104cf891e120a820e4c0370b0a188c83b85c10cf104de01b85850c4604da0d6c0370b06599a0c6cb2b006d043e8d48036805300dc0148b63021e0b647e38fc50b0e3daa098cdbb033235fa053c47f01ed025601b85650aba172c3848037012a04c42b2837b0ade15ac2ae85cb01e612fc0d6809f07a62eac0158379058e0634130852115f5025601b81ad026215941bd856f0ad615742e580f3097e1b8c37080a71dae0634b358094835b00dc2ae8131039215941bd856f0ad6172c07984bf17561b8c1bc86e106de1b7c1ba92e528b606b4104846d182d0826167941f05463b6c94e41ad8dc61b841b782c907b62144b358bb9170608945e1418d806e15942ae85cb06f615bc2b580f30262072425f8bab00561b8c1ba91ed05fa1a5c32f8c1f031902562ae81c90dc20dec1b78375059e0b1c04a80a72a920c7c104847a82e72f4c5e7850717b904c601b856506f615bc2b5855d0b9603cc37086e32cd606b425f802b087e11140b984670dae04c4565957b03d214a2098c131061e09cc5e9430f94b62b8c18781a50a12269c59a4131972a2f54098873b042e2eba233c0370aca15742e5856b0d921494565846708e7303c5fc85071839119e2b2856b0a4a2b2c0c894c50c362dac58c801516bd09ce4d48715044a18645c84173806e15942ae85cb0056)) (q (ReplayFast.packedGroup 6 0x1ee030824b03ce018c27c8265020a140c0c8807b019a36ea03dc1350f823bec7b78227044a03346208d41015e35b203bc03d0202000c031812d0a06064403b8d751b1a36442f481350f8a1fb41b8821f044e184c6a78d632086364a03bc03d0202000c09683c2807b04b401e8d8f2136092c08080030622093c219403d84960404001812d0622093c09e81a302ea112c2098061049609342af855d03ce018c03d8105007a4dc40d3852300ee22841f086d70c16432417990fb1d762f2c958828f1ad501de06d80771141029e1648251118501de6c28c8c807b05d41258063020a140c0c890e7007a11ec16388a107c2387c7128e1d0186388a01ec1a502ea093c0d981e90896104c030826500f6140c0c8807702aa042c6828d571afa36e401e830b02c501de0d2824b049a157c2ae81e700c609940828b9f05ea0bc4119837d062601dc0f885e525620a3c45081e700c613e41f0816d1c3901de03b80a68367092c216824c82eb092c126842d00c6079c27c824f03d24bc40b6cab908be371209ec1010006079c096806309f2092c082813d2136045c6d6413d8622093c12585250d9a0eaa080c12d04960114024805b0a0a15641bd80df81be0eaa001c12d0322000c0308023027a04046748ce719da426c1ac8cee8203140c0808d75022235ea080c1011af904f600180611eb6009409e8ef9213614a20a5c0410db103ee07d8d4e827b009469c80611eb604f446782171aa104f603083d68007092c0828069087e11240018d9f025a36240c88503025a069409e8175049604140348d9d0bda044409a87c50fda087c66e93910c220dc209ece291c6a38dc0888ce8800704b4125810500d2112421f8191034e052c873816d027a000c6bb413d8496041409e806882db05b472885f51cd905b62f685eb1ca5000e2818d51043e39447338d291cda00f418584e1026a058c3e080031df60d920a5c24b020a01a421f8449029605b471b8217027a37f20b6c43f027a089410c8df6829710fc2248deb1bc2087c6ed813d818a079203dc24b020a119c24884d1107e22c427f807b00d104b61258105025a124441f90aa825b009c096860d07d60b8a096c24b020a496469c812d0496041492c8d76825b0524125810524b208946cf40ffa0be438404c82f681ef175428b8956815f094403bc0af016a01dc27c40c3818617c206fc6cd0a550026004800d00d103764c180bf10dd032671e83591c75030e775813481470bec45040a185c206cc76640919572129c450408f870a54c203ec4d109fd018e12e8063049e01f40d2842b011e0974031807d034a10ac170884727222f9c05083e1017101f618880630d9a06940ee40638622018c367807d01210286125810511410246474824f011f07a4294407d80c60c4424886c904ba0b84235824b020a2f9c00b8339169d018e03181a704ba0b84248846b04960414127965506220c0403e80250dae148c602407d849601f2031c24b0622093c031807d8d9a426c292406389220974170831108d61bfc1de81a704ba0b84248846b0896148c36b92ff23fd00c6018847480af0014167404d80ae018c08285610aae092c20d807d009a12740178291019e017404784e7027a0e9a047c005072a0e1c232822100e5017602b804d00c60a4403e81050496106c02e905d01aa018c02b81050496106c03e804d0522017482e830e80e703dc28a404d820a1154002808f014601340f68204809b01f4031804d01ea015c082824b083602441f9808f000a01cc24695de80e700140478669009a03d4150807300ba07ec85085d922820ee49c84073814601f4031804d01ea015c082824b083602441f9808f0cd20f6c22a85570ac200140618395070e03dc13880730ba62914a9480c90de6028454c40c9a5ae0d3c50d40c381ea018c02e8057000a0bbc3f880a501263ad49808b9f2a16513c9378add06be0e3415180c2814702440478669009a03d402b8063020a092c20d85570ac2017400280dd07561fc405182ef014a024c75a9301173e542ca27926f15ba08ec8e240a380c6013402b81050496106c04883ab0fe203741ed845500ba491c204867d04be0912048c04d00fa0c44031805d00ae024480784772a82024c36780a281230014031808f009a03d403e8057020a092c20d80df019202446a1822101ef03dc1a0814a81ef38ac19b8e328123041402680f5011e024400281ed0cd211542b390b30542081206fca330eae397a048c07d00ae018c082824b0836024406acd8d1b3a0cd46d54091820a092c026807d0622015c031841b00ba001404880c981920d041758e0a8193384c19b8e0c81231b3c048408f809a01f418881050496158c002808f03da018c24a80570836017436780c920ba0bf473a8e61066e395a048c0dd01aa02441c9871681ab0adc4f540c980ae029404983cd153e239406e408f80fa015c03181050496106c22a800501be3b6c047941d019243ec7ba40c9800a013407a8105006a015c047941d082e018c125841b014a08b459483aa811f041422a8edb006a01f4026856500c6017400280c9014a20cc0fd808e8193041422a8edb00fa013402b80630496106c2b1805d1dc6032464f840909f103262038424811f0bf4aef404d81aa001403e8109011e032402b8063020a092c20d84550aae158401a804d01be) (q (ReplayFast.packedGroup 6 0x22841c0808113e501ee1ea81e7088210ec02a846d09f2174c294401389420b8424283d500c2016c28181e70026110421d80550842407423684f90bb2177c19894310cc2059c411401389420b84242806100b6140c01683110dfe11ec12481e7049e03fc0d2816701963c34009846d09f2112c04c88070ba6495c36795ff04060f1c4c1807b15260edc0e140ff87aa0f1402d850309420c4423d94c5083e144480e86c907ee0fd413381e9298a1adc35685e5062214440d3856504920b5c5cf81dd0cf6191c1dc80ff1d7a06f20eed4c50a22079c86a83cd059e06f63cb8cf4825f111c21d844515960c440de81a10272069c20f83d50aca0b8424283c500b60924013822519ea461c21882f105ea2fb40978f8710460df406d828d11420f8410f8d4a837b2b2c22283110d92093c21d8447037a04e4133841f03ba119c8c581e9a30e33d41748a5a83bb107c87081d9844a33d20dec445049e111c0d2873b09ee438429441a185c21214065960f022a06940208acb07a610ec22381a1002e1cec29483d3230e10c41c9966c834306f40d084271af506f64468aa0834341bc74640cb87aa1594170848507ee06940228041159610ec223802702ce004c45081a11046026406d84c90196196c52d9187253206f400b85071aee367c1128d388343079c1e682cf057209e208bc027022e0b8412e8acb03420f8c07e80a2822f009c4d584070bb212441998acb01fa093c1d38117255e30620e6c0a305a9072e05688f6838f0b043dd41b38662068e0af8a7b02b6261a0cec19d159504061dd810103c1067647b817782ba26320baca5b015a331c54f4163928e2b4c562819d131901a62688467049622c441f806882c3010425d4155859e24dc1634149a93e0b1a09ec30d05c24e3a09ac00d098903f607e903d0086003416c80fd207a3674021800d020b36e41a58daa81930e1495c40a1877208ba021c08b0142403c21180fd026a43fc0268027020a001409e80430542287c02680a1201e108c07e813521fe010c47b8f3d001a0322021c04d11ee028407e8f3d02920034021831108fa08a40aa82e5032e34041a08cfe82ab36ac2448d9c827b013447b800d0142403c17084cd084603f409a90ff1e7a09ac18886cd01b104d60508149201e04d42b09005001a1b3c1884135814213a4807412d89a2553207ec0a1049603f427489aa81fb003424840a1801a028484d800d084a0c4407e86ff0779044e0068310820b011c035410385c23c344588ea881fb0034126824b2079036611494c525ad003607e800d0396036401389ab080e09f476d40fd81fa04f406c800d0c4604b2068c26301a103f600680d92035003607e815502c2013447b81cb01b23cd400686ff020600140828107038e11bc068410595960d441d640f394120adc4ce400d82c2009c0818005026a058407e8155001a10740e580d91e6a101c2028ed30bb6119c13182410226253c1ed8243133a04148db902709aa03ca082c10504dd044e00281cb01b2058479a81031da6098c120849f138e101409a80fd02aa003402688f7022612b42878ff706be0dfc52d8835068a2672089c49f138e072c55c80d9039a2432006c04d11ee072c06c8007080a003426884ef04e6001c00780450225003606c81cb000e1014233800d080e182400284fb1e6a02c40b18357085e2db40b6cb69069a2d820b1cdcb1ae6088c6a4416181fa055409a813c82ab036480040fd81fa036478e81cb0bb204d4af6813d81b20eaa07ec005027a03f4137413d81fa00141508a26826b072c09a86290c4a189c24f80d9000a03f480782a1009a23dc1378a0906920cec18a8351143612f450f413581b204b632080050206298430080d903960584081800501a104465048a2912b6287c35e8a1a821709bc5134105842612aa079c0f306f504061dd8177257903ee6308f7081f30bb4173837681cb0d7c1e440c986a228d406440df8d9a063206ac30304d1019e125846700cd03261a882c11cbd02ae00280ab098a03240048aca819318940028629058253146a88d77042e34e4022951281872a4c057837708ae37840728ce8815f0d0c19e8a3081570c443678625049e063456580ab049e53140508149034a13ea055c5d908ce0b8420180a1861e0352031c47b0082189409d80630c52188c0028157052a3b2c04b913329b62b2c050804517fa01a2050c2af081d025e00282c91efe0ecc76740638c4a005a004c003081a092c17083d506f6000437f84d11162143425e80b1014100060008003081a002403180de80030004004c24b020a00f4188400180c6092c082800902de0694001840d07561b3c1e389830d9a005c7ad88cf02d2092c082819101563a8c01283a90602076404b80dd037a000407d8d7480f7435407c8a9480c701ec4d582e104960974234837b0dfe02c430f80270cfa10240a4810500c602840d380af0026010c02382cd1db6030ca78809f059e021a061d0dd2aa64c4415382c71ee902be12581050011028612596410a3e0282031c02700c501ee4d582e1049601de020837a80c7052433e86d6807b12a417084c48007092c082812d0202000c01e863900ee018c0348353004a03241128d3a80c7079c03184f900f635e40668d7e80f718e4225841304960934281819100f636ac0888ccd034a087c6a9842b2721) (ReplayFast.packedGroup 6 0x1e602680791596002403d8d670892131203dc009009a024203cc0790a063cf420c40798892140c79e83110d9a104400b4073888e045a00ec44b081a00bc0018073003a337c672821f1e12336a039c40d00063c24310401d805e064400a802f00c6112c0c880731c22007427183610252117c23087c11c46314c77d85d306ca17e46994073881a000c0a2821f1e1237ba031ce1b1c1a3874702814519c100be0d28012802b380c704801519bd008e0398d7a802701e4030804d00c6004c84e86cd03820e5a009c07900b601ec01180091e160134565830500263062011c07b0d3e013401e8023061a00b4017809f0d72033c16781e51ee9008e03183d3034e047402680230dfe228455c894727961cfc39988090f0a023c15e8086811f00f44bb92811541021e1c2808f27fe263a03dc04d00f207040d386d721ce2b2ca62807b087e3c2404892f080f710fc03d407980f21034001903c80f3013404384c500122b2c0318079009a021c2628009159653140d38063009a021c262800915960dbc1ab86ff01620eac09c816d08d215cc1c48686810f018c04386cd0195021e026838b039a2b2a011c04d00460f6c1ea849b15e2506497b402389360f6c0f0835f00460c3404f92e48047126c09083db15e23f7c25180630dfe00f401182c7259a02444508ab905be021c0e086cd01b6021422789171ea22522043c49b02423f7c0d383db15e2078425180868047069c01192f70935021e04b808681b7314c627821f1899021e966803d058e021c12280db06be038c4579115108e439cabc40db88623dd2043d2cd007a0b1c0728086812f2b2c0318f3d00f31b34a62406380f20c44031843f08922b2c09c841f034e1b6c87381d880c70c4404b8079207a069c5728062812f01e481e8396812b439c7ba4079800612a42068a1280c70eac81f86da807b00f423d404b81220b84126403d820e128403c81ed0552013401e806100960e3c16480b315a626341d793768097010401e8449088a016c02681ed1efe440c15f820b009606cc36d404ba79a01340f68f7f057e036c1578191191a31a46428015191500f60ab82e109ba018c0ab804b007a40f40268ecb012a025c15783f0812f018c30480410db502560838edb007a40f4031804d005a0eac01383ff21ba182485580ff209a53c448e90828097018c0b4804b0d6e052a025c169007a018c0ab903d075602540f68027081211a40a08097035e012a04bc04d03da009c82680631d96046415f814b0c56010404b4119809a3b2c01e903d055e321c646834d1915012e17083db09620ed414a857300960f6408c416980c6055c170804d007a041c26e8ecb008240941bd91bb02d215843ad88b1060e117402281a519a613fc818903682d30dac1b184ae80c707b401e8f3d03d2018c6754157809a1312083c1ed07ca12fc9f793ad20862b941c7810680f30134450404b800a01e4142804a814f067c7a1403d814e03f4020803d08f5029e08f8157009a000c2068041029655ec35a9391014e0f2c083d0a10a51029e0838003081a010425485590a0a05a45c5928f03da55ec0a586b5272209b40268ed701b6029c29441078002000c206824b08ce1344083902d0a1a06947d8415783da055c23d41fb9ad207ec662420f9ad233146b081fb9ad605146b141418282119c9238be1088a09320a1cd65069a35aa0a0cbe1028603fa01fce3b1c6a1224723400f8282019c00781911982008c107803f0a06107c7ca8072807f33ec0fd8449087e35f46bb803f0c2e084a107ccc10282019c007819103f6008c22484451aea13846c1909f0367439c29441418282019c007800d00b2093c0d9824b04ba149c276909b0aba157c209843b0407003400280e1032233046b08d7d02a206f405b90e9043a35320d9c00d001e01cc5654141801e119c101800d092201cc67d8cc109d611541888059090a137c033827f0282083c10c8d771e1206ca10cc017007e1874109c35b0f3e3c9c095420f9af21bfc7858d77091236043238d7f15720b144a18463131655da039ccfb083e142c84d865300e5050667d800d0922079c2338acb1e22107c28581410559080e033800f03f610fc20f850d159507ee0488d7880cf003c08f830500ce0fd45658cfb083e142c84d8073a03a005a033c00f07aa047c1ed8acb0a6a260c0ae8cfa801f01cc170835101fa0644565824b049a019c66080230ffa3e5400794611aee1f8c19b946280e70d4407e819100e6019c5654073935604d407e819100e601243fe8cc083e302b461241e98bfa0f7402086d483c7078c01192af1c9a126a04ac367012902d6b058f59016901760f384f88087003413d805d008604344c682430cf504b6096818c80bb010c08684c300ba23dc3348a9f03d22b4c4a383490b4603220f4c00d0cd213b41258acb02ba4d3456941dd958e25249f18aa083a708841a3834903a228fc29a8a3c8387378c6f285071bc106f661a8d7d1af204cc6ba4167873a4fea097c609091e432458b90a709024202082c393248503fe07e80272669032e06581d30209032e1308d9c813329141264081884a103400140138a061284188801300f602040d0812f29890206188807b05c2121437f847b0492079c127846d09f2112ca1888070ba63eac28886cf119e0a8413794c52b4e069418083c71526)))) (q (q (ReplayFast.packedGroup 6 0x17402b4067800a0b847d580988037002401b8027000a01b403082bf0766079c23684f9004250542fd83730036427c1c8891d02fe07f2022c001004e0024002946d03ea0184036844b0072427c1fb8acb01022f9c04f403f85420ee41034027808a03f408f803f00e6002403081e7011e011414c8b8707ee009c000803300ce11e408481d700d200ac14b863680cf01841708481118a029482f87971a8500fe0478045001223dc0398243011600cc01f82a1118a3dd48c3905f079e0624221806706922a7a01fc08f008a002447b806100b201ec03983f707ea090c045800100662fb439d86330bca577c86a8229012e34cc6b5822500ce00fa04bc9eb056e2a641628a930a6a1224693408f80120184022805900f60a645c3807307ee00041708097011e0284039804505322e1c1dc802b05c200041fb800900c2016403d809700663dd43fb87471a850286039804505322e1c004806100b250740198f7520be00ac052818a812f092c26c864b26a20632047c04505322e1c0398009048600cc0478189077209e4015c02b230e4cc482f408f8002023c03983f725860024030804500660b8431585e51e42114424080a520be09e2022c073004e0004004806100da427c03293f307ee0a8402292c3012e2b2c05580a105fd02ae1508acb01ce0286050936a811701cc0138001001200cc03083b3011609fc036909f00ca4fcc1fb8b1d054201140fc92c3045e14ac6a1822303de586444e408b84fe0ecc039802700020024036909f00ca4fcc1fb82a1008a4b0c117852b011d01ce0008009006601842258009008d00ce030803700650186006830500d900de2238046806700dc01980610542233c31483b90235018646284fd0ac6016e1ea804781fa01b201bc2e10bf6291423f88c5006e011c150863f092a0de201bc02109d20192019d2c3026d00961168edf05420d7c07540098002002400f8305004a112c067966a804b007c182800900021834019918720be0e4c01b831b00e6035c030802f00b60f149809525003a00945f6862b2cda0a84097856309e9009682f9187072600740158ebb009a00941478f2d0c6d01ce004860d214e01340124061888e007a02ec63d15a900de02682e1003e0c14242800900b650c47898481162e009619c8006803f00240268025005e4cd200ec04d007a0b1c1c1800680130134000801d001200bc565801f008e233c3149099094600dc826864120523b2c010944307ba05ac1d6804d007a0d3c00b83a90a0e037454983431aed00de00e801f119e128c0268047213218a4017803d060a018401b805d00ae2b5441186e5048d0176026801d003e233c2518047213200dc03083050c52568c1dc802f000e031c1168ad50636208c15186e52095007e00e804d007a0b8400f80070706031c116805d060a0f142238485006e0a8420b829d026e0da4aad4037806e3a8a02ec04d01160a8414f83bf1d95007e00e800100ba0c1400f80ab2051007e182808b00e600f41638ae50942015c1168239009a0024565802f0c720b8422c80e301763b2c46f83f9098212d4241816b00261b3c2268159015e070c00f80c31ae9007e0be8ced1c5a03e400f40af815e0d3c0e340af894600f40578a928187128c017803d066e0d3c06140e3860a022c01e8057009a00bc0aa83e903d501ce01e8057009a11c44e695eb03d6055202ec073007a015c02e825901b7079c27e40c7809a00f41e0408f85fe2b2a00ec01d009a00f41708021001200bc009804507d20c141e283d5090a1594a188d430e8e001c163805704aa208c08a8f2d0a510206093808f0101007600e8528811f089410f8ddd20ea376a040c0810656085c6ff85091bf902066f68deb0a12344a00ec01d060a013404080072bbe031c06d8221011e312a06dc04d011e316a063c04d044e088c45080e91891020600e8001060a112c1fb83c500b600e401e800915960b1c02b8283050e0a2441180d71a8618cc063822503ee05cc04040c780122b2c0f784730103045406384c8803b000401780ff0755000e01e83ec800302040008003060a079c23640038002426c00e800301b6015c1ea80551ee9036e0b080008007000404080030c4e2b5406d40038102029400e8001060a103402493b700063c247ba8259148a0f5206bc2e10bca2b5477b401d8002035c00e40db860a0172067c2e1019d035e18282e10c4e10e430085e5019f11442e085d309f902c60f383cc803b007402680b1000100760678001060a1034170804908760094a728003090a3c2416184210bb207e406d801d07060a8401b80d6819f033c00040db84a6094424340cf807a02c618281e7060a0f34024843b011a539203bc2e100ed01a62f290d503f1000681e80fd00da01a4000409fa14e132204bc2e104b9023e07488a081030124035407b8362107475a817880d7496421d8027009a01aa03cd4610ff900561c682a4800f00542508079011e01ec00380610102106c1c3408f804e01ee03c802f041e0134017933500f60134004801509420c440d0801280f70134048801480c7438421a401580f200bc03181fb00f200bc0318191002a381a031c063088a359a031c063001240f4565843700f2002481e814280c701e4017807b02ae386c70e8063069a009c2038e130bb20cca03dc079005e000c12b840d070d) (q (ReplayFast.packedGroup 6 0x5c0028651160a00c482d84c30d9e010c26385e30066199424e8009119e00e401f40098226013400b800500561b3447b8035004a00241f78b090312068c67b821b001d00e6467829721d237ec0ba402b8052019c0154021801a09240148021005700c47904021806a011400b80fd00be015c5b28021007201741118d3900560a5c10e8d5080bb0114244805c80af011402e808900e100860228639006a017407a80690912364c0108c42808b009416180fd0876005c0128f09000a0a84104802901ea076c4234035800a013401a8cf91ad223dc0cb8d60806b00146b48d61000a0024012804d21fe33140cc88f6802f00a407e8113008a1b3400b804d11ee003412780591e8611042238035004a0024002805721fe1f0c0c48187027e13fc084826f05ba174c196835f26ea054c50f80ad0a0e333a02bc0fd0226011422086cd004a0e5a022c0fd008a015c21d805d27b203f4022805708760174031848906e9018e02e80050912359202bc00501c201ac031805701ea358c6b58133186501ae012800d000a0174784897080af003401480250012018c07a805700d6211c7c4406b80c603d4022848900d330e46cf80211b11018e0028029001a04242e981d6808b00a401a8dc7005200d401ccd81000a089c6b7403581fa3f8c01a83d5108d00c62f08001108d009607e800d049e0c44012844101bd009607e80250052047c42395a3001a1244235800501c22ae47ba85d300720112012c02901fa047c01282cd202d009607e80290062047c4238059001a199402f82d302f64e4408a804d049613b42488f6b08d608b4188824f000a03845b782a1004a0d7c07a91732cda005c0c6844115722d3c01cc039044e06f2018c04d11ee330407e800d049e141420a8491062200a412e90c50d92047c332822d108e157402688f7049613b40028651160a00c40a88781013a0e4c0a787590d9a554c10885d304062ae405c82270071010e32f808d0cc100a603d80fd001a022c0348029088e110402195cf2a4e1234036402980d203f403d806b08760594039807b00d203f4035843b17e60034014825d011611641248009009a17a40318c871916185c244837119221f943f58edb0f363c9c2059035043a137c6378c7f02560624194821480c701cc03d806901fa01ac21d800d0052097402c925f01161164245821d1aa2088c6a1918721c22fb479f402981fa0164035925f087601a40458459009a23dc00682490986001403d810900be00242ae830d08ce123c87085d91db600a40478063016e43a4952826f0221018e026807b01fa01a4035843b011e022c22c846700c5023e233830d02a2072c634848b199500a6233830d01fa10ec02688f7001a093c282802900c605d2035c069011603f4006844b011e09740358dc508be363a047c07b000a3c2416182a1021501ae00680fd089601a40458459009a23dc002807b02120164039855d0abe0c34233806b026208746688d5902a202dc31a90e880d7013407e88f70986117c54f83491ae901a6045845901fa0014006807b02120164039804d00ba36bc6d5806b0882362c6d6821d1aa63c2477c825d08561ae401480170c2a01a2045c0fd000a003403d810900e6079c55c811f09f202941e6844713d6350c11f82231b8901ee00680f509922ae4006824901fa03d400286a50876017403d8489011619ec85780d0811737342318c4280f736842318c3880e700146b6800d1ace079c07e805900e635940358d6309f20332039c0051ada00346b3848b190203d426481ff186501b622f8c8e80d333240668ccc801301a4006824906221bfc004804d11ee03f4261806d04860c840e28a9f00e6251c2cf866f14fe0cfc064407395020cfc0ee406d8486289a004c0fd00be0022034c00d0925017600680731a020174006806d00d101ce02e800d00f601cc6bc407b81fa017c026800d00f607142498f6a80f703f402f8059009a00347d2824b09da06140964073801a36ac0068199199901b60cb8daa80d300346bc406787a6044a02ec04d11ed016e1c28a9e808b00340028d671ac6118461940399b5a363c2308c3e806f00f447b40278a6a2b2a010c0e90265002e00580210639006e0ca8199032e319a004c3db020100060138009008a00040308037003600e402e80670f86001408480a50162016c6a140678002006c0228009008e018401b844b07ea23dc01c800500ba2b2c17f869f03a214d44c18a1b09a6500c563405d8036011400480470002018401b88f700722b2c22583f509a6130c02e89eb055603ca02ec49d02c500e600488f7008a011c0008061006e112c1fa8039003651b49d2909f11420abc0fa84d30cf6019c02e82b31596286c1fe85351469019e01c844b058e01040f386db159604bc040405d994231c464e85091595016e002852f1902122c6b24057800a0db427e40378012011c004803700c2036c00d8009006e0184022800105c22314126824f0622291436685d31a86015c02c88f701263ad47a1805b031243fc08181150d9e0014180832d0762074c9ce405b8012000400d8045006e01840e4831105c2093422a86cd01b223da02bd46d159607d4a6240458496002402d401b80120184170825d0036009e004806105c2121200dc027000a0024a0b8009004e00140368061008a00dc00d806708fe) (ReplayFast.packedGroup 6 0x340128021003e23dc186824d026a0064087843f1ff22b2ca62869f02ee026a012c001061a093400f81350032043c0ac843f004e009487f40278002003400c801f00420c341268135087e0564087829b092e00ac012c00115a6026c4c686dd0b3e1a7c0d59459157212f42928755046e2b1200fc00107aa003401080468033004454f800d003201d41d18ab90f5a003451384db097227ac05d82bb23d61c7c95d4019801a001401084b703c5005600880150072007c550800d006e0044087827d059a3f7c968802905c200d4565804f11ee009429a8018803f00e400a801f006e009c4a4802980220f4c0a48d72804f003402788f71292043c13e82cd006a009c49f401f801a00e400a803107c2007a012c00507a60094a5a8c46803f00040028191003e0f5401b802907f600ca014c029001900c6000800d002a00e400f83d5006e23dc02780311ae60f4c01480328063004401882c6806700cc55c40318002003402783d5005312e405d8e891571007e1c28037007a00a447b802d0062007c1708467006a04d418f401f800200140068007005a00c400984a3006e0044087824d026a007c1d583d708e211a4059902b0596560446183d101764cf200fc96d003d00a601b8191005204d4170810f15a500e601c803d87c20032014c001000a11f403c8028807300544a380390077004454f4039801a00dc1c293ff0f061e244048731228e289c25c80bb01e100de00280010942012a00ac947002a2634006800100220ebc02d936315720b841bd8051001a525474f8783057a4ffa00ac947001a001400a8ad3021e0f4c16682b500260b8455c8085188e04f40c7401591ee00dc00a8ad2806f251c4c68011153e00342d188f7017e0d24214401587a60b3415a8acb03120052018c001006100d66e1836f1b5500ce019839f145500ce0069365129100c6341910503bd00b60b78012805700143b440158a060052012c3d306b9008e0628f5a801702f40054021807a02a200bc0bf18c900560d18d0c8023000402084a50002001402084d7007a00840028015002200f400b8fcb274a12c200bc005007a005401b84b3002d006e00282ae802f4ebc157801b002e31b40c98ca4802b005402086db0046182c00a8011004617649c88528804701041d9801523961d6a00ac015089211ea010d4610a0100560028281000201da008c03d11ee010400886b90296145c36a8021002a190431384bd01a5008600080050022010435c814b0042060c28b86d5244a0ec415a84d709ea0c9c31e905b004a13cc1bc82770abe1004048802317461a7430186bf1dba2ae418480b501aa0752012c04100221ae40a5843d0275008e1c68e21014e5762010c52b04ea10f407b40118002010401e801105c201841bc401180220004002804109ae00f49ee40118082536c0084017803631e2008c001000a005c01b82b50082135c008811d159622845698947131a3e3c3a6873327962ae2008c001002e004401b804109ae2b2c010898d02ba30bc6118199185900860028020802f000400280370762010426b803d0962005c27881b907be08c41c7832303e200860df88a0802300f4010400184962b2c00288a1000200f4023800500220d5c0008037007a155c2b0806f0076008c0128cc1088a22c483c946d02990096000803d064e00aa011c005000200441ab806f00760c141258037007a0f6c0118189064e0c5c88191bb15720e3c79481f080470004008835700de00ec15484a1006e00f41ed858f198205441c691bb00460f7c29a839b25da260a011c3db000200f41258189006e057c681401188f6000600083db13190006002800d004a11540118325049600440168acb07b60abc95b8e9f0ea61e0c409800105b6452c102854d010d00060068001004b1154569402388aa2b4c00288a1153e008c0008011017e0014125802d0b1e155c2b08947158a462c214834314b5008e002824b159600049d483af002200b496590d90e9a1ccc4a38a7f13d651f40da8a5a800302fc1d792cb0ea21c74011873100020ae437f89eb257612ec55c4001817e0ebc96587510e3a008c0028011049600b44a392cb0e9a1ccc02d936315720c1400081b7158a15fca3e81bb14b604740824023800a1bfc1258acb0b1e0b040518499089e2ae4000896d0d01004600280250046004412585570ac240f4329843f116208f2012d09b0021008e00880250062004447b824b15960f6c0108055049640f484d843f1982008c17c84e4806323dc01a8151198200c4008824b00a600ca01ac005002201240058064806710842f085d90d3900c60088025849640f484d8653087e407436b4011804a092c565801111ee0f6c562819d259d0046012824b159600440028561298a306418886c90d9a0244a1480ca8023009447b824b15960f6c2ab8561002241e40ce844506a2340a008c00511ee00946608033063251e43fe8011060a52ac0184033800a092c565802511ee33041ed856124f2051c0ce8d0306a2112484f81ad010100c6002824b07b6251c4508ab9033a01fa015c00504960f6c2b084ff088a03ea014caf71b55009612583db00430014a3681f4802f010414a400d800a2282004c0bb097100160068021005600146d68dc7008a12246cf400581fa044c01485fb0d9a013447b800d03ce111c02f80590056))) (q (ReplayFast.packedGroup 4 0xf400b810d012a048a00dc2b50006140c00e8028802f005409a827b0015005600586ff05c2003a001cacb00161bfc1498acb0076000c00586ff000a2ae400b802100360e644a3801900621d14398801480431bfc05d802b131a0e640c09059128e29fc0ac80190b0200c419f87450e861e9439e804107ce066c08e812500fa2b1200dc03b131a0e8400280270ea21cc400f8024802f001401d800b0dfe00fc00b89470732263400d8775004e1d443988024802f2b2c01f8ab9000a000c01880450e6602ec00d87850302005c53f400391ee004456582cd001600b44c68021128e1bfc254831100460b8455c805b00061ffc01a402d805a2b2a00bc38502cd003600b800c800b001404840459d120032021c0c10019010611a800c80430084006403f800a020a01cc201001900de0028c36800300041064035a6c60032019cc65001900c69ae800c80530014a734027a5960032012c0f10019007e15e800c80330214006401581da0032007c00106f5000e0068ab9010a25dc001800f15420ebc02d9362801f003416682b51596299c0e78c650ea1002e0068015003e009401088f700320044005897714fe0cfc0078d7a801700540128029004e0034002802100164fca015c0bf001900a6006801f004223dc0ad8a7e804f2c94006401f8002) (q (ReplayFast.packedGroup 3 0x10436e87a715461d24018400780060044000859908ce2b14267830d128e005455c8575000a001c00b88f700262ae4227801903522a8436e80430f922824006803300122632009c01302b2006400f803905a201144c68009058d005e2338ac5061a251c001853515f1001e017801515720c344a3801908ce2b1400188f7006e14d461e400180161bfc00b810d0002132c338817100161bfc12d800b0002001c00b86ff09960a2c0868528800f002c37f8001099603bc00b810d056a004401e86db04561a5c0038151039607cc66f4001802e043400586ff0db6004401e82c7000e006c00882c7056a002c37f800111ee) (ReplayFast.packedGroup 1 0x2c37f800f000200442338ac5002a2ae40028575061a251c00184cf0b3200241f380068013113c00c81a91bae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34726 : (runProg 6 (evenMask 217) (s34726,get4 s34726 0) p34726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h68 h80 h84 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u20 := (R (R (R (R (R Z5413 u56 56) u62 62) u84 84) u120 120) u126 126)
  have good : Claims4 f s34726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z941 20),(R (R Z5530 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1756,Z6596,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7629,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z4850,Z256,Z256⟩,⟨Z1174,(R (R Z5704 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1974,(R (R Z7070 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z7829 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u68 Z391 68),(R (R Z5071 u62 62) u126 126),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1357 u92 92),Z6124,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2188 u108 108),(R (R Z7299 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3274⟩,⟨⟨Z557,(R (R Z5283 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1501 29),Z6350,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4742,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z1000 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6886 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),(R Z7671 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),Z287,Z287⟩,⟨Z1197,(R (R Z5749 u56 56) u120 120),Z1197,Z1197⟩,⟨Z2030,(R Z7111 u108 108),Z2030,Z2030⟩,Z3018⟩,⟨⟨Z470,(R (R Z5123 u56 56) u120 120),Z470,Z470⟩,⟨Z1400,(R Z6192 u92 92),Z1400,Z1400⟩,⟨Z2232,(R (R Z7346 u92 92) u108 108),Z2232,Z2232⟩,Z3339⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z5430,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u29 Z1556 29),Z6412,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7456 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4771,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5604 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u68 Z1854 68),(R (R Z6941 u16 16) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7711 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4967,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1230,(R (R Z5841 u62 62) u126 126),Z1230,Z1230⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3042⟩,⟨⟨Z500,(R (R Z5176 u62 62) u126 126),Z500,Z500⟩,⟨(R u20 Z1421 20),(R Z6268 u108 108),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2257,(R (R Z7406 u16 16) u80 80),Z2257,Z2257⟩,Z3452⟩,⟨⟨Z714,Z5453,Z714,Z714⟩,⟨(R u93 Z1594 93),(R Z6468 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2461 u16 16),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4816,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1143,Z5654,Z1143,Z1143⟩,⟨Z1937,(R Z7009 u108 108),Z1937,Z1937⟩,⟨(R (R Z2782 u120 120) u126 126),Z7772,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z353,(R (R Z5017 u56 56) u120 120),Z353,Z353⟩,⟨(R u93 Z1299 93),Z6052,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z7230,Z2150,Z2150⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,Z5236,Z531,Z531⟩,⟨(R u93 Z1485 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R Z773 u80 80),(R (R Z5490 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z6536,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),(R Z7513 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R (R Z5538 u56 56) u120 120),Z981,Z981⟩,⟨(R Z1762 u97 97),Z6616,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7637 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z265,Z4858,Z265,Z265⟩,⟨Z1180,Z5718,Z1180,Z1180⟩,⟨(R u39 Z1983 39),(R (R Z7074 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z403 u80 80),Z5095,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1362,Z6136,Z1362,Z1362⟩,⟨Z2198,(R (R Z7304 u16 16) u80 80),Z2198,Z2198⟩,(R u124 Z3309 124)⟩,⟨⟨Z561,(R (R Z5301 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1506 29),Z6362,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4750,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 (R Z1010 u4 4) 20),(R (R Z5583 u56 56) u120 120),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1821,Z6909,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z7688 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,(R (R Z4917 u56 56) u120 120),Z291,Z291⟩,⟨Z1201,(R (R Z5772 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u39 Z2035 39),(R Z7130 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z478,(R (R Z5136 u62 62) u126 126),Z478,Z478⟩,⟨Z1406,Z6212,Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z7364,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3378⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5434,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z6420,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4777,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,Z5611,Z1122,Z1122⟩,⟨(R u68 Z1863 68),(R Z6948 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2714 113),(R (R Z7715 u92 92) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4979,Z329,Z329⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5852 u62 62) u126 126),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7192 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3079 124)⟩,⟨⟨Z504,(R (R Z5189 u56 56) u120 120),Z504,Z504⟩,⟨(R u20 Z1430 20),(R (R Z6294 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2267 u60 60),(R (R Z7410 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3458⟩,⟨⟨(R Z721 u80 80),(R (R Z5462 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1624,Z6484,Z1624,Z1624⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7477 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4824 u62 62) u126 126),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1147,(R (R Z5661 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1951,(R (R Z7038 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2787,(R Z7778 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z369,Z5036,Z369,Z369⟩,⟨Z1322,Z6068,Z1322,Z1322⟩,⟨Z2158,(R Z7239 u92 92),Z2158,Z2158⟩,Z3234⟩,⟨⟨Z542,Z5247,Z542,Z542⟩,⟨(R u93 Z1489 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3543⟩,⟨⟨(R u20 Z894 20),(R (R Z5497 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z7525,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5550,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),(R Z6636 u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2575,Z7646,Z2575,Z2575⟩⟩,⟨⟨Z276,(R (R Z4872 u56 56) u120 120),Z276,Z276⟩,⟨Z1184,Z5732,Z1184,Z1184⟩,⟨(R u39 Z1990 39),(R (R Z7078 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z440 65),Z5101,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z6152,Z1376,Z1376⟩,⟨Z2205,(R Z7309 u92 92),Z2205,Z2205⟩,Z3320⟩,⟨⟨Z565,(R (R Z5312 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1529 93),(R Z6376 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4755,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5591,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,(R (R Z6932 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z7694 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z295,Z4930,Z295,Z295⟩,⟨(R u20 Z1206 20),(R (R Z5788 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2043,Z7139,Z2043,Z2043⟩,(R u124 Z3031 124)⟩,⟨⟨Z489,(R (R Z5144 u56 56) u120 120),Z489,Z489⟩,⟨(R Z1410 u92 92),(R (R Z6234 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2243,(R (R Z7398 u16 16) u80 80),Z2243,Z2243⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5441 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z6432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2433 u103 103),(R (R Z7464 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4802,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R (R Z5621 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z6974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z7735,Z2734,Z2734⟩⟩,⟨⟨Z340,(R (R Z4987 u56 56) u120 120),Z340,Z340⟩,⟨Z1254,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z508,(R (R Z5220 u62 62) u126 126),Z508,Z508⟩,⟨(R u29 Z1472 29),(R (R Z6301 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨(R Z746 u16 16),Z5467,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1630 u16 16),(R Z6504 u92 92),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2491 49),(R (R Z7482 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4834 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,Z5679,Z1158,Z1158⟩,⟨Z1963,Z7056,Z1963,Z1963⟩,⟨Z2828,(R Z7797 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z5043 u56 56) u120 120),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,⟨Z2179,Z7249,Z2179,Z2179⟩,Z3245⟩,⟨⟨Z546,Z5257,Z546,Z546⟩,⟨(R u93 Z1493 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨Z927,Z5510,Z927,Z927⟩,⟨(R Z1736 u33 33),Z6560,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2527 49),(R Z7571 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4734,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),Z5566,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6660,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7658,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,(R (R Z4887 u62 62) u126 126),Z283,Z283⟩,⟨Z1193,(R (R Z5739 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u39 Z1999 39),(R Z7096 u92 92),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z5113 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z6176 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2212,(R Z7332 u92 92),Z2212,Z2212⟩,Z3328⟩,⟨⟨Z581,Z5422,Z581,Z581⟩,⟨(R Z1552 u126 126),Z6392,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7452 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4766 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5597,Z1095,Z1095⟩,⟨Z1847,(R (R Z6937 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2628,(R Z7702 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z299,Z4959,Z299,Z299⟩,⟨(R u20 Z1213 20),(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2067,(R Z7152 u108 108),Z2067,Z2067⟩,(R u124 Z3035 124)⟩,⟨⟨Z496,(R (R Z5153 u56 56) u120 120),Z496,Z496⟩,⟨(R u20 Z1415 20),Z6248,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2249,(R (R Z7402 u16 16) u80 80),Z2249,Z2249⟩,Z3422⟩,⟨⟨(R Z693 u16 16),Z5447,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6452 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4812,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z5641 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1924,(R (R Z6985 u92 92) u108 108),Z1924,Z1924⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7748 u108 108),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z349 u103 103),Z5003,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z512,Z5225,Z512,Z512⟩,⟨(R u29 Z1476 29),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3496⟩,⟨⟨Z767,(R (R Z5477 u56 56) u120 120),Z767,Z767⟩,⟨Z1647,(R Z6520 u92 92),Z1647,Z1647⟩,⟨(R u113 Z2506 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4840,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,Z5692,Z1170,Z1170⟩,⟨Z1969,(R Z7061 u108 108),Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7802 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z383,(R (R Z5053 u56 56) u120 120),Z383,Z383⟩,⟨Z1353,Z6108,Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R (R Z7295 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3260⟩,⟨⟨Z551,(R (R Z5266 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1497 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5521,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R (R Z7581 u92 92) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z962 u17 17),Z5531,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1759 u97 97),(R Z6604 u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7633 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z4852,Z261,Z261⟩,⟨Z1175,(R (R Z5707 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1975,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨(R u68 Z392 68),Z5089,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1358,(R Z6128 u92 92),Z1358,Z1358⟩,⟨Z2189,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2189,Z2189⟩,(R u124 Z3296 124)⟩,⟨⟨Z558,(R (R Z5294 u56 56) u120 120),Z558,Z558⟩,⟨(R u29 Z1502 29),Z6356,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4744,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u20 Z1002 20),Z5576,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z6901,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7673,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,(R (R Z4900 u56 56) u120 120),Z288,Z288⟩,⟨Z1198,(R (R Z5752 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u39 Z2031 39),Z7117,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3022 u60 60)⟩,⟨⟨Z471,(R (R Z5125 u62 62) u126 126),Z471,Z471⟩,⟨Z1401,Z6200,Z1401,Z1401⟩,⟨Z2235,(R Z7347 u92 92),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z5431,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u29 Z1557 29),Z6414,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4772,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R Z5606 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1856,(R (R Z6942 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z7712 u92 92) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4972,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1235,Z5842,Z1235,Z1235⟩,⟨(R Z2078 u103 103),Z7176,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3043⟩,⟨⟨Z501,(R (R Z5179 u56 56) u120 120),Z501,Z501⟩,⟨(R u20 Z1424 20),Z6272,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2260,(R (R Z7407 u16 16) u80 80),Z2260,Z2260⟩,Z3454⟩,⟨⟨(R Z718 u80 80),Z5457,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1595 93),Z6472,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,(R (R (R Z7473 u16 16) u80 80) u108 108),Z2469,Z2469⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4817,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1144,Z5656,Z1144,Z1144⟩,⟨Z1940,Z7015,Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z7774,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z356,Z5022,Z356,Z356⟩,⟨(R Z1304 u81 81),Z6056,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2151,(R Z7231 u108 108),Z2151,Z2151⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z536,(R (R Z5243 u56 56) u120 120),Z536,Z536⟩,⟨(R u93 Z1486 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3538⟩,⟨⟨(R Z774 u80 80),(R (R Z5492 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6540,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7515 u92 92) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5540 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z6624,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2557 113),Z7643,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z4861,Z267,Z267⟩,⟨Z1181,(R (R Z5721 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u39 Z1984 39),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z406,Z5096,Z406,Z406⟩,⟨Z1368,Z6140,Z1368,Z1368⟩,⟨Z2199,(R (R Z7305 u16 16) u80 80),Z2199,Z2199⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z562,Z5302,Z562,Z562⟩,⟨(R u29 Z1508 29),Z6364,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4751,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,(R (R Z6917 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R Z7689 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,(R (R Z4919 u62 62) u126 126),Z292,Z292⟩,⟨(R u20 Z1202 20),(R (R Z5777 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2037 39),Z7131,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z483,Z5137,Z483,Z483⟩,⟨(R Z1407 u92 92),Z6216,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2239 u108 108),(R Z7370 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3384⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5436,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z6424 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4780 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1125,(R (R Z5613 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z1865 u108 108),Z6953,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7716 u92 92) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z4980,Z331,Z331⟩,⟨(R Z1251 u120 120),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z7193 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3080 124)⟩,⟨⟨Z505,(R (R Z5192 u62 62) u126 126),Z505,Z505⟩,⟨(R u29 Z1468 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2268 u60 60),(R (R Z7411 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3460⟩,⟨⟨Z722,Z5463,Z722,Z722⟩,⟨(R Z1627 u16 16),Z6488,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7478 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3735⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4826,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1148,Z5662,Z1148,Z1148⟩,⟨Z1956,(R Z7042 u92 92),Z1956,Z1956⟩,⟨Z2802,Z7783,Z2802,Z2802⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z5038 u56 56) u120 120),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1323,(R Z6074 u108 108),Z1323,Z1323⟩,⟨Z2159,(R Z7240 u92 92),Z2159,Z2159⟩,Z3235⟩,⟨⟨Z543,Z5249,Z543,Z543⟩,⟨(R u93 Z1490 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3559⟩,⟨⟨(R u20 Z898 20),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1733 u33 33),Z6552,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2524 49),Z7533,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3885,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5552,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1799,(R Z6640 u108 108),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z7652,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,(R (R Z4874 u62 62) u126 126),Z277,Z277⟩,⟨Z1186,(R (R Z5734 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u39 Z1993 39),(R (R Z7080 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z441 65),Z5104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z6156,Z1380,Z1380⟩,⟨Z2209,Z7314,Z2209,Z2209⟩,Z3323⟩,⟨⟨Z568,Z5418,Z568,Z568⟩,⟨(R u93 Z1531 93),Z6378,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7449 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z5592,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z6934 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z7697 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,(R (R Z4933 u56 56) u120 120),Z296,Z296⟩,⟨(R u20 Z1207 20),(R (R Z5798 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2045,Z7143,Z2045,Z2045⟩,(R u124 Z3032 124)⟩,⟨⟨Z491,(R (R Z5146 u62 62) u126 126),Z491,Z491⟩,⟨(R Z1411 u92 92),(R (R Z6236 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2244,(R (R Z7399 u16 16) u80 80),Z2244,Z2244⟩,Z3397⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5442,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z7465 u16 16) u80 80),Z2435,Z2435⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4804,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,(R (R Z5623 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z6976,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7738,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z343,(R (R Z4989 u62 62) u126 126),Z343,Z343⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z509,Z5221,Z509,Z509⟩,⟨(R u29 Z1473 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),(R (R Z5469 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),(R (R Z6508 u92 92) u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2492 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4836 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z5687,Z1164,Z1164⟩,⟨Z1966,(R Z7057 u92 92),Z1966,Z1966⟩,⟨Z2831,(R Z7798 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R (R Z5045 u62 62) u126 126),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1342,Z6084,Z1342,Z1342⟩,⟨Z2180,Z7267,Z2180,Z2180⟩,Z3246⟩,⟨⟨Z547,Z5259,Z547,Z547⟩,⟨(R u93 Z1494 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),(R (R Z7433 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨Z929,Z5514,Z929,Z929⟩,⟨(R Z1737 u33 33),Z6572,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2528 49),Z7577,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z994 20),(R (R Z5568 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6664,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),(R Z7660 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z4888,Z284,Z284⟩,⟨Z1194,(R (R Z5741 u62 62) u126 126),Z1194,Z1194⟩,⟨(R u39 Z2001 39),Z7106,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2992⟩,⟨⟨Z455,Z5115,Z455,Z455⟩,⟨Z1384,Z6180,Z1384,Z1384⟩,⟨Z2229,Z7334,Z2229,Z2229⟩,Z3333⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z5424,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨Z1553,Z6396,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,Z5598,Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R (R Z6938 u16 16) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7705 u92 92) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z300,(R (R Z4962 u56 56) u120 120),Z300,Z300⟩,⟨Z1215,(R (R Z5813 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2069,(R Z7154 u108 108),Z2069,Z2069⟩,Z3037⟩,⟨⟨Z497,(R (R Z5161 u56 56) u120 120),Z497,Z497⟩,⟨Z1416,(R Z6252 u92 92),Z1416,Z1416⟩,⟨Z2251,(R (R Z7403 u16 16) u80 80),Z2251,Z2251⟩,Z3430⟩,⟨⟨(R Z694 u16 16),Z5448,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z6456,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2458 u16 16),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4813,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1139,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z1139,Z1139⟩,⟨Z1931,(R Z6986 u92 92),Z1931,Z1931⟩,⟨Z2770,(R Z7749 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5008 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),Z6046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z7215,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z518,(R (R Z5231 u56 56) u120 120),Z518,Z518⟩,⟨(R u29 Z1477 29),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨Z768,(R (R Z5479 u62 62) u126 126),Z768,Z768⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6524 u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),Z7492,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,(R (R Z5694 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1971,Z7066,Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u120 120),Z7804,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z385 68),(R (R Z5056 u62 62) u126 126),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1354 u92 92),(R (R Z6112 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2185 u108 108),(R (R (R Z7296 u16 16) u80 80) u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3261⟩,⟨⟨Z554,Z5267,Z554,Z554⟩,⟨(R u93 Z1498 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5525,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1752,Z6584,Z1752,Z1752⟩,⟨(R u113 Z2549 113),(R Z7585 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3868,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z979,Z5533,Z979,Z979⟩,⟨(R Z1760 u97 97),Z6606,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7635 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,(R (R Z4855 u56 56) u120 120),Z262,Z262⟩,⟨Z1177,(R (R Z5713 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1976,(R (R Z7072 u16 16) u80 80),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨Z395,Z5092,Z395,Z395⟩,⟨(R Z1359 u92 92),Z6130,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2191,(R (R Z7301 u16 16) u80 80),Z2191,Z2191⟩,(R u124 Z3297 124)⟩,⟨⟨Z559,Z5297,Z559,Z559⟩,⟨(R u29 Z1503 29),(R Z6358 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4747 u56 56) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z1004 20),(R (R Z5577 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R (R Z6902 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7675,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,(R (R Z4903 u62 62) u126 126),Z289,Z289⟩,⟨Z1199,(R (R Z5757 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u39 Z2032 39),(R (R Z7121 u92 92) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z472,Z5126,Z472,Z472⟩,⟨Z1402,(R Z6208 u108 108),Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z7362,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3372⟩,⟨⟨(R u68 Z593 68),Z5432,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1564 29),Z6416,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4773,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,Z5607,Z1116,Z1116⟩,⟨(R u68 Z1857 68),(R (R Z6944 u16 16) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2708 113),(R (R Z7713 u92 92) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,(R (R Z4975 u56 56) u120 120),Z321,Z321⟩,⟨Z1241,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1241,Z1241⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7190 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3044⟩,⟨⟨Z502,(R (R Z5181 u62 62) u126 126),Z502,Z502⟩,⟨Z1425,Z6280,Z1425,Z1425⟩,⟨(R Z2263 u60 60),(R (R Z7408 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3455⟩,⟨⟨(R Z719 u80 80),Z5458,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1604,Z6476,Z1604,Z1604⟩,⟨Z2475,(R (R Z7474 u16 16) u80 80),Z2475,Z2475⟩,Z3730⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z4819,(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1145,Z5657,Z1145,Z1145⟩,⟨Z1943,(R Z7017 u108 108),Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),Z7775,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z357,(R (R Z5025 u56 56) u120 120),Z357,Z357⟩,⟨Z1307,Z6064,Z1307,Z1307⟩,⟨Z2152,Z7232,Z2152,Z2152⟩,Z3211⟩,⟨⟨Z539,(R (R Z5245 u62 62) u126 126),Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩,⟨⟨Z776,Z5493,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6544 u108 108),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7520 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5541,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1765,(R Z6630 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7644,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,(R (R Z4864 u56 56) u120 120),Z270,Z270⟩,⟨Z1182,(R (R Z5723 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u39 Z1987 39),(R (R Z7076 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2942⟩,⟨⟨(R u1 Z408 1),(R (R Z5098 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z6144 u108 108),Z1369,Z1369⟩,⟨Z2203,(R (R Z7306 u16 16) u80 80),Z2203,Z2203⟩,Z3317⟩,⟨⟨Z563,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z563,Z563⟩,⟨(R u93 Z1527 93),Z6366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4753,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5587,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z6921 u92 92),Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R (R Z7690 u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z4924,Z293,Z293⟩,⟨Z1203,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z1203,Z1203⟩,⟨(R u39 Z2039 39),Z7137,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z486,Z5141,Z486,Z486⟩,⟨(R Z1408 u92 92),Z6220,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2240 u108 108),Z7375,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3392⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5437,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z6426,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4782 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z5615 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1871,Z6959,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z7717 u92 92) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,Z4981,Z332,Z332⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5859 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2083,(R (R Z7194 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3083 124)⟩,⟨⟨Z506,Z5211,Z506,Z506⟩,⟨(R u29 Z1469 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z724,Z5464,Z724,Z724⟩,⟨Z1628,(R Z6496 u92 92),Z1628,Z1628⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7479 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3738⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),Z4827,(R (R u68 Z192 68) u84 84),(R (R u68 Z192 68) u84 84)⟩,⟨Z1154,(R (R Z5668 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1957,(R Z7046 u108 108),Z1957,Z1957⟩,⟨Z2805,Z7784,Z2805,Z2805⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R (R Z5040 u62 62) u126 126),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1327,(R Z6076 u108 108),Z1327,Z1327⟩,⟨Z2170,(R (R Z7241 u92 92) u108 108),Z2170,Z2170⟩,Z3237⟩,⟨⟨Z544,Z5251,Z544,Z544⟩,⟨(R u93 Z1491 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨(R Z908 u17 17),(R (R Z5505 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1734 u33 33),Z6554,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2525 49),(R Z7546 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R Z5555 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1800,(R Z6648 u108 108),Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R Z7653 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z4875,Z281,Z281⟩,⟨Z1190,(R (R Z5736 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u39 Z1996 39),(R (R Z7081 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z446 65),Z5109,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z6164,Z1381,Z1381⟩,⟨Z2210,(R Z7321 u92 92),Z2210,Z2210⟩,Z3324⟩,⟨⟨Z569,Z5419,Z569,Z569⟩,⟨(R u93 Z1532 93),Z6380,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z4761,Z88,Z88⟩,⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z7698 u92 92) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z297,Z4953,Z297,Z297⟩,⟨Z1209,(R (R Z5800 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2048,(R Z7145 u108 108),Z2048,Z2048⟩,(R u124 Z3033 124)⟩,⟨⟨Z492,Z5147,Z492,Z492⟩,⟨Z1412,Z6240,Z1412,Z1412⟩,⟨Z2246,(R (R (R Z7400 u16 16) u80 80) u92 92),Z2246,Z2246⟩,Z3399⟩,⟨⟨Z671,Z5443,Z671,Z671⟩,⟨(R u93 Z1582 93),Z6440,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2452,(R (R Z7466 u16 16) u80 80),Z2452,Z2452⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4809 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1135,(R (R Z5634 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u109 Z1917 109),(R Z6982 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),(R Z7741 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z347,Z4991,Z347,Z347⟩,⟨(R Z1278 u17 17),Z6030,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2116 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z510,Z5223,Z510,Z510⟩,⟨(R u29 Z1474 29),(R (R Z6303 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3467⟩,⟨⟨(R Z748 u16 16),Z5472,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),(R Z6512 u92 92),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z7485 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4837,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z5689 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1967,Z7059,Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7799 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z5047 u56 56) u120 120),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1350,Z6086,Z1350,Z1350⟩,⟨Z2182,(R (R Z7293 u16 16) u80 80),Z2182,Z2182⟩,Z3258⟩,⟨⟨Z548,Z5262,Z548,Z548⟩,⟨(R u93 Z1495 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R (R (R Z7434 u16 16) u80 80) u92 92),Z2329,Z2329⟩,Z3575⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5517 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1749,(R Z6576 u108 108),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z7578 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z996 20),Z5571,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6668,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7661,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,(R (R Z4890 u56 56) u120 120),Z285,Z285⟩,⟨Z1195,(R (R Z5745 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u39 Z2002 39),Z7109,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z459,Z5117,Z459,Z459⟩,⟨Z1385,Z6184,Z1385,Z1385⟩,⟨Z2230,(R Z7336 u108 108),Z2230,Z2230⟩,Z3335⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R Z5427 u56 56) u120 120),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R u29 Z1554 29),(R Z6408 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4769,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,Z5601,Z1107,Z1107⟩,⟨Z1850,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z7706 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z308,(R (R Z4964 u62 62) u126 126),Z308,Z308⟩,⟨(R u20 Z1218 20),(R (R Z5816 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2071,(R Z7156 u108 108),Z2071,Z2071⟩,Z3038⟩,⟨⟨Z498,(R (R Z5163 u62 62) u126 126),Z498,Z498⟩,⟨(R u20 Z1418 20),Z6256,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2253,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2253,Z2253⟩,Z3434⟩,⟨⟨(R Z695 u16 16),(R (R Z5450 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),Z6460,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2459 u16 16),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4814,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1140,(R (R Z5649 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1934,(R Z6987 u92 92),Z1934,Z1934⟩,⟨Z2779,(R Z7752 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5010 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),Z6048,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),Z7218,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z519,(R (R Z5233 u62 62) u126 126),Z519,Z519⟩,⟨(R u29 Z1483 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3512⟩,⟨⟨(R Z771 u80 80),Z5480,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u92 92),(R Z6528 u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2508 113),(R Z7494 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩⟩,⟨⟨⟨Z244,(R (R Z4845 u56 56) u120 120),Z244,Z244⟩,⟨Z1172,(R (R Z5696 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1972,(R (R Z7068 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u120 120),Z7817,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z386 68),Z5062,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R Z1355 u92 92),Z6114,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2186 u108 108),(R (R Z7297 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3263⟩,⟨⟨Z555,Z5278,Z555,Z555⟩,⟨(R u93 Z1499 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3594⟩,⟨⟨(R Z934 u81 81),Z5526,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,Z6588,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z7599,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5535,Z980,Z980⟩,⟨(R Z1761 u97 97),Z6608,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z7636 u92 92) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,(R (R Z4857 u62 62) u126 126),Z263,Z263⟩,⟨Z1179,(R (R Z5715 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u39 Z1978 39),(R (R Z7073 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u68 Z398 68),Z5093,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1360,Z6132,Z1360,Z1360⟩,⟨Z2197,(R (R Z7303 u16 16) u80 80),Z2197,Z2197⟩,Z3300⟩,⟨⟨Z560,(R (R Z5299 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1505 29),(R Z6360 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4749 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u20 Z1007 20),(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1820,Z6907,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z7684,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4911,Z290,Z290⟩,⟨Z1200,(R (R Z5770 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u39 Z2034 39),Z7128,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R Z3024 u60 60)⟩,⟨⟨Z475,Z5127,Z475,Z475⟩,⟨Z1403,Z6210,Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z7363 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3375⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5433,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z6418,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4774,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,Z5610,Z1117,Z1117⟩,⟨(R u68 Z1860 68),(R (R Z6945 u16 16) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2713 113),(R (R Z7714 u92 92) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R (R Z4977 u62 62) u126 126),Z328,Z328⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5849 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3051⟩,⟨⟨Z503,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z503,Z503⟩,⟨(R u20 Z1427 20),Z6284,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2266 u60 60),(R (R Z7409 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3456⟩,⟨⟨(R Z720 u80 80),(R (R Z5460 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z6480,Z1606,Z1606⟩,⟨(R Z2482 u108 108),(R (R Z7475 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z189 68),(R (R Z4822 u56 56) u120 120),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1146,(R (R Z5659 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1946,Z7037,Z1946,Z1946⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7776 u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z363,(R (R Z5027 u62 62) u126 126),Z363,Z363⟩,⟨Z1321,Z6066,Z1321,Z1321⟩,⟨Z2156,(R Z7238 u92 92),Z2156,Z2156⟩,Z3232⟩,⟨⟨Z541,Z5246,Z541,Z541⟩,⟨(R u93 Z1488 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3542⟩,⟨⟨Z883,(R (R Z5495 u56 56) u120 120),Z883,Z883⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨Z2522,(R Z7521 u92 92),Z2522,Z2522⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5547 u56 56) u120 120),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),(R Z6632 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,(R Z7645 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z275,(R (R Z4866 u62 62) u126 126),Z275,Z275⟩,⟨Z1183,Z5724,Z1183,Z1183⟩,⟨(R u39 Z1989 39),(R (R Z7077 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),(R (R Z5100 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z6148,Z1370,Z1370⟩,⟨Z2204,Z7307,Z2204,Z2204⟩,Z3319⟩,⟨⟨Z564,(R (R Z5309 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1528 93),Z6368,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R (R Z7447 u16 16) u80 80),Z2382,Z2382⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,(R Z6925 u108 108),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z7692 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z4928,Z294,Z294⟩,⟨Z1204,(R (R Z5785 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2041,(R Z7138 u108 108),Z2041,Z2041⟩,(R u124 Z3030 124)⟩,⟨⟨Z488,Z5142,Z488,Z488⟩,⟨(R Z1409 u92 92),Z6224,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2241,Z7386,Z2241,Z2241⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5439 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z6428,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,Z5619,Z1132,Z1132⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6971 u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2731,(R Z7734 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z334,Z4985,Z334,Z334⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5862 u62 62) u126 126),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3089 124)⟩,⟨⟨Z507,(R (R Z5218 u56 56) u120 120),Z507,Z507⟩,⟨(R u29 Z1470 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨(R Z745 u16 16),Z5466,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1629 u16 16),(R Z6500 u92 92),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7481 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),Z4831,(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z1155,(R (R Z5678 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1962,(R (R Z7053 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u39 Z2807 39),Z7785,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z377 u16 16),Z5041,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1330,Z6078,Z1330,Z1330⟩,⟨Z2171,(R Z7242 u92 92),Z2171,Z2171⟩,Z3242⟩,⟨⟨Z545,(R (R Z5254 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1492 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨Z926,(R (R Z5508 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1735 u33 33),Z6556,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2526 49),Z7568,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z991 20),(R (R Z5557 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1811,Z6656,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z7654,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,(R (R Z4885 u56 56) u120 120),Z282,Z282⟩,⟨Z1191,Z5737,Z1191,Z1191⟩,⟨(R u39 Z1998 39),(R Z7084 u92 92),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5111 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z6174 u16 16) u80 80),Z1382,Z1382⟩,⟨Z2211,Z7326,Z2211,Z2211⟩,Z3325⟩,⟨⟨Z575,Z5420,Z575,Z575⟩,⟨(R u93 Z1534 93),Z6384,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4764 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1091 u81 81),(R (R Z5596 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1835,(R (R Z6936 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2626,(R Z7699 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z298,Z4954,Z298,Z298⟩,⟨(R u20 Z1212 20),Z5801,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2056 u56 56),Z7146,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 Z3034 124)⟩,⟨⟨Z495,Z5150,Z495,Z495⟩,⟨Z1414,Z6244,Z1414,Z1414⟩,⟨Z2247,(R (R Z7401 u16 16) u80 80),Z2247,Z2247⟩,Z3417⟩,⟨⟨(R Z692 u16 16),Z5445,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z6444,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2456,(R (R Z7467 u16 16) u80 80),Z2456,Z2456⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4811 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1136,(R (R Z5639 u56 56) u120 120),Z1136,Z1136⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6984 u92 92),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2758 u56 56) u62 62),Z7744,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5000 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),Z6036,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z511,Z5224,Z511,Z511⟩,⟨(R u29 Z1475 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3495⟩,⟨⟨Z750,Z5474,Z750,Z750⟩,⟨Z1641,(R Z6516 u92 92),Z1641,Z1641⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7486 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4838,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1169,(R (R Z5691 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1968,Z7060,Z1968,Z1968⟩,⟨(R Z2835 u120 120),(R Z7801 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z382,(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),Z382,Z382⟩,⟨Z1352,Z6092,Z1352,Z1352⟩,⟨(R Z2183 u108 108),(R (R Z7294 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3259⟩,⟨⟨Z550,(R (R Z5264 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1496 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3579⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5519 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1750,Z6578,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z7579 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R (R Z5573 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1815 u97 97),Z6676,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),(R Z7667 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,(R (R Z4894 u56 56) u120 120),Z286,Z286⟩,⟨Z1196,(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),Z1196,Z1196⟩,⟨(R u39 Z2003 39),Z7110,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2999⟩,⟨⟨Z460,Z5121,Z460,Z460⟩,⟨Z1386,Z6188,Z1386,Z1386⟩,⟨Z2231,Z7341,Z2231,Z2231⟩,Z3337⟩,⟨⟨(R Z588 u16 16),(R (R Z5429 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1555 29),Z6410,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7455 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4770,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,Z5602,Z1108,Z1108⟩,⟨(R u68 Z1851 68),(R (R Z6940 u16 16) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2668 124),(R Z7707 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4965,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1229,(R (R Z5839 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2074,Z7169,Z2074,Z2074⟩,Z3041⟩,⟨⟨Z499,(R (R Z5174 u56 56) u120 120),Z499,Z499⟩,⟨Z1419,Z6260,Z1419,Z1419⟩,⟨Z2255,(R (R Z7405 u16 16) u80 80),Z2255,Z2255⟩,Z3451⟩,⟨⟨Z696,(R (R Z5452 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1593 93),Z6464,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2460 u16 16),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4815,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1142,(R (R Z5652 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1936,(R Z6994 u108 108),Z1936,Z1936⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7769 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z352 u103 103),Z5014,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z6050,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z7227 u92 92),Z2136,Z2136⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z522,Z5234,Z522,Z522⟩,⟨(R u93 Z1484 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R (R Z7422 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3528⟩,⟨⟨(R Z772 u80 80),Z5488,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6534,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R Z7501 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩⟩,⟨⟨⟨Z247,(R (R Z4847 u62 62) u126 126),Z247,Z247⟩,⟨Z1173,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z1173,Z1173⟩,⟨Z1973,(R (R Z7069 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u49 Z2908 49),(R Z7819 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z389,(R (R Z5069 u56 56) u120 120),Z389,Z389⟩,⟨(R Z1356 u92 92),Z6120,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2187,(R (R Z7298 u16 16) u80 80),Z2187,Z2187⟩,Z3264⟩,⟨⟨Z556,(R (R Z5281 u56 56) u120 120),Z556,Z556⟩,⟨Z1500,(R (R Z6348 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3596⟩,⟨⟨Z936,(R (R Z5528 u56 56) u120 120),Z936,Z936⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7612 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34726 ok34726)
