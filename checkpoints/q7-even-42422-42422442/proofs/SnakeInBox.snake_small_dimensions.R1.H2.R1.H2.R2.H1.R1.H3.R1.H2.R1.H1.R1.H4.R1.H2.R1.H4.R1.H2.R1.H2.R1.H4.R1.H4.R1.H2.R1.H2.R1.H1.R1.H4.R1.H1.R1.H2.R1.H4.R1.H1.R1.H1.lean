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
private def s28923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 1144026465202847820) (lf 15637880997) (lf 15637880997)) (node (lf 1153027620231151792) (lf 7896125297933001785398) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676933) (lf 8707691961886615994416) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 963875883574804544) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 139653010145376) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 117108257235091) (lf 11677491246) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7822338307344378200092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130517866685792292) (lf 1761367) (lf 1761367)) (lf 17248886969)) (node (node (lf 990878240020267148) (lf 711654512695427100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (lf 3482023))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 918820096091717660) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 9445795916415010439224) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 13422952515) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 1135023664531472468) (lf 11879702701) (lf 11879702701)) (node (lf 7449698319) (lf 138004682096648) (lf 7449698319) (lf 7449698319)) (lf 16577896691)) (node (node (lf 7822230220957683957892) (lf 109964048228416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1130537658029604902) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889558125)) (node (node (lf 6510092319) (lf 1008893187614048286) (lf 6510092319) (lf 6510092319)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1062950674377408520) (lf 1843297) (lf 1843297)) (lf 3326231))) (node (node (node (lf 882795696851353733) (lf 3490139) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739125925) (lf 864785696656195628) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 9372081002112122585152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 197919140266084)) (node (node (lf 87420906365063) (lf 112161126023244) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 8264916049926136627228) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734800) (lf 1130531059349127182) (lf 123159329734800) (lf 123159329734800)) (lf 16980549813)) (node (node (lf 118207768879239) (lf 954875276826345539) (lf 118207768879239) (lf 118207768879239)) (node (lf 171528109367350) (lf 112160789856286) (lf 171528109367350) (lf 171528109367350)) (node (lf 2056413) (lf 1130533261190987832) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 10773348923200854310916) (lf 1144009972528431150) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 9298122879135705120814) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 9076861011850404134926) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994343) (lf 1144009973065302062) (lf 34637904994343) (lf 34637904994343)) (node (lf 1053954476615417994) (lf 9371909871923351961676) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68726792478765)) (node (node (lf 114358941237388) (lf 918821190502998046) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987297813) (lf 9371756723147742019612) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820741) (lf 1130504671606538262) (lf 6241820741) (lf 6241820741)) (lf 17114783959)) (node (node (lf 101165338640532) (lf 16912449603) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 7896017206044386557996) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (lf 141304359002337)) (node (node (lf 12282355879) (lf 109964048859200) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 117659824472116) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 6789194542823244169252) (lf 1876069) (lf 1876069)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 127555698213028) (lf 14362476630) (lf 127555698213028) (lf 127555698213028)) (node (lf 581699) (lf 9298113876334496874550) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7674737344151785357360) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010555477762724118670) (lf 112163609051212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 137998238859272) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485231)) (node (node (lf 99516339658901) (lf 109963243708468) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638441930791) (lf 9371864809538799108124) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986667591) (lf 1130537657895387172) (lf 7986667591) (lf 7986667591)) (lf 135256306679992)) (node (node (lf 1302559) (lf 864776900026302492) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 117659287601196) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1153051255569743899) (lf 778327) (lf 778327)) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 1144000077460652060) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 7896161332227578953792) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 9076861041537218084932) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 117657408553027) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 1144031963297857622) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588385046542) (lf 1130484879725854732) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880243)) (node (node (lf 47832447049751) (lf 963875879145463872) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 9371729702649489375262) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272597) (lf 1130511270421233712) (lf 6510272597) (lf 6510272597)) (lf 114852675792889672658288700)) (node (node (lf 158336117375006) (lf 819749699845537836) (lf 158336117375006) (lf 158336117375006)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 1056865) (lf 7674584201973245181964) (lf 1056865) (lf 1056865)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511117) (lf 963864888458526764) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 14362935382) (lf 128107132035271) (lf 128107132035271)) (lf 15638257865)) (node (node (lf 96217938911367) (lf 1245251) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 1130494775867523092) (lf 7718232147) (lf 7718232147)) (lf 139104664330421)) (node (node (lf 100615985488007) (lf 1144026463994478659) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 117658348077086) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (lf 9445881521099734106334)) (node (node (lf 15369347237) (lf 954862086713409588) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 139649654702126) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 8707655917696434176020) (lf 1925349) (lf 1925349)) (lf 3375405))) (node (node (node (lf 145136138895364) (lf 3342711) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049810471) (lf 963869286505037876) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 117661971955796) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639725)) (node (node (lf 5570453523) (lf 10603749406) (lf 5570453523) (lf 5570453523)) (node (lf 101716973740181) (lf 100066027552796) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130533258909286422) (lf 64327135043605) (lf 64327135043605)) (lf 16577650871)) (node (node (lf 253979) (lf 86871620321310) (lf 253979) (lf 253979)) (node (lf 1515673) (lf 7896026213243641315372) (lf 1515673) (lf 1515673)) (node (lf 15101305045) (lf 1153059506604736582) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)) (node (node (lf 15503515783) (lf 12886081600) (lf 15503515783) (lf 15503515783)) (node (lf 9371810785588483047582) (lf 139650057355316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 7674737337554715590692) (lf 7047258149) (lf 7047258149)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 17046831230) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8781713125362212110384) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787531) (lf 10201727043) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 138551888117884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 137999849668616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 131407344877742)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 9371909845535072895004) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 1130504672680280102) (lf 65426781003799) (lf 65426781003799)) (lf 1024123)) (node (node (lf 122606218043535) (lf 10470162460) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150015983770) (lf 138550008840236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778271) (lf 1153059509289091182) (lf 778271) (lf 778271)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 109961767223326) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 117660629778496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 9076861048134287851600) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 89620802109470) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 17046896766) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (lf 64329148440629)) (node (node (lf 10256777044239291965446) (lf 1144019866924638272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1130533260654116912) (lf 761931) (lf 761931)) (lf 9445872513900345131196)) (node (node (lf 417827) (lf 1144008873016803372) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 13423198254) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 9076861010750892507148) (lf 123709958095056) (lf 123709958095056)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 810743600639279150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127556839325892) (lf 16913072252) (lf 127556839325892) (lf 127556839325892)) (lf 7449976939)) (node (node (lf 783713206245908618) (lf 819744752848519196) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579237) (lf 7895990175650529263644) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 1130517865612050452) (lf 16309215443) (lf 16309215443)) (lf 69826975162423)) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 8412526040113556504708) (lf 864791193677463606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 7305658333195195957270) (lf 1990887) (lf 1990887)) (lf 3408175))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 918834389742878774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 138552693194836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307497500845)) (node (node (lf 14161191059) (lf 954857684640227372) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1153059503383511062) (lf 134705007206597) (lf 134705007206597)) (lf 16577896681)) (node (node (lf 1269907) (lf 100065759854646) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 1130538760359821392) (lf 14832804045) (lf 14832804045)) (lf 17248821441)) (node (node (lf 11879637157) (lf 116561655496788) (lf 11879637157) (lf 11879637157)) (node (lf 70922862534705) (lf 7896071254737473241142) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564549) (lf 9002947946860493013028) (lf 7852564549) (lf 7852564549)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 783712107270357020) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565911115702338) (lf 1008916280579457088) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927751) (lf 8781541992974418231352) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 98965710725172) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381430828) (lf 1135019266484961356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436399631) (lf 138001997414408) (lf 5436399631) (lf 5436399631)) (lf 1990771)) (node (node (lf 6641530511650192507012) (lf 109964250497078) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 9372080982320913285148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 1130531060959739942) (lf 135804653068487) (lf 135804653068487)) (lf 2089211)) (node (node (lf 999903581552459918) (lf 819742003264143390) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 7822239238048180518958) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 747680004065902600) (lf 15101321375) (lf 15101321375)) (lf 3424531))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1144001176972279838) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 9298167925027583557696) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 9076870070726705397868) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 95667712712750) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 1130493675953225742) (lf 123709085556881) (lf 123709085556881)) (lf 16443662549)) (node (node (lf 87421443301511) (lf 1638563) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 1153059505128341552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 1466531) (lf 954858788178526254) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 116559910174766) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652176) (lf 8707655914397899292686) (lf 140752589652176) (lf 140752589652176)) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 954858788715397166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 116561923440716) (lf 630859) (lf 630859)) (lf 16040943819)) (node (node (lf 114908697059469) (lf 1144000075715338268) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 900818891990007836) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933445) (lf 1130538756333289492) (lf 5704933445) (lf 5704933445)) (lf 17114783987)) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 7895990184446622285868) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1130538759554515012) (lf 8389402717) (lf 8389402717)) (lf 70927023611969)) (node (node (lf 10846928735012479320070) (lf 1008906381753581622) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575583) (lf 13423247412) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 9445669796933746163734) (lf 1925315) (lf 1925315)) (lf 3522863))) (node (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1144014371111813174) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 138552827412566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 1144008871808360492) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9371810766343270563868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 1130511269615927332) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577798329)) (node (node (lf 4093878293) (lf 116558434271316) (lf 4093878293) (lf 4093878293)) (node (lf 1548467) (lf 13423181868) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1130538761970434152) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 15637815463) (lf 139651399680126) (lf 15637815463) (lf 15637815463)) (node (lf 141300197695665) (lf 963880283634581558) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 9445804912619148918820) (lf 16443580645) (lf 16443580645)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 14228258900) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231119024) (lf 112162400469046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 8781478938181588418608) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3408255) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971407) (lf 1008911879848591424) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 139654889193596) (lf 114912724033677) (lf 114912724033677)) (lf 8523735147)) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7896125283639350624284) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 1130531060825522212) (lf 5839151175) (lf 5839151175)) (lf 140753999134952)) (node (node (lf 990895282651873428) (lf 774704907478728732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 7896161321232462676012) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1108015261108060268) (lf 794719) (lf 794719)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1008892088639291420) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 9076870042139403075640) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 13423370384) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1144030863786229844) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862215) (lf 138005084798984) (lf 7449862215) (lf 7449862215)) (lf 16443662547)) (node (node (lf 7822230220957885309060) (lf 109964250579008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1130538757541249062) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727329366109)) (node (node (lf 6510092317) (lf 10604380190) (lf 6510092317) (lf 6510092317)) (node (lf 4094009373) (lf 7527136368864564609070) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1108015258624950280) (lf 794719) (lf 794719)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 109962706747436) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 13691846732) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 24160051302)) (node (node (lf 96216999387271) (lf 116558433779779) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 123159329702032) (lf 1130534357884059662) (lf 123159329702032) (lf 123159329702032)) (lf 16443547861)) (node (node (lf 118209782161559) (lf 963882476215304259) (lf 118209782161559) (lf 118209782161559)) (node (lf 171528109367348) (lf 9298077834343338311710) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810587) (lf 1071957873766367259) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982)) (node (node (lf 10773348927598900822020) (lf 864790094165835828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 9371909855430677545006) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 9003083042754686468110) (lf 843843) (lf 843843)) (lf 3260711))) (node (node (node (lf 145136138895364) (lf 3162487) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941189316623) (lf 864790094702706740) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (lf 68726792429613)) (node (node (lf 114361021636750) (lf 954849988058832926) (lf 114361021636750) (lf 114361021636750)) (node (lf 93091568025198314593337380) (lf 900819991501651996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 1130511268676403222) (lf 7852433477) (lf 7852433477)) (lf 17114783927)) (node (node (lf 12349284502) (lf 17046986878) (lf 12349284502) (lf 12349284502)) (node (lf 12953526425) (lf 98967589650476) (lf 12953526425) (lf 12953526425)) (node (lf 8389369933) (lf 1130537660177088582) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 11745419399) (lf 918839886764146752) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 9298122882434240004148) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 7674638258362913259556) (lf 7315726437) (lf 7315726437)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 127555698294950) (lf 15033565280) (lf 127555698294950) (lf 127555698294950)) (node (lf 614467) (lf 9371900852629469298742) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 8707800048277673082928) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 117661167190102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 137998641561608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 963869282075697204) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 1130538757407031332) (lf 5839052823) (lf 5839052823)) (lf 140753999036600)) (node (node (lf 2080563215) (lf 109961632940060) (lf 2080563215) (lf 2080563215)) (node (lf 1400987) (lf 9298122878036193493036) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1153059509154873452) (lf 8523604055) (lf 8523604055)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 810734804546256926) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 9445669823322025230406) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 1335440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783057) (lf 15033630816) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879407054862) (lf 1130494775330652172) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9224480056519836713138)) (node (node (lf 10256632915856606773254) (lf 12886237248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 7527082316872943042590) (lf 105015642742935) (lf 105015642742935)) (node (lf 189122443133012) (lf 1130512369932877872) (lf 189122443133012) (lf 189122443133012)) (lf 114852675792889672121417788)) (node (node (lf 158336117375004) (lf 864785696119324716) (lf 158336117375004) (lf 158336117375004)) (node (lf 12953559213) (lf 9298023799943902789678) (lf 12953559213) (lf 12953559213)) (node (lf 8657838161) (lf 6789194529629104635916) (lf 8657838161) (lf 8657838161)) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 11543969836) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1135024767264325718) (lf 128107132035269) (lf 128107132035269)) (lf 15638241481)) (node (node (lf 6420178585566483398790) (lf 139648916717694) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 900815593455075356) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 1130504671472320532) (lf 14430150867) (lf 14430150867)) (lf 9298262528114529304756)) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 9298122870339612098590) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1153022668266995739) (lf 1728715) (lf 1728715)) (lf 9445881521099734106302)) (node (node (lf 12148056197) (lf 12080775220) (lf 12148056197) (lf 12148056197)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 8707691946493453205524) (lf 1990885) (lf 1990885)) (lf 3391789))) (node (node (node (lf 17716813830) (lf 3449251) (lf 17716813830) (lf 17716813830)) (node (lf 34637770711055) (lf 12080840756) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 9298122900026426048596) (lf 59928820162573) (lf 59928820162573)) (lf 130307900154029)) (node (node (lf 82814444134824463330082835) (lf 1144001175226966046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 9297978754052024352796) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 1130534358420930582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310192311)) (node (node (lf 221203) (lf 94568201715756) (lf 221203) (lf 221203)) (node (lf 499739) (lf 100067101294636) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 1130531063778312272) (lf 15101305037) (lf 15101305037)) (lf 17249050849)) (node (node (lf 100617059360903) (lf 1135012668878323776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 900825490804703286) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8560226089090658467876) (lf 7852630117) (lf 7852630117)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1144052853481914492) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 9076861030542101807152) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 89620667826204) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 954875281389813836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 138000520839176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654017663150)) (node (node (lf 99516339626117) (lf 1144013269854871604) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (lf 1040507)) (node (node (lf 855771350710796430) (lf 1134992877669023772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 1130538762775740532) (lf 8523603999) (lf 8523603999)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3178841) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 1008893188150919198) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 9298122889031309770816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 9445795929609149972560) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582788) (lf 86871619690526) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953460881) (lf 1144052854018785404) (lf 12953460881) (lf 12953460881)) (node (lf 6510223437) (lf 1130537656284774412) (lf 6510223437) (lf 6510223437)) (lf 68727329169461)) (node (node (lf 87421443301523) (lf 112163609141324) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1130534360165761072) (lf 1007709) (lf 1007709)) (lf 9445872513900345000124)) (node (node (lf 1351843) (lf 810743600102408238) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 112161863598126) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 9445804899425009385484) (lf 140752589668572) (lf 140752589668572)) (lf 3473695))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 819750799894036526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127557309112518) (lf 17047289982) (lf 127557309112518) (lf 127557309112518)) (lf 16040960235)) (node (node (lf 783713206245908614) (lf 963856087936163868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864371) (lf 95667980976156) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (lf 69826975031351)) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515703) (lf 9372080983420424912926) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 1130517868833275972) (lf 1810525) (lf 1810525)) (lf 2105473)) (node (node (lf 1368103) (lf 109963377770550) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 7896071253637961613364) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 6789194535126662774806) (lf 1892547) (lf 1892547)) (lf 3440943))) (node (node (node (lf 80396297311661228071944203) (lf 3391869) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957880799342247591950) (lf 963870386016665654) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 139652204838996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127393965)) (node (node (lf 12013723795) (lf 963864884029186092) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1130494776941264932) (lf 121510330671253) (lf 121510330671253)) (lf 16577896633)) (node (node (lf 1269899) (lf 105563317993536) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 105564659515436) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 1130533264412213352) (lf 16980353237) (lf 16980353237)) (lf 1157564759124213952)) (node (node (lf 12416508069) (lf 123158725263456) (lf 12416508069) (lf 12416508069)) (node (lf 8657575993) (lf 105565330604086) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 9076734923155465437220) (lf 7852564517) (lf 7852564517)) (lf 3473719)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 810733705034629148) (lf 15772016811) (lf 15772016811)) (node (lf 11953868503918561476612) (lf 13423345728) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927719) (lf 8781587028970692018232) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 105564056191040) (lf 112709673787525) (lf 112709673787525)) (node (lf 167129056133164) (lf 1144026465739718732) (lf 167129056133164) (lf 167129056133164)) (node (lf 7449747471) (lf 138002668584968) (lf 7449747471) (lf 7449747471)) (lf 7986913395)) (node (node (lf 7822122132367603810436) (lf 918834384642531382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 7084324430306089467934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1062940778772611099) (lf 135804116066455) (lf 135804116066455)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 864777999537930270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 891795194289242120) (lf 17114587351) (lf 17114587351)) (lf 3522835))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 783720903363379244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789314) (lf 9371954901322555981888) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 197919140266084) (lf 9445804952201567518828) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3154370575) (lf 100065759223862) (lf 3154370575) (lf 3154370575)) (node (lf 3691405331) (lf 7084324429206577840156) (lf 3691405331) (lf 3691405331)) (node (lf 123709085524113) (lf 1130494775464869902) (lf 123709085524113) (lf 123709085524113)) (lf 16443662517)) (node (node (lf 100615985504407) (lf 1638467) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037)) (lf 70927023792239)) (node (node (lf 1351717) (lf 1008901983707070510) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 9298113871936450363438) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 8781442890692871716878) (lf 843877) (lf 843877)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 963865987970154542) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 614411) (lf 9298113888429124780108) (lf 614411) (lf 614411)) (lf 16040943787)) (node (node (lf 114910844559503) (lf 774706001822973982) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638464533) (lf 7527082315773431414812) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433491) (lf 1153059503249293332) (lf 7852433491) (lf 7852433491)) (lf 16577880279)) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 95669054717996) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1153059506470518852) (lf 6510321693) (lf 6510321693)) (lf 70926889394241)) (node (node (lf 10847144912193109418018) (lf 12214992950) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114341567) (lf 1144024268595511348) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 9076861016248450646038) (lf 1925283) (lf 1925283)) (lf 3178801))) (node (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 109964048924736) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 139652339056726) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 963880281889751068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 891802896575283236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248985321)) (node (node (lf 85837127663780156267462668) (lf 1245328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 1135017068803883052) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1153059508886437992) (lf 16980353181) (lf 16980353181)) (lf 3285391)) (node (node (lf 15637880999) (lf 954875280852942924) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 1008916279908368438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 7674638259462424887334) (lf 15638241477) (lf 15638241477)) (lf 3359035))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 101166882275492) (lf 1135023663994601556) (lf 101166882275492) (lf 101166882275492)) (node (lf 1153027620096901296) (lf 7896161326730020814902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547845) (lf 9002839867066505691184) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (node (lf 131404458746023) (lf 12886147136) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 16844546056) (lf 130306155323533) (lf 130306155323533)) (lf 7449960495)) (node (node (lf 117108525670547) (lf 819754099167117364) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 112160655638556) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667603) (lf 1130533259848810532) (lf 7986667603) (lf 7986667603)) (lf 1153056760913526968)) (node (node (lf 990895282651873420) (lf 783712106733486108) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 116559775957036) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1108015258960576620) (lf 8523620447) (lf 8523620447)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 10470227996) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377215173) (lf 112163071557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 9445804923614265196600) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 112159850332227) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524526737) (lf 14362542166) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449665551) (lf 138005219033096) (lf 7449665551) (lf 7449665551)) (lf 16443662515)) (node (node (lf 1237015) (lf 918839882200670272) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 95668115193886) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 1153059504457252902) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727329366077)) (node (node (lf 158333969612828) (lf 1134993977180651550) (lf 158333969612828) (lf 158333969612828)) (node (lf 8389107757) (lf 7822284274044454305838) (lf 8389107757) (lf 8389107757)) (node (lf 794717) (lf 1153052355081388040) (lf 794717) (lf 794717)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 918828892184739884) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 963886881912307796) (lf 114912455614661) (lf 114912455614661)) (lf 24160051300)) (node (node (lf 96217938927759) (lf 117657945423939) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 9297933718055750565916) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1153059502846640142) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718)) (node (node (lf 12148121765) (lf 109963243552820) (lf 12148121765) (lf 12148121765)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 9445804900524521013262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863))) (node (node (node (lf 145136138895364) (lf 3252619) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026184060967) (lf 918833290231250996) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (lf 68726792233005)) (node (node (lf 114361021636748) (lf 963857187447791646) (lf 114361021636748) (lf 114361021636748)) (node (lf 93091568025198314593337364) (lf 7527091322972686172188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1130512368188047382) (lf 5704818709) (lf 5704818709)) (lf 16577781975)) (node (node (lf 12349284500) (lf 17046683715) (lf 12349284500) (lf 12349284500)) (node (lf 1581241) (lf 9297969755648862617644) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 1130538759688732742) (lf 6241755165) (lf 6241755165)) (lf 17249067233)) (node (node (lf 15503581351) (lf 954868683783176256) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 7674674287159932289060) (lf 7852597349) (lf 7852597349)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 127555698294948) (lf 1144037460319125600) (lf 127555698294948) (lf 127555698294948)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 8781587024572645507120) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3342721) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781442908838841073806) (lf 123158725328992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 137998775795720) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017663206)) (node (node (lf 99516071190661) (lf 12080021539) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 1153059504323035172) (lf 7986667543) (lf 7986667543)) (lf 140753864818872)) (node (node (lf 86441664369572064459407374) (lf 918820095554846748) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 9371909854331165917228) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130538762373087342) (lf 6376054815) (lf 6376054815)) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 819742003801014302) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 9298113881832055013440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 9076861042636729712710) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 1179715) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 1144037460855996512) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407022094) (lf 1130504670935449612) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2007157)) (node (node (lf 10256777031044682629126) (lf 12885450816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 98966650126366) (lf 135801968320663) (lf 135801968320663)) (node (lf 23086153812) (lf 1130517867491098672) (lf 23086153812) (lf 23086153812)) (lf 114852565098911132447113276)) (node (node (lf 303139) (lf 954857688666898476) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 9371810776238875213870) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 8781478918390379118604) (lf 141302345490641) (lf 141302345490641)) (lf 3359007))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 1135001674298916908) (lf 130304812884133) (lf 130304812884133)) (node (lf 114362699792580) (lf 1144031966519083094) (lf 114362699792580) (lf 114362699792580)) (lf 1908965)) (node (node (lf 711647915559436422) (lf 139648178307139) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 7527055294175667142684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 882786895388696596) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 118209782210711) (lf 14227767363) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 123155906297886) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 1153059505665212472) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 15369281669) (lf 1135006071808557108) (lf 15369281669) (lf 15369281669)) (node (lf 8523341879) (lf 900819993112264756) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 9076861015148939018260) (lf 1876131) (lf 1876131)) (lf 3457325))) (node (node (node (lf 17716813828) (lf 3187075) (lf 17716813828) (lf 17716813828)) (node (lf 61026049777679) (lf 1135006072345428020) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9371909876321398472788) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590605)) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9371765730346996776988) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1130537656955863062) (lf 134704470319301) (lf 134704470319301)) (lf 9372058511608756486326)) (node (node (lf 1286299) (lf 95667713343534) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 7527136367765052981292) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1130533262801600592) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 127005875364007) (lf 1144019868133081152) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575929) (lf 7527136373262611120182) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 711654513232298012) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 9445795912016963928112) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 86871082819614) (lf 112710479093899) (lf 112710479093899)) (node (lf 1450033) (lf 963882480644571212) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 138001057775624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139654017630382)) (node (node (lf 117108525670533) (lf 864791188510081078) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 138548935098396) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1130512369261789222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007731)) (node (node (lf 999886538786652302) (lf 1144000076923781148) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 98967723868206) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1153059509691744372) (lf 15101321431) (lf 15101321431)) (lf 3457291))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 10604445726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 9371909865326282195008) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9076861061328427384936) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 94568939978796) (lf 1171471) (lf 1171471)) (node (lf 864788446912544912) (lf 86871887822876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 1153059502712422412) (lf 123709085556937) (lf 123709085556937)) (lf 13724936101522781798484)) (node (node (lf 100615582834835) (lf 117661167542358) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 1130537658700693552) (lf 761883) (lf 761883)) (lf 9445872513899808129212)) (node (node (lf 1368227) (lf 864786795630952494) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 9298077843139431333934) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 7674584203072756809742) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 864786796167823406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127557309112516) (lf 1144052857240010876) (lf 127557309112516) (lf 127557309112516)) (lf 15906726091)) (node (node (lf 783713206178758790) (lf 10940022812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 9297942725255005323292) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1130534358286712852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798732086116386390102)) (node (node (lf 7896026202252887867526) (lf 1144031961552699459) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7084333445201925619756) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 1130531062973005892) (lf 6510321749) (lf 6510321749)) (lf 70927023841377)) (node (node (lf 30239724199943) (lf 918834389206007862) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 7674638250666331865110) (lf 1892515) (lf 1892515)) (lf 3457327))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 12215058486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9372081013107238862932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135037413930598604)) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 105563585773596) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1130500274499485732) (lf 134704470204565) (lf 134704470204565)) (lf 17249001705)) (node (node (lf 1286173) (lf 13423018128) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 9298023798844391161900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 1130534363923857512) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 15637733541) (lf 1638544) (lf 15637733541) (lf 15637733541)) (node (lf 8657575985) (lf 9298023804341949300790) (lf 8657575985) (lf 8657575985)) (node (lf 6778560549) (lf 9445669804630327558180) (lf 6778560549) (lf 6778560549)) (lf 3178809)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 864776900563173404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940561512599404548) (lf 1135017070146060352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 8707908139066776682552) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 105562780491840) (lf 95118293082253) (lf 95118293082253)) (node (lf 167130062790702) (lf 963886878691082324) (lf 167130062790702) (lf 167130062790702)) (node (lf 7449698375) (lf 138004279394312) (lf 7449698375) (lf 7449698375)) (lf 7852679219)) (node (node (lf 7822230220957885309074) (lf 12215148598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1130533259983028262) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056427)) (node (node (lf 4362330141) (lf 918821195066474526) (lf 4362330141) (lf 4362330141)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 936838887815544840) (lf 14967038111) (lf 14967038111)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 810742501127651372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 963880284776317062) (lf 138551351017536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 197919140266084) (lf 9076897092324469669996) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 87420906365067) (lf 105563317362752) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717969971) (lf 7527046286976412385308) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 1130500273023090702) (lf 123159329734856) (lf 123159329734856)) (lf 16980549861)) (node (node (lf 118208171548823) (lf 1638595) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 13423067166) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643)) (lf 115457138711704186634747998)) (node (node (lf 55528894341157) (lf 11678122030) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 9371900848231422787630) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942181) (lf 8707691943194918322190) (lf 942181) (lf 942181)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 11678187566) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 9371900864724097204300) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610)) (node (node (lf 114910844559501) (lf 810734798842003486) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864357) (lf 7896017197248293535772) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 1130493676490096662) (lf 46734814781461) (lf 46734814781461)) (lf 16577880247)) (node (node (lf 101165338640532) (lf 15033983072) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 900818893063749676) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749)) (lf 14167680482238421270592)) (node (node (lf 10847144907794593103878) (lf 1135007171320184886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 112162266251316) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 9445795897723312766998) (lf 1990819) (lf 1990819)) (lf 3244337))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 918839887301017664) (lf 131404458762415) (lf 131404458762415)) (node (lf 112713566560397) (lf 9372081014206750490710) (lf 112713566560397) (lf 112713566560397)) (lf 9298226494919463764140)) (node (node (lf 86321931657363) (lf 864786790463569966) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 1008916278163537948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130512369127571492) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248985273)) (node (node (lf 103914386137229) (lf 138548666826876) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 7822338316140471222316) (lf 1548443) (lf 1548443)) (node (lf 9298167940976408625308) (lf 1130534364192292972) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293443)) (node (node (lf 12416589989) (lf 13691387980) (lf 12416589989) (lf 12416589989)) (node (lf 9445602264933595545776) (lf 13423263798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241445) (lf 9076861025044543668262) (lf 15638241445) (lf 15638241445)) (lf 3391803))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555161342116) (lf 1144030863249358932) (lf 127555161342116) (lf 127555161342116)) (node (lf 565315) (lf 116560447045686) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 9445561724836340236336) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 1135012669415194688) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 137998104625160) (lf 121509793800333) (lf 121509793800333)) (lf 8523735087)) (node (node (lf 86321931657349) (lf 864790088998453300) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 9298077833243826683932) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376054855) (lf 1130534359360454692) (lf 6376054855) (lf 6376054855)) (lf 140753999134904)) (node (node (lf 8117414155484147122316) (lf 810733704497758236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 9371900847131911159852) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1130538762238869612) (lf 6510338079) (lf 6510338079)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1134992878205894684) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 9445624786226239815748) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 116557896908867) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 1135024764043100246) (lf 12953460911) (lf 12953460911)) (node (lf 12322920488879407054918) (lf 140754333728776) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880275)) (node (node (lf 47832446984211) (lf 954868679756505152) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 9297942726354516951070) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1130504673351368752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419772)) (node (node (lf 158336117096476) (lf 810742500590780460) (lf 158336117096476) (lf 158336117096476)) (node (lf 8389107741) (lf 7896071250339426730030) (lf 8389107741) (lf 8389107741)) (node (lf 794705) (lf 7674512144379207122956) (lf 794705) (lf 794705)) (lf 3473693))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 954857689203769388) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 14228717652) (lf 128106595147973) (lf 128106595147973)) (lf 1908967)) (node (node (lf 96217938911371) (lf 1335448) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 9371720694350722990108) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1130493676355878932) (lf 5839167571) (lf 5839167571)) (lf 16443416757)) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 9298113863140357341214) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (lf 141304358887615)) (node (node (lf 11611185285) (lf 918833289694380084) (lf 11611185285) (lf 11611185285)) (node (lf 8523358271) (lf 138550143057966) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 7674584206371291693076) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 145136138895364) (lf 3277175) (lf 145136138895364) (lf 145136138895364)) (node (lf 25841409253391) (lf 954862087250280500) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639757)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 7896026204447548293148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852433429) (lf 1130531059885998102) (lf 7852433429) (lf 7852433429)) (lf 16577781943)) (node (node (lf 237595) (lf 85772108693532) (lf 237595) (lf 237595)) (node (lf 12953526425) (lf 7822239236948668891180) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 1153030364848939078) (lf 8389369885) (lf 8389369885)) (lf 17249067201)) (node (node (lf 15503646887) (lf 1008911879311720512) (lf 15503646887) (lf 15503646887)) (node (lf 17114325151) (lf 138550545711156) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 7674728330355460833316) (lf 7047258181) (lf 7047258181)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 16912613500) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 9298122883533751631926) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9076734929752535203888) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 10939990160) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 1638552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 137999715434504) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696983726)) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 9298122869240100470812) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 1130500274633703462) (lf 47834326425623) (lf 47834326425623)) (lf 2056315)) (node (node (lf 105014031999119) (lf 954848892573876252) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 123156845821996) (lf 2056347) (lf 2056347)) (node (lf 1040479) (lf 1153052355081388059) (lf 1040479) (lf 1040479)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 864778000074801182) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 9371900858127027437632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 9445804931310846591046) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 139647641436227) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 16912679036) (lf 11879686289) (lf 11879686289)) (node (lf 12322920488879004368910) (lf 1130531059214909452) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 68727329415221)) (node (node (lf 10256777044238822162438) (lf 1144019869408149568) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23086235734) (lf 1130531061630828592) (lf 23086235734) (lf 23086235734)) (lf 9445872513900345131228)) (node (node (lf 319523) (lf 11543904300) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 963880283097710638) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 8707800028486463782924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 1144008873553674284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 15034024032) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1908937)) (node (node (lf 783705509597364358) (lf 810737553593761820) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 7822203199355556839452) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1130512368053829652) (lf 14295916691) (lf 14295916691)) (lf 69826975260727)) (node (node (lf 6715326495144419672198) (lf 1144030862041055299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 138549069316126) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 891820483057057819) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 99517413499013) (lf 1144013271063314484) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 100067638165556) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 7674584207470803320854) (lf 1925351) (lf 1925351)) (lf 3359023))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 1144013271600185396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590573)) (node (node (lf 12013707411) (lf 918828892922937388) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 900825489059872796) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (lf 17249001717)) (node (node (lf 1302683) (lf 98966248226868) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1130537660848177232) (lf 15101304989) (lf 15101304989)) (lf 141304224555201)) (node (node (lf 8486322024707295297670) (lf 112163608985676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7822284278442500816950) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 8781587017975575740452) (lf 7315693605) (lf 7315693605)) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 774704908015599644) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 9445804919216218685488) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 94567664214060) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622125) (lf 13691453516) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 138001863180296) (lf 7449747527) (lf 7449747527)) (lf 1144045712696983726)) (node (node (lf 117110136348821) (lf 109963377926198) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 139648446742556) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1130517866820010022) (lf 135804116164807) (lf 135804116164807)) (lf 2072827)) (node (node (lf 999903581552459926) (lf 810734804009386014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 7084369475098456277038) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1153059509825962102) (lf 17114603743) (lf 17114603743)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 1134993977717522462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504384708614) (lf 123158187999296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 9076870068527682142312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 95668451606574) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 1130484879860072462) (lf 114912724066449) (lf 114912724066449)) (lf 16980549875)) (node (node (lf 118207768879251) (lf 1638435) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 7896071241543333707806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 1130538758212337712) (lf 778267) (lf 778267)) (lf 9335178535360133824700)) (node (node (lf 1400995) (lf 918829991159496750) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7896161322331974303790) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 7674638246268285353998) (lf 140752589668560) (lf 140752589668560)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 918829991696367662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (lf 15906726059)) (node (node (lf 97316511015053) (lf 10469531676) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 9371729701549977747484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1130537656821645332) (lf 1744981) (lf 1744981)) (lf 13798700558169410289718)) (node (node (lf 7896026205551489900678) (lf 15033172003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 7822203208151649861676) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1130533261996294212) (lf 6510321741) (lf 6510321741)) (lf 70927023841345)) (node (node (lf 56628540203047) (lf 954863186225037366) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 963880283500363828) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 8707655918795945803798) (lf 1990891) (lf 1990891)) (lf 3506479))) (node (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1135007171857055798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 123159664394326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1135037413930598572)) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 1130504672546062372) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249001657)) (node (node (lf 1946329101) (lf 112160387760204) (lf 1946329101) (lf 1946329101)) (node (lf 1564861) (lf 918844286689706028) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130537662458789992) (lf 16980353229) (lf 16980353229)) (lf 3195139)) (node (node (lf 12416589991) (lf 138551888052348) (lf 12416589991) (lf 12416589991)) (node (lf 96718788228421268288241712) (lf 9371810780636921724982) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 9076861023945032040484) (lf 15906709733) (lf 15906709733)) (lf 3277113)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 109961633005596) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 1144024269400817728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 9076861034940148318264) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479126669) (lf 13423108240) (lf 112710479126669) (lf 112710479126669)) (node (lf 167130062790700) (lf 14228324436) (lf 167130062790700) (lf 167130062790700)) (node (lf 5033746447) (lf 138004547862536) (lf 5033746447) (lf 5033746447)) (lf 111830139851395719213236274)) (node (node (lf 7822230218758660702340) (lf 13087719478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 6715398556030482104350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1130534359494672422) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072701)) (node (node (lf 6509813789) (lf 954849992085504030) (lf 6509813789) (lf 6509813789)) (node (lf 4094074909) (lf 100067235512366) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 891803990382395400) (lf 17114587295) (lf 17114587295)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 819749700382408748) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 139650862661696) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266084) (lf 9445840980998586548332) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96216999387275) (lf 13423018051) (lf 96216999387275) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 7895981168451274506268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912656949392) (lf 1130512367651176462) (lf 114912656949392) (lf 114912656949392)) (lf 16980549845)) (node (node (lf 100615582834823) (lf 139651400097918) (lf 100615582834823) (lf 100615582834823)) (node (lf 171527639580724) (lf 7822338308443889827870) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810635) (lf 1130531062167699512) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747966)) (node (node (lf 10773132750418740527108) (lf 1135002773273673774) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 8781478919489890746382) (lf 827427) (lf 827427)) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 1135002773810544686) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 117661435084876) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 96766755192972) (lf 864777994370547742) (lf 96766755192972) (lf 96766755192972)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1130494776001740822) (lf 64327135158293) (lf 64327135158293)) (lf 17114783975)) (node (node (lf 10268885140) (lf 16912769148) (lf 10268885140) (lf 10268885140)) (node (lf 1515701) (lf 7822230229749414133804) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 1130533262130511942) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 10847144912192639614982) (lf 1144014370574942262) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 7674593222366639472676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309873))) (node (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 954868684320047168) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 138553498501216) (lf 130305886871693) (lf 130305886871693)) (lf 1135037413527748780)) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 13423050780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 936838892849070116) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16443580601)) (node (node (lf 846763051944411276) (lf 139648178454654) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 15637815461) (lf 1135019265948090444) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231151800) (lf 7822338321638029361206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 9445804913718660546598) (lf 16443613413) (lf 16443613413)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p28923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207441b87df1f0a37cc7c38dcf065a07bc0fc825d1bc60fbc14e4f879bd23e146f9850b0a5e16a437a8df49f0b102430e8509086d3e0e1f382498b3e065a11fc249047e0e427c0c8450f893dfe2a3848a9ef7178c3204199835e18842048db519fe06642cf806b0f261e444038845103a1f1421b81dd094a142412e8f7a9efb01746ef805f1bd218846ce840900ae36d40a5804307c60f9c0358793100e207421b84a50a123dee6f78df31ef318ac37685d70d2d3dde77b884e9eeb09940ee4525880e17c4271841e8a47148c2a285249d7f018475f4f73899614827b8c4e5083d1a5620786949edf011c097c12f000601a27b0c3171ec13db630e8513086d3dae7a9804b066f215c0348335908a1e42096c33507020cda026c04d031604b27b0c1af1ec13da612e80d29ecf06bc18681df1e1e190a7b2c1af03ba3d8e78b80689ec3185402881de9ebf104421d4f5d90b61e7a180c05b087d0bfe180837905fd3d6e2ca85b09eb304f42ce85209eaf042c2ba84fa96cb0e6c1ca839716c9055e2a0853b07c21d320a9c1570026054a278c6e309e1046607681188cff15a42d8467b8cfe172433d4f5590f21f3642e87cc9ea7184c3204f51842209d27a7c60903a13d3627785509e97194c34740ab80ea02aa1bec37d06ee16640cc4f4987be0f8c0f74f4787ba0cba7a2c0ed02a13d0e38c80d29cab09d43898e549e83201c42c41c1835a00ac11a81c09e7f01d40654f3d80ea02b279dc2b91dff0dd477f887081eb05bc07a85509e5304147944f39836a3cde31981ee9e6b1dc42db447987ae11e2799c0cf042a01d412c45b986ca100a2dbc5b90a7616da798c88b100b0dd440788049e5f0c74796c8850fe321ac3f84f2b881e1814219857509ea3902794c5751c8106160b681849e4f0d941fd4f258b3216c2066c07501993c8e0db8215003d3c8618681de9e3f00542ef4f1d8812015421b4f1b836a18bc2ef4f1983be3c5e34987889e2b019c3ddc7bb1e2721bc3c547dd90ca1f72788c63f03ba3c3e349884e8fb721b43ed4f0d80ce3c2e40b886d0f113c26109828899af351c16d8cd69e0f21dc417c86b105d3c164f48991033a268a781c5df0e361a9c2a84f01807a10c277fc8810ff53bf61e183f69df70e6c3934ef9880e107277bc86d102d3bd60d681c08e4f1c443934ef392d206744b94ef18e220e8439346a38e361a8a777c4070bce1072351c6a30aa13bb62f386408feb0cfc3e0886d0fe91b2636487329dd711642ab84708167167c1f3874e815f02bc00580b29caf0f7c72b4ee98ae2108424646eb8e32166c375874c8ef30f6c38c86d90ece1d32298c3a50cca1caa0cbc16f032d11e610982a3051d11ce239853108f11cd61ed874e8d4330dc640875718fd10162bb873482471c5c39987350d4217fc2ef411d823a00340914403880a0ddc2014777800e1de43bb4ee78cb2118223dc07908f602b2221c05f08853b9638c86d90e9a15143554ee385463a02221c4110a3618c42214ee187ca1d4276fc06d0a5a3b2c3c74edd8bd20702278c3e10e9513b627684f10aa13b363078642800b00140008ecc906b21b4427477b8ef620d42964edb81da05523a8c7190ea11fde42d87f69db3103c0d9803f003d3b5e223877e9dab190476888509da7182401f842e902721144094ed190de1eea767c5010a591efe224877f8c4e3b220b9c77f0f7d01fe0b9807e9d9b179c3208e93083d3b2e42d8834887b104421e4ec9882210fa75fc4111d7d3b1e1bd828e9ca7180c33c48299ca620a2762c6530d193b0e3f588709d831c640f7862f0c661d4275fc635087d3af60da81ee9d7703b40a74eb9896a16c23d4c56f0f513ade1db81829d6b0454082801e9d670404087801e830715d40c14eb18ae213e2757c107003d3ab63188eab8822110a754c4110c6a110a74fc16d1d3d3a9e0da863503dd3a963b287670ebe30e274ec575021613fa412c16d1d391fae44088248f0b1e143f54ea38e2e1cd2750c86f10211e063c088288f9721d43e54e9182da3a4274fc5791d3b0eb40c24e9b902621143de40a98af202a274cc13d02c53a462bd8e909d2f0d94327870a8e971c643a54e958c823a4e408886f10a13a461dd81849d1f3a14746c6530ced3a2e1538e7e9d131f9c43588769d0f17442eb868c9d0b171c2e4868c9d0721fc4384e8187560fea73fc36307f539f61ac8e429cf706dc0dc83909cf3084c12b4e778e2e0ee433987369cb71c4472d4e5f8782397a3d2c8750f4939d673383f69ce707141d8825096f70e6c1cb8b7a9ce303240cc40f581ea065a737c80b0fcb21d43f24e6d882610542a84e6b858239a610983b10721399e439880a9ccb0ecc731c1091c81398613a83730639397e15c831c9cbb0d440b14e5b8ace1ca272cc11102c9395e0b7813b032d1a5630284308d2721b43e040d38d26173c34a40d181a20044069484991160fdc406c78510191f663c287d88eeb1dd442485c49cab39343a14e5390ba221a728c13f02c5393e13a8e4d910e1f5642e87d48f9f22043e74e4b81da007a724c16f0331391e26584fa90e721d443947ad91021eb2722c8890f6b211c3da487f910221fa3c3c87f110e1e1c3c0887110521cac29884aa86af0d5c721c3a907f502a60b680a90f530edc0c247838f061ea20c1c16d0216060a720c16d0305) (ReplayFast.packedGroup 6 0x177a6f9c0311dda3a4c6f94ea9902237d678786409be7101c2f38f709be3215c3c8c8450f2201b26f7c1b50411377e2048dde9bdb00a419bc3371dd937ae0308ea89bd313cc7a6441f880e107a6cec1af03bd145e0d786150a2d216602e81b5065a3cda001c0031b391e4e403879300d9000e03680030f26201c42c8de90b7619126f4c6430005379601280689bbf142c21b4dcf835e3dd26dac615009921a603c8550906f016c75548338bce183c31f47fb8bca3d4a28cc7931e8218fa098c51902611fd6208805f0a3611023edc57109f51e861f883408c3b0b7c21dc30d0fea20420ccc7db053504be00c80d480d722043fd8374800737ac03580430006018402f8ddf1b9e36740cc86f90dfe37cc6f883170c3e143434d86d710ce21a442d88070f1e1e84097419980c2377c0d78d9d00be373c0218de50616066402f80611bbe36746f280431b9e005c7c6861f1be6186c6f7825d01a61b843278627087516fe32685de83df06bc131819980da3c5c0ec40039bd601ac0018de91b3a1c0437c8df51be61e7c284881710da20cc0f740658cb61a42026c1af1f15000e6f28de900863d2c0018ddf009a373c02b8de90c423674204804300da1e4c3c88807108a20743e284371f22140418181531efa0662026c50b0b7d000e6f2804300ba01646e78db51bd2142c6ce861d1be61bd46fa8065000601342d487a11bda14ba032c50b00ca1e4c403883703dd3d2e6ce8de51bd2010c0b1805d00ae377c6da81af0c42206c6f986f51bea16a41f9806d0f221e3442288650f8a1ee40ee80bb03513c662eb86908b7f10242df461d861e18722dfc6210b7e3c061858f9080d701ac6ce44ff8dd204b227ec4fd0a7a13fa40dc055103537b640388368d330c2c31080530812142c34c84369bcf1ba42914431881e10c22dfc5bf086d378e2ba81809a031724348488d870e0a223edc7db0f811e76436879c8a2f0c2c0ef42ef881e00e428b42e985de0ba41c8481b9f0a16fc408c1af1e011fe601a8e4a8dab097406746b588120c5c7b686999f2216fe7c0881a8a2f12242174487890e11f42a841318a2e1542035cdeb00d604c20f7c5a90a5d01ae2df85bd0b761a646f686b51be607bc6ef80490ff2379438086ff111a37d46f884110c4e01ac2f887930f22379c4038845088e21a43e2844103ba140412e86d50e721cec7a58dee8ff301241868f188fbf1f04436875d8f1201b20f7cd010eba37a403687930f22201c42288370ff21f7c0f7443f8286058a0f7c8110c5206d42f08de3060607bc327825d087e37c437d8f8f1be91d7635a875c93e73c2c03646b58bc218943788df10be201b46f38793100e20dc35a8de9088e10fa35ac6f913e61be46f2806d0f2221143ef87f90dea37d431281b50d693c8636c85de8d3316fc2de85bb0bd617b46f88de70de21bfc37d840f1be637946fa806d0f261e444038845103a21a43e287df0f3e37a422386991bbe012479046998c52110428086d706061a64753479f80963e1230ec61d0f3d212e437884b0b89218e436886299ff33fc032479f809610242858437102e2064436885b0f121e7c097486180ea035c06741319bd604c47c38860887f1044220843f1d9d3e1e0368793100e20dc31384110bee193c22085010a5a14bc21f8df10df616a46fa443f89ae10fa6f1c34103f20fbc6f14f13835e0124780c61f1e413b7e329867880db01ac000806c9db7101c014841e90c337ac6f48861111a1be44f9c6f513e5371e329869093e73794102864f13e60acc7c44da982b63b6a430cf871bd51ad635a830306820fc4408c1f91bc51ad60f7869983f209747c78de28b830fbc1a041319bd637b434c84110262377c02485c11bca01ac3c5886f10c21c0437c86ff1bea37cc6f8869b0e421ad426b84e309ce379c6d48dc68b830124313841100d61e2c3c8886f108a204443087c50ff21704185830d1b9e37cc28d8f948b8306bc20881df067e170430f8df30dea1bc46fa8df10e420b7c35a8dc709ae138c6f38da9888e17ec7804131826234060fd8de4826337b4313841102623a9c0fc825d1bc6193432784410a0234040008021005201ac6f387930862201c26b88370a5934060368edf0f22135c42287df1f1e37d437d8df1087f138c2738de71e02371a20ec21b072104c60da862708220c0c0988dcf064e0cac20e8de7088e10fa20ec029083a01b467fcf13102110766808cff080e00a420f841d09ca01b426b846d1b8e1e446d480ed108a00d43fc801f067e01dc167839102fb05f409041318606011c035878b0f261e443c4886f100e21144368811106e1fe43ce83411f2e37cc286852f034204c27cbc62708221ba47cac6f1088237c42238de71f2700a429246998d3237aa7c8c1af0c42077a7c7c3f105393e360d7830b1e333c640354f8b84c6077234cc6990df222366f4875d809637cc7c2881710da1e2403546999bd237b47c38ddf0c4206bc025840900d61e2c3c9879110de201c422884b103a22343e28f85086e077c0ee8df30a020c0c12e86251bca37a420486f50de237d434c8df10b520fcc37687210e721d727c4cdf50b6e16a41f98c188d33175c34c86910b8a19446f749f3809601ac3c98807103a3e146f9864f0dea37d42db85a913e53e1e0fd8629036a37a40258de500d61e4c3c88807108a)) (q (ReplayFast.packedGroup 6 0x6d43ae805b0c4e104403a8035053a3af400f82c703f60ccc77380d49b9f186c6e7429d9eca384c12e829d07de0fd470f87011c7d1d763ae8dc09fe33f7c2fd803d040210bc6fb8463045a022a7efcda3004e08046fb475d9b463d947098e391fbe00a4714875d1b461a4c7f884a51bfa38b40308ed69fbf3f7c71c4ff18c36210a7f6c2dd1fe13f9e37d8e3e9fbf126c2528fdf1fce38c27f1c0631b453f7e6d18f651c26011471c84a51c5a1dfc03080631bfa1e2430d869310853e3602f877e9ecb38e40fc8dfd0406387c6d18fe31b62008c7f48fdf1c623d946e080db1f193fae2fa8ef89f1b38e430d8da300ce3e343c48ddb0d26077412e868701a228440c8818f0ea13f6e3138fda9ecb186c0118f649fbf38e40fc8dfd03fe37dc6d18fe31b62008c7f68fdf092e3faa7f8c5f303853fb66d18fe31b62008c7f48e3900ce1e2c7508edd1fda38a276ec5f51db93fbe71e86ff1c3d3fb622384971c59197622e865c9fd738b46e0862706013fa66d1804903f237f27f3c4491c593f9637f84fc9fc738e40fc8dfd0c36368c02481ff1bee080c70f8fe503ba3f5412e826d1bb63f8c6e04fe59b46009c7b14fe380ae21827f0c5f31fb93f7e30d80491ecb09b47b24fdd8dfe38f27edc44906013f66223842e805700ac1168ef49faf00c416d81c29fab01441858d9c9fa300cc7e881c29fa704dc07b4fd19da221447a94fcf89f215142d84469896238a40dd8e131b620954247822d08d229120b9c0330bea3f2c16d881502e6070a7e6c3ef03553f2e272841e9f93135c08f4fc79d061d0a76aced5107d3f161d583fb0706095a40ccf310e7d1dee3bd88189f8738b424c8e309f830c2c12d4fbf82120ecc2bc8e409f7b17a43204fbb84fe2182403c033083e070c26b88068fdf1e2c3c48ed10d26070c77a81dd1b3a0e7416a821107921e543f7831c892b01246f2448f891e14fc24a4f958d261b547a480191f29106e018841a8dab188402a86930daa07727a5c2870c5e3af27a2c0ed1e963d12095c0e70255377e0298dde9f731adc2ef4fb7869a0fea7d5c3910487090c32b8faa9f6b086c2ef4fb38a1a1b5a7d8c4f508653ebe2e786749f5b196c7d5c07704393ea61ec84008837139420d4f819f0a14247c04fa79d0e1bb27d2c37b0309145e02885169f4718b47554fa19d4221443214f9f87ce3e762cf8e489f370c0c0ef4f9990ae190a7cbcea110a23bb27cac30302a93e462f286408be317c420f4f8f831628b27c5c3ad1c813e261ec81929f0f3ddc3214f8190323b2c2974f7d858603da7b8c57903013d9e27c854b091919162a385b08c8719142dd86429e2316640ca463b909e18ea34ac4f50d293c062cf819a9dd7117c03f4cfb99f633f42a84edd88d23be223ec07908fa104a6dac04f1b693b0630a81dc9d5318042174e71811a007a72fc5991c912a0e3b88402946711a401685e714473a5477748818eca16da43ac56f030121be2a284fa90db2a0c519819d144521ae51281a31509110631a844090cf02dc3bb47878e221e1a432c6151ecd217e0248f6490bb1854788485b8c2a3aa221dc049087521360da8ec0908f103c7b84845808a36d230ec0490c39210e024804c8d6b015435a484180aa3c0241fc1ad1db914c638885308d931c5c364483d89663baa396c7110e5906fe0d681be838706b40e1417b82ce05ea20cc4070831106e203841a90770cf472f418d82d206320ecc1af03b110de204843683bb06bc0ee41db835e076a407c3e31ce11cfe389873e8e8b1c4c3a247418e261d0239ec7130e791ca638887288e571c4439547438e261d0a075c80f01d51ede40787b68f57203c3d547fd908e1ff2411c8471045001e422800680e72174039482190ba208234fc86b0d3d1df6435877c8fcf21ac3f347e190ea1f823cac8750f291ffe44087fe8fdb22043f6483990b6219a3dcc8650f711e5e4378796857f21b415f469f90be1a7a2e2c84d0b8914e64218538900720f429c4801907e14e23ffc8390a711ff642085388fc320ec29c437590060dd23cdc7ff06e91e6640083748f2b1ff41ba42bf8fc20afa075c79b01d51df63cc80ea80e71e5403940078efa001a7bac5d70ced378e0b68de29e9f15bc7924f4980aa3e42180c41106013b9e0da8f488bdf06cc7a741c18bde0702209c4131dcd101638b84049dc70f5c77147358e321cd23d4c16d0f5103de0b880f68d571c6c355421d836e08723a4c7190e911d3638c874c8e9f1c643a74461882611820bfc16d02fd06060b68180830f05b40c341d183660742216c40f085910ce20784328cbb1c7432e47338e2e1cca398c7170e611cbe38b872e8883104422042cd83720b3226ac41509a906560b78194833705bc0cd419382de064a39bc7170e6d396e1d38e5a885f103c21747f58c621fd2375c3e10dd502ce38c80b29d4f01847534ed3881e3b4a73bc5771ced3dc6241842e9edb0e1c1c183309e9b04cc00f4f4b817a007a6fac6bf0ee5096e2f381df8c2a06bc6fa81de84ab09541bd825a9e83185431f4f378a720dd479b8840906b18b476447c18c261f0441a8f5285df18041774e6b87ba39aa79bc8471005205e317868c900f0b3c08f47c7900e1f1a3e0c1af08121f0440b81df086e0c0c28081549e2306bc1328f109dc3166c7704f1787d60d0a749c62b0ca6) (ReplayFast.packedGroup 6 0x17d42f3804d1bee38d40ff8e1280e301946fe83050612022471484d909ae368c6e080450052019c3c787f70f163b4420380e701f206bc6c08d8506860b3c090803b006a37dc6d88ef5044e08cc038829d8f361df43bb429983860bdc6fb426b9c3e01946fe8dc11bb604b40c9830b03162662045c06b0f9208ea044c4a300ca37f46d18dc1008a1e2419a869310ae022471a8615108a022c6ce8e13065609ac70f40898f1e3b2c0448db101ce00f46e081bf0c4617ec14e8e31093238b4223843109ae3b3c7af408b866a215c0328f411bf902260328dfd1b46022471a86151b82211c3c48693008a367419a885704d6022c70f42818ba23c62135c0651bfa1854073803d0616376c32080ed0bc217a42f28df71c7a0bdc27a81d11fb602a4090408b80ca37f46d18dc1011238d430a88470f121a4c421844b1c2502266e0829901ce368c1408e2d00ca37f431084090bf637040388023007a03e40d780451b0236142178463108e1e2c3c487970eee1a4c77b808b011207747a48ddf086e0e8c133826b0576140c3be879a850317ec07381bf0c4600f4223843109de0a042a3877f1ebe017c290428181ce17ec01e8447086213cc7ec81bf0c4637046d18071004602040228d871b0612446f48f5f0b36165406984c304ba0aa40318e130f161e243cb86931fe2125470f40e780ca37f46d18dc1008a373401282811c3e018c3c580e71d42376c29685bb0c4218547168e3500be3fcc403c0251f9514b60328dfd1b460a0470f8dcd004a370402280630f121a4c0268e13100e38d43c58ed103fe37dc7f68e3d0a5a219e37d83f31c7d201e6d18dc11b9a011401285c39eca018a095c74707d1039e3c4879d0d261e2c0d78fd50616039c2e181d910ce04aa30cc6151dd914b63c787f705b60d0a24ac0651bfa368c6e0804503ba0764310830b1c5a376c2248f8c850b0ad40ff821f1dea37da140cda31b9a01946fe82811c6a18541428e13092a112e19a88570c820cae2f481fd1bed0c9e3048618850b01946fe8da3004a37040228f631b690a066d182011bee00946e080451fba17cc17080630f76070a032cfef1c6a01940fd8e1e80cb01947f78e351b4637042968e13008a112c6fb80271fc61e2c3c68ea10f720a146ed832b064e38a416782db0bea37340de828102391e862fa8806850b112c6fb8dc1037e18bc2968e131fde38d419382db1b9a03b402e8da3004e01147f1878b1da23fb471e878f0fee019437d8e3f0f420c0c75e8ebb02aa0a14352c59d1c91112e7f781f51c6901967f78e351b8214b470980651c5207ec70f8ee7065717ec19382db05ba373471e84f5007a10c414cc44708963f0a032cda31b82011401480651c7a08b6031878b1d421492032cfef1c6a0194116428182ea062c1f781a4845b1bfc0b141bd9b4600a426b841e80cb3fbc71a8da31b8214b470981bf0c5e06d40228d871b0601740fd8e1f00ca3af40fa825d050a0a046fb802700c61e2c3c68ea11da21f747f68e3d0bf20c9c16782db1b9a03b41f78299037a08b46d8832b1c52107c26b817d07220cfe35282cc865700d420784f5003e10cc04a8120864f368c013804500c61e2c7688fed1c7a1e3c3fb86fb1c7e0fc41a140659fde38d40fd8e1f1b820c0c0328ee71b46011401380630f1e1fdc19f4065864e0cac0df862f1b0e360c7fb8391050201927fbc1350606368c2968e131fde38d46e080451fee38a401480630f1e1fdc0fd85c11c3d3fde1bd82cf1fde38d40fd8e1f00ba06d420785fb03ea37dc16e82db1c7a373401e84f502fa007c775843282fb00d40be4ff589662aaa216c03908593fbe7b284a29fb7182401f84329faf01e42094f9980da3d9619a8f988a33184c01385e90a313b7632d821c9daf0f84069452d8a5a07e471a452d9b8214b46d1804503e237dc375c02700cd172601480688a5b14b40f88df68a5b06fc13d8da30c5e17a4013878b1da2070c16781f71c3e3fb471e8e391c5a3a9c030878f1d9606fc755869101a614042eb85c90dd614b426b875f0d9538e619a88571ea5211e01187f9808a019a0dfc1bf094701b46d141bf9c7206fc2518e348c3300fc21845198a32019a251c33510ae3b3214ec5fb08961fe20dfce39053a38b430c8da300963d9470984a31c5217ec0df8dfd04ca125c0ee8e310f8a112c19a87f900ce008c6d841bf894638a471c829d1c5a368c0258f6503ea06fc24b8e30837f17ec22587f91b62384c6d18df7004e019c3c58ed1045a00ac0df85f303f638f470f82db1b9a1a5601e86948ff300e442344a39c720a7471686191b46012c7b28e131b0236140148067093a128c24b878b0f123a8476886931dee373c21b8dfd03ea37dc2fa802b083e3be42ae84c70ebb11d44108800853b1d746d1829d0002011c0248ddb1bfa01b43c58ed71d423b447148ee71fb638c40da805b08223b747eb8db11b9a01d43fc429d9c723d947098da3053a373401280630f121a4c6e78dfd0f163b443ae8ed71c523b9c7ebcda3004a17d40e18fd705c23fba76bc05b1dad0a763ae805b1b460a740148ff39dae38a214ecf651c2638e43ae8fdb1c62016c2088da300ce1e2c3c4878d1d421a4c3ee8dcf1bfa06d47f98db100ea00d414e801f01da376a7f9c77f088e38a476e8ee783ea37da14ec1251c723d947098dcf1bfa))) (q (q (ReplayFast.packedGroup 6 0xd1472141a587a606343a0812503231b341994179963a021c55a417783c20a22093c56f030901ce02f843c80e30f541a683fe80a701c4039805500a63662039c0711b3e01446cd4071808e01240258dd0808b012431080691e1610da015c0331fda3a6c2924021837e011414e8341037a38b401086211bfa07e40fd8e1300e206a2010c17902ee00840df8045068206f4716827d053a02d46d18d811b0a06446ed81a51c2600ac0d481fb1bfa01a40d684090f161e2476886931dee3bd47a484370456088418a8311024e1e643bb845b00e506a60228da304fa00840bc81771bb60694709802b1b6201d40dd81bf040a016419541a5837e01141a081bd1c5a0a740fc8203094637f470f87890d2621020c8c17902ee00840df8045068206f4716827d053a02d43408d811b0a015c251878b0f123b443498ef5038601c41ce8e1303f2080c7dd8dfd1c3e36c47a481dd05a2089c184823280e306fc0228341037a38b425187890d26111c3c58ed11d4201c46e680ed00ae05e40bb81bb004209f414e8da31b0e360c14a802b1b6201d401a80d50322069471487a102b604ec1428204834b00d42fd847d089105e60388dcd02ee0d042fa85f31c521a5471e407182ee00840df8045068206f4716827d053a368c6c08d8502f2387c0fd8dfd0c4201c40d287ef00d106960bc8e1f02ee3f8414e4071837e01141a081bd1c5a0a740bc8e1f03f637f4310802104fa01c46d1417982ee008413e829d1b460b6c034878b0f1e3b443fb8fed1c7a219c1a14177853a37dc1008e1f1b4606a46e681bf008a0d040de8e2d03ea37f431081ff1c26008413e8d811b0a3f8c42f87890f1a097412f82610d263bdc3dc87dd1e92210421b8303060a376c280812f03120fbc0d2817702f21e643e6823d053d06a60df8045068206f4716829d03ea37f431081ff1c26080470f802104fa11a47148fe30f161e243c68ea10d263bdc3dc84471e92210421b83031bb61404097818907de14940d481ab1c7911a601d81bf008a0d040de8e2d053a07d46fe86210402387c2fe802104fa368c6c38d8308623f8c34c885f0f12376c12e86931dee015c0768f49086e3b64181850100fa04bc0c88de8804306fc0228341037a38b414e8da30042009c014802500463f7c6fb8e291b9a36c470f81b303ea103c03a8dfd0d32376c225c0571c9511266f48430888f09f402281bf04ba0a1c6fe83ed8c4207721a0c64f05390cae143828501a603541f0824880573c54015427d837e0a7431180451b46010c023804900963fa46ed8dfd1c5a0a1c0fa8ea7037a11242238df71d5609f4718814300ea11a214ecfef1c690a6607782cc850b01647a5412f80ae04bc0ac427d9e960a1c0a680d484d71e443de425b8092019a119c2750faa1e62116ce3900cd07be2cb874c837b016c41a41a7805208b2095c4e90be102260148f6a80e301a4032c789009b3bdc6ef40459b46370402280891c5200a4033833510ae01940268eed1c6901366d18dc1008a0224714802900ce01343c58ea100e101960268da31b8201140448e290052019c3c58ea100ca37f430a8e3500e3368c01486ff0a4a38f2026c065009a0c0c038812c81cf3da40ee404d81ce09ac07681251c3e368c6e08045011238a401480670f163a840328dfd0a4a38f40268233037a09f40388309060a04ac6d18dc1008a0224714802900ce1e343dc878b1d42149471e804d01ce03b40de823304fa01946fe833510ae186471a878f1d961e24349862103ae38b424a805f1c62169c0d3852f031214040ac412b80ca37f40448e291b463704022802900ce0cd442b86191c6a1e2c75085251c7a013420f84d90f1a1ee43c48693080e039c07c81af1b0236140ee8267025606ae2d48fe68257069c0d580b707da0a72038c0e71b46370402280891c5200a4033878b1d42149471e804d037a08cc076812b00e21e243498ed100ca37f46c38d831e9207640f7825b1c5a09747098e350822017c142817d0f7e03820bec03502fa048473d8e7084d7058c70f80651bfa376c185812b1b82064c7c7412b9c3e368c6e08045011238a401480670f121a4c0328dfd037e09ac14c812b1bb60c2c0c581d9145a09741f380d2853306fc1ee8ed684d7058c095c0711c3e368c6e08045011238a401480670f1a1ee43c58ea101ce01946fe80ed0a4a38f40268233037a09ac13e81ab034e0fcc0c48e3f02560c0c12d86fb1c6909f6073817506560482095c1bf03563f341f98e131c7e09f4095426b9b46022471480291b820114033878b1d42149471e87890d2601946fe81bf0b5238fc3a380d304ba1bec7608e3480e306fc03883d707b6034a119c04d1b46370402280891c5200a4033878b1da20a6407340719b460fac6e08045011238a401480670f1a1ee43c58ed11d42039c119826b00e203b42d081ab02ea149471e804d037a0cac0908299859e0a62195cda3011238a40148dc1008a019c3c58ea11df23b44073803b006a37dc6d880871de908ce70f8da31b8201140448e290052019c3c4869300ca37f41598e1301c6098c6da84951c6901c6073826b01da04946d18e1f07d6370402280891c5200a4033878f0fee1e343dc878b1d42013420f8ef90682118c03881750356169c2608e30809b368c6e08045011238a401480670f121a4c0328dfd0b76) (ReplayFast.packedGroup 6 0xa46370859b0e990a36148838305193cb60858de298930ecc796478d9dce2cf4624878c9fe7084411d44dd82d2164422c87ff09ba11da624c19d18351e36773878d18352dee26387fe8f1b2bfc3c6856f1c7e314a3d4c10b09f11e363d48b3d06d21e344fa49c583c23db4145478d8f1a16dc3b5856f0b62151c4e28b7b0ea631242c98713078a05a45bc8c4318a2116433285630e5621c443f87ff0a0a1d024e2c56f013e271443a478d96f212e40b2810b096231247f785930e2605a46238c43098e157422c880110421e3462887571fe51e362b783bb1d221dac040878c989315bc7fc876b089231227fccc490ade3fbc2248f5b0ea612c425c816502162de46238ff318a13fde26c87fe9fe7157c2c9871302d22f646218ad90cca116443888790ffe208426c846e8fdf1fbc56c4ff18282058a4e2c107021627127f7c56f1cc93fa60848fe29fcf027c74845b58ada165c3b085b49fc70eec7204fe187763a4424284049fbf027c0c04fd585520364147476987b61da47b44e4f8d0e393c3a24ee78f522cf45478b791dce3f541b18c4f17b2067c57f8fdd82120592773cee71fab1dc47ea4fd98d660b92773cee70ea63f561a089f49dcf313c7ea83631dce27d462982b307b60fea773cc4f1faa067c0b4871307a63a2c1ce89f51dce2bfc5d882b30eda060c1088c1918a2311c5fe85591e762b627eac19f075a2bfa7e6c3670eda0ffa745c3d71d15368e3b483af0ada368c3994fcb875e1dbc0384fc387ae0eb47ddc3670ee20ffa757c3671d5d3ede1d78ea29f4f1dc42d94e458b260f4c3698e449f1f15bc3b48f4a9ed30ea41ac83fe9ebf0f4c2c987429e97165c2d94f3187ae0aac1fd4f2d821205fa14ec275053a12aa73ec3d71cf93c661d184470d661eac43e8e4a9b7702ec6dd46a78d4e1352785c6a90531391609487451c8a0632778c06b0f9208e2773c32b13e93b5e1ad83fe86570d941954ecf8dc61d323ebc7b50fad0b5616a817a9d7703e40bf4eaf875a0ffa754c6070c061cda744c09f1d3d39f61558e7c9c9719942b1872c9c870eec7514e3f8b2e1d942d945318ac614c271ec3bb0305387e3e587e51c3d08861b9822105c538e637b85229c6b1acc3a34e3186d2058c06f816501da015c05f8eae9c5b116423a4e2986ba059270fc23b06e60b92709c76b0a5937f60f58f468b8b001c2e24df7878e1d0260cc3d51f6d2a0e1b38a8295b30e8435987288f531ea459e424b8756092c43347a998321ea460d49f988b21ffa4fbc05f02c527c625c856b0b6127be04c808f003d1efe2a384908f5306743d4898b1832387c3df49c58922228e246889f8c0210c23f7c7fd10f51ea60ce83b7104629ec2b789751c82271408489f10f52274c15c833d13de27e44fb47a98fde208c53d8975076e15bc44f88a31ca21ea2518ce750e5127c63568e131bee27da411c1a1189d1fbe6fe81a1189e306441187ef14f625d2411cdfd033a208c4f882b9138a0d8456c49c5876e29ec2b78e41021227124f8c3611bfa06744f88e1f131627dc1db89f98ed628c24f8c33b1c52387c4f7c98b138a0edc0548eb70ade39044f789f101f215743a387530eae16cc2cb89f89c53384c70fca7b15fd384e4c589c51d6e1acc4f84dfd9832306a6fbc3b90ed615b43994de984fa11ba6edc31d1ba33cb43a04dcd814203925f5c45908dd2bf608884fa95c715bc3d44a8d8b2e1d842d947a98f52390401a809301fa007a3a3c3a10e8e1ca23d8c7f10f61208e411897506aa274a53dc3b71519208e60c8a7b10462fac1db8ae294f7306453d8a8d0fde2bf45f54dc18b2e16c26d8c4cf01ed2fee061828895fb2a34571c19d06aa2b8a546c56f04bd29ee5fd8a7b03422a323dfc7bf15de068457e4bfb9b620d545fd4db183422fae1aa8bea908716444214da387b6165c1ff86f30e99367e1b181629b370f6c3b383ab06ce0ffa125ce910af6092c7514d9982120bf26c2c1c505f53606265851e98332a3c60c8a8f1b020eac3a98d9906ce27d46288c4f0562067c1fd8aff07060f540c1809d04ae09445fe8c4702fe197c0dd80f902122f6415c83a10d6636147784d9993ea313c0cf8aff1b0f02747484d8590ee1f9c1734d83813a05fa6c0ca8f0ee230661b38403056227d2518c56d1d4619cc4234a2d88b212aa50fc6450921266608882fc8357172c0d5486786ce100a423c4bf0b6d21160508256908702ec0c6483584c60c62415c62b1f4d20a61ea834f07f5208e1d583b70fdf287c53d819d14611f662cc8e568f7f067c0ce8c188f733d5411c44e98e261b4c15c84e88f370f541a783fe8f330ebc251434587c60d123cbc0bb0b221c4c34384ab104e20ac3c087e10f6e221c0c685110e891e462c784590dfd1e36751877f8cbe11d23bec6870e851d1e74482e48dff1d0c41484aa8d33132c27b45f1810205ea2ddc41701f213e208bc1171c8116e63328b148a5b1b0439944f38ffa2222277c6bf0e6513a6798874489470aac1eb8400892b0f5c147447d8da61d02234c7710685116e2b483430a8a13da224c5950b65111e1ce855d010e03ec0bd4345818a397a1a1c5690b650d061b1832b8566100a18ac2b30ee216e214fc0c5051d0a763ec882a84fb208c43d426190f2208423a425f813a0612115c4fb09ee06fe01e8ea88357175c33a41a987aa)) (q (ReplayFast.packedGroup 6 0xdd2727c58f1c9d087610e83908b8b074c198431387a21f3c18941d7821a43920eac1d703aa17120a7c057029d44463b386cea21f18a475e510d87b23922885c571091544263c18888a20f084c15082528dff163c37f4dfd827e37f22ecc71720fe02cc2cf862b1cd9174e2e985d90d1944161ec83fea20718bc34746ab8a8e024c03f44d189a21b6c35d86aaa20304f429150ff81661bdc85150fd832e015c72450fb8762044c051817ea1f321c487bc87f08f920661828818a1eb13542a850f385d60e4240cc3c9061a099c40c50f18c9e0822810c4d52041432e2cf90ca8da30ab420146cf8dc641fa235c56308d61caa31dc6cf0da21dd431d484d8b3e0f9c4264e618b3e02cc83f81971c921a043668125016a3982877c39b0e5143b61da87530a592b061cc8397158143ae363811105fd43a62528514a1cf197c11d4e6d9cda048a872c1cb05fd1df62c7877ca1c7015c0af50e18c9e1c3286fc1410872148a86ec53d0a96124a86dc1110586435286cc1b92171398e1d883e31892398c04980a30a7615044078171003d1efe29d87bea1af1c7410b839086270c4c1384f4d82723d327cec3e7016a3e7286ac1331b613d5e2658f56a1a721cc395417182e20b0c73450c1819243020e7c1cf021a0bfa802c113200943460dd82f89e7f3cfc0048f3ca19f392403a90aca19b167c72b50cb8722392403d90aca193040c089801ea14f15c48534b2387860f1459150c788be42b2862c20910b2058a426c84d00b23e72680c5c71a010e2e10b8690870f0e1c1bd838b1f69430e1c3837b05f54306063801ea17f03fc00f50bd88a6120422850bb832e03d40aa46ab858a1aaa4aec95d12b2177a770c6e11dc142e6161801ea13715c4210909b09ed42de0889096843b117422f821ca16b390485a81849f6b39ec7da8390973b0f0c5ce50b5806a02b2859c1851c8200d479e4b9d87822e72858c2c5072142be02e884ca15b065c7248057019d42ae01c8432a15300640aa50a78842122a852d07f20b202ca851c59f07ce1d42850c68b0bbd422e2ba908a8cbb085c32e509f87be0e4284ec7cd1fe5045e1d98116a137152c2455099822213f284bc42109f942562ef86e703da0cc2373c6dd0dce177a843c7cd047541a630a8f7aa03f05b480f4221873a08827e8c5f51fa13f362f2902c9c5b17cc8344d99875e3f326c2c4cb0f511c562598e2c857f0ecc6cc416b87623612075c16b01d506c60d882be8d3f1c5434f507b8b26421a23ec3cd08f93fae1da907a97f700cc7f543ed80aa0fb256cc2a917f504ae2af8ad8806300c4095425f876e097a08bc575022d2a362b68a8ca1270f6472f480f82de203a837c3ad030541b6301906e85db0bb48364fb18c0a3ec2725c57b1c95110603084408bdf00fc2f74e9387b61cd4749874ca1230f64805508f8b3216ca846c185203a02b2845ce41030a01d475a5089822a061a843c3d30e813d1e0f08f4688fb162c23e50858b2e0f843a64ae3876e2b8a39fc09d189114de04f8f2c862721fc3a1873f0a6e0c4c03550838766060a840c2b1080105de1ee8176a0ff167c1f3874ca0fb11642ae853895fb14ec2a286c715f941ee3608730a0f30ebc1ec8fcca0ef39243c650758af20612839c67308093c8636f8f209e030f9c78050718d0e2eba837c037049e074219bc029066d0db61b6836b100141b6077833e9d8301247604e958bce3a547c947a19d423b443d04fb1807a3ec2835c62d0d1941a617081c2a0cf0c2c0ef506580ae035274dc5f51d35418e0ac81609d3700cc74d4f63806617d477a4f1f80523d8a00bc0171e3d3a6e77c8e9b1de941860b6816f142b068c0d08a14a0bf067c50e505d9be220ca14dc25d03b901b610f829a80cb0194036505b8bee19e2779cef312cd41663158690a0af13d481a50558bea00cc78acf151de9414e00480d4a0a3159c1d3872aa09f142c606419984ca06646e7404d809a213a826c62d1b8d248e285804487e30fc4491504b86aa050c374c6e9066541263af8732a08f008c03350458d6e1cca821c6b70d5541067b18dcea07f26f44f48297135d40f60ce8ad2a02b00ec80a4f0d80963c343cf503b8f16018a81cc0d501bd1466025851890bb015442e4119807a046281bc04b086d40d617b8120a067194c78d50318c263bb2817c5cf0cf140b63088640a057173c33e50298a120112135c26b0381205667f8ef88f271e4c40a422d8096178c116490384ca240a19bc04b0c260cda813c04b00cd409637d87368c7f37c431f46c98ae60ed4364477b8a121dec7c24415882a104428f50238c0217fc27b50218e3a19642a8501f8aea01f403a855106fe061280ece91006a3f8a80dc1a312cd40660a3814b003d405e2c2871302ce156c3f0501585ee3ff2809c219051d38b62ab8e2c829b0f7c2ce814d032d404622a844d0c4e3aaa807c3df0276064a806c59d027a0652805c59d027a065a804c3d10d0e3952803c3df0292064a802c0a5030d26264c4819f1335400e2ba876b0d7e392a773c2a901c5392e1dd87328f1b1e3454748238ac60984725478d9dce2cf43c688229c8715ec7214fe38af63f8a411c82318353fee1b482a91ff53fce1cb82971fe52fee1bd837703c62fea800c6390e113ffe2ff86770bae1b2a7fec60703a13fa62bd8fe89ff7078c1024ff987ca) (ReplayFast.packedGroup 6 0x36d63498db51a3e129468a51f98eb237da8fbca0f0cca27f28fac3ad02fd384e0cb878c876b0ed42b68e12a3e716641ec81969cd30ec473490d70d2147c61e491049e3b188478e51ef868a1a428f6c19d166547ae2b58e3ea3d31d645f451e7833a2d3a8f2c2ab080546361d6918ca3c7152c29f84f6a3c32e143328c58a3bf2a5c5258087144947762b884f68d3315a434c51db8ed6392a8ecc00b0012466a4ccc2c1068e26628ebc3e30b3e3e7c0cb813321813ede3b68fb6a37f1b048df51538ebe45348a9907ea3ab0cf41fb51758eda45d28e9c3d3031943861b490e08f5315d43d45027804e409a8dcc399237119be1dc866ea3430f2c8d0514586a245120ebc35d03ad435608090d48efb0f443be51d18ad2423a716c02f1c591f0602a87c089bb157426e41a58b2606927cac0571f29387e1ce8e1e89d30f34274479787a61e5a7a2c0571e89473e1e68b96a39b0f1c1e183c11741472e1d287289bcf050c6f351b9874646e2869c39b21a543ae1b090eaa393004400480b0858703fc16151c787d20e428e2c6350bbd2eee5dd852917812d1e5a58529168d42ae24490aaa387202c1fb51c18a9614fc27d51bf876a1cda8dec38106ee0bea056c019001a02b28ddc57b0e6d01ee03d8390a3730e9c5ba509f82de427a8dbd0c91c810b0e26982c2a11b15ec7488075211937462fc85fd05f510c62fd8430863f0f346e8831ea36b29fc2948a8095432a842948aa6960326c44e0829713d925a62ad85570aaa2c024b3c969033e259a8d9c3b321b20bf417d81b3219137be0d98deea3630d7472c4a2f836628ba872c665042243927e9c09b003d0b0e1618fd2a057171c8154b078ab2156c2ab8b0693c315642ab89fe931727840d1898aa17f428c1f387f5032d417e01a90be945f06d41024a15942a417c50a8a2ea15718048554b7788da2dda80dd01b12e5262619d8162930326240d181a1130146be2ac8557168542e61d9816d1cf642e41c85075813e41d28d6c5590aae155462d51ab8a7a03da8d4c969034225ca8d3cb55074a2eaa854c0112151208e33283a5104546962ba825ea3230d543239190a347004c0048120a3431634094818ca2631ae4898514d8ae645328cfc3770e9942061ed83ab210146762ff8678a3373acc0b2423f847e3ea218dc7f106354666741872aa32f0ae48b75195827e07ac09651938bee17fc382519183ce082a8c7c5f71d1936162ba8d84a31b15d40c24f6d86a607847b68176a317181c365518980ba3af20a7c5ef03a2180c24540cb8196053a882c211046517661f3816d0e320eec73d85d89b53028c083817e8fa70f9c367829102a90ca619487d2847f41fc1d6910507ce167c0cb832521fa3e7c059816d0e321f4c1c88edd047e05fc1488da8a233002c88c4731a1ae4162065c0190026032a337c66f0d7a1cc28c3c451098546160e8803b02c9454e33391528fa703cc35441cb86ba072c10246a98d520b32299c27f10cd08de15c839f02ce08441e4827504661f443e985330f4a1f2c3f8817b046e0b6c18e5183866604940c6518186d2058a368c3630da145fe2ff86caa2fb05fc35980f90e8d45ce2bc810722e5451609a91449093212423e517b87360cf40958e679cce3bf28bcc6c7133145de0948370a11315d41db80a321111d161e6874484ef16747b94227873a089c16e82d104ed45d61d784ee85cb0e541725173814a06028b8c39b0e553c0e3188f02a18f151c863516f84220e743ca4fa9875a3ea28b6c60304193d1e1a98f468f673f8c80e811e85af1f2c3ca82d7047117163d787b30f2a1f5415b85c504dd459e1b283fea25331fc8948b8ea0e70ee483950458772411288bc5710926459c248437386e60adc88b826ea2d7006400980cea2d31b847b951678842130a8b2c2c906610b2e1658390a2c717542ed868c8e7b1a0439e47458b161d128a0c6cd228145860e3820c8d5f1abc42544ef8ae613ba8afd15f1901029e0e380a704a9457e3438bc4a2bb0c141384e7f87b239fa8adc2ad1e4f0f641d58f26a2b30b1c19951578da620ea8aac3530661454e3998f20a2a3188442f47338aee1cca02cc37b00b13ee635f870684ff02cc13f8f9e8e6719b435e872e880b15dc20287330cce19b47dc514f8c4e177a8a6c6bf0e5d452e3af86ce9f3b3e7413a51498c9e082a8a3c1d3016a0a228a2c2c71e8d450e26784cd05993cbe1c88edd85063b721b8c3cd0da63cbc23e4277900a21f4393427384ee0dc413951418d5a1c1a7ecc0fb1fb144fe36186b9214144f6361870ca277159c07d8e34a273132c7ac513782660b3289ac6250dd944ce1eb82a307f944c636185dea25f151c246452d876a14b2896c5471c91428634490a080b30a3c1458059019944ae0088009015911ce239827d0a6144a63328c62a24f086404a8eeaa24b17f42fc82fea24717fc33b4f5580ba0a326f0cf550e4d36ae7008de1046a36aa3d8c7b1063144867aa823ca23f180c33b47458da61d12884d1090e85425616086c50d76425220ec71d083944762e78676829305240a2801ea1631c6c8585049876a1b04824511b87ce433a88cc009019d3b7603d8edc8bb315ec0b68e430bb2194c05950058af20ecc802511783a60cba767c3e11d9d44561ef8330a227017c0aa50e5874a08ec7aa872ca13f0b0484f43758f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6430c884f0d2620446ce8ca506064812003d0310bce015442d8ca5080e18540d78c85024a1c3c38c8851109e215c75086931dee07746ce843704ba0c0c18285010b123de465084a5093a125c3428c891936212c02b886101b61b542648c8700de00b4003841f1df2157483e880301d600c434f4053804218e41058053066e184c6f8812e80a7008431c820b009a011c0d980e71a2601240298f130d26213c30a812f9ef6149c6ab40539aa21c6c38c8d5900a6146c31885e11f361bb2073c04d008e179c097848101ce3a8442886411e8232ec2218d2281cf04bc2f380e7066a215c7a0832681cf04bc07383268903179c308864110a2213c75086931e260c9e7c98d20825f179c09786110c7d04be30385e70e3a153c38d838f0a9215040d983270822177c781860d0c82215c19a812e882b135c17b86ca864f179c0148d15061f3d04184c857045b0cd412d412f9a46039e02485c880a71c742a7838f0a9215046ac8d5108223c0a010c04d0c72082c010805301ce04bc11685e30bca149c6bf422d80463daa073c0e709ea08b2097c639041604bc8fd87170bc617946598d7f048a1224815412f809a18e4105802100a6039c0978df11e8104be09780231956091480a8d211be21fea097c12f1ed6091c2f290151a41039e0738cc9004a149c09740e7809647ec07385c3004a334440d8cd90c56125c66a40e7a3f600fc184802501ce0374122848310363cf466c8cb70c56129466a43098096170a116c04b086a47ec3068609007e18e438d871708660c9c3658453059e071417b8483090212dc073812f00d2217c3c7825d0fee3c5c15a412f845a3472073c023004a32a2029c0210c72082c02680471922015464291fb0c1a0dfc3878549070a150438b8719103632943158ca1094a190c644884f00ae1a4c77b8f4903ba10dc1818309060a097413485010a0e140c24b8687093a21840978c9b01b642b40c28f95003205940298ca30a4e320c64f87230e4a3cda029c03f20ad00868fd860d0c12103c31c820b009a1c742a7838f0a920e142a08719071206cc0108c9119323c0c3168331194a32841868527182e327c7bd884f0d261a1c0ed40218c72082c02980210a4e357a010c053009a18e41058609081e1c742a7838f0a9215040d98f030a4e3474010804910c9014e6f891fb0c1a3dea026c04d1a7647ec02986471a7d014e64a8d110c72082c38e87171be241a40298d4080cb1a4c073404d9a2232540268d3d0c420c3c0328d3e861f34441c68385036607fc2fe8d27061e1924311828b1a8a09945d8430f9a4e344438e838d0e360e142ef830f0516240c6a2430f8e32174a026c71d0e3606cc208804d1a7e17f48a7404d9a2206cc0238c95009201346a4861f00cb3bb40248064809b104438e854f0e360e3c2a485410e32146c3188f030dda1784326830303be34fa023c41503fe011c64a8d111a7e33840248615061e35240268ded1a75019642b83350b9101360ff8d3f0c2a1c742a7838f0a9215040d9840f0c123c0c69e804d192a07fc69f86150f86351c032879c8f8718547c8479d8a9206cc20785410e3a153c1c786091e0634f480a8ccb004a248a187c047192a34440248ce1082a07fc69f8f610f8a1a4c19a884f061e3f346a390151bca332a187c41503fe011c69f8d1119c23d84349884f0c2a01961238f7b1a81011e20a81ff008e01941878d1900923c4c3e283350f3a17246aa479d83fe346478987c5066a1e742f782cf08751e760ff8d190b7b01241229047195d0c3e20a804700ca149c2de8d1d0bc60c3a2dec5270c2201940248f130f8a1a4c19a884f1ef610ec16785bd0b92355a2dec5270bde09148238cb0861f184431e830f0092216a187c857066a213c3ce8cdf061e14347b745278e3a1c5c02945178e3a1c64835406583fe32746488c8d1ec21a4c42787c310720c3430a863d0b7a3eca029c247223d011e20a81ff00a6011c64e8c91191a329430a85170c621a4c8fd884f1dda325a023c4110e3a153c1c785490a8206cc0328cdf1a46011c3188f0323f6181c68981a71a41019603286310fbe35e2032c04908221c7438d81b323f6177c2f086070a4e185402490670c82338c676806510a1149e6aa81a71aed01967508f9280a710540ff8389070a0cbc03291fb00a624642938c9d19223f0464b45279232210429349198e361c646738cef19ca338c65d86ed0a0210dc7bb903090830c2c48c88410a2e357248cc71b0e321f0c3e28f5d066a3dbc034850100521bb46ac45279a32345419b8d1280cb18342938c9119be019468a4527882a07fc293862b1af232943efccef0fbe145a293c053082a07fc1c48385065e24641858c8d1be2149a48cc5490a9a147c3068d9d0d26213c0ff89191aba3b346b049198c1a3674349884f03fe413c293cce71d9a33aa20ac20b0c8e06cc1c48385065e082c2fe84150e3a1c6c2ef864f0a921534208852707120e141978719123224d449f86d31a92348c1858cee882b1c7438d85490e32189437684150bbd21b650a886ca40f034403f4cc3998635d2902c6310a361bb2901cc4f240312cc62151ff8c5a1a5a8fec71d0e3606cc8fd85df1aaa181c0188d76a3f71c7438d81b3081e18242ef4db58bd6138c23384189987097434b4cbb8c26185468a485d9b6a32fc65d885d1985) (ReplayFast.packedGroup 6 0x16ca100c29b0d1d07f637780b283eb0f8c80541f18a7639020edc6ef0a3907661f18e4883931044207864f08a106663d5907c82a7067c512412f960a2d040ce8c2481d7171c817406f8096009c78a406d8066107a033c6330e1101962d8877280c335842848d8c80a7125c695402d9b6a3a844288f7a80533e5c29240238e3a1c6413d910280431a1c629400580a600140fa802300523574016802120ba3582014c00503ea00b40d980470c0e014c7cc80291aee1e4c292405380a600b400281f51f323552029c02d004600140fa81b30c12011c7cc8d5c80a32a4454486651485011e38e871b08224712016c023000a07cc0f881f50e3a1c6c0d98c9d1932104431a91fb0bbe178430186070392073464f8c951946190c42a87f710a23a8464b80610c6a36d42718525083200b42318c8700a2011c65040518e3a1c6434640479936324c34080471d7a0c0c2e04047871a0e141478fd51e79008e00281f303e21c7438d837f0a920e1438c854d086a008c64a8c93008e325c207860923f63c6c0f286331942329428e850907f60fbc0184047800a008c0fa84350a82153420b8451008e181c65184f7009b138c6234047804600140fa8c9d086a105c22885e70c86214475084090e3a1c6c38c81b3008e327c49e8c53126e3c6c2ef8ca103ce18cc3288bfd0c763292023c71d0e2e447c33a824f08c6321c0168eee807f205c6504031986a1a1c5d3402393e63e6400281f5004647ec3198052804710d40258f99000a07d46aa802900ce1e2477b878b1d4207c40f98d2f1a7e1c7438d837f070a06cc2288f930f3e35dc6bc86070dde18cc2ef83fd07e235ea010c71d0e32205a003c71b0e3218cc19686ec800b001c01080051922008c6898031066e3452018c4110e3a153c1c785490a8206cc0188d231e06181c6908fa11f2500c62f380290e361c5c308902d1be621446648ea105e2019429284d723163482011c005192200840118d1523f618b468f8df11d99008e8fd8005192200840118d17092e347c3158d231f0e1e7a011c005000e00840fe8d0f192210d48fd860d007e103c1c68549070a06cc0188023004a32ac66484831f6234842f287fb109e3bdc81b879f1bbe14046918cdf0c560c940ad828b10ba054c8548f45215900c600280211922012c8fd8f0d00ce348c19a862b10ae3b3468f4005808e01bc4278693000e07f46498005193201546e78ca100620fb2002c047004201bc42786930c2a1c7438d81b308220144316804d23f6177c12e8c970c0e077400284e3194501460108615008e001c0fe8c9300de213c34980eb06061c6c38c8ca11b9e0144646806d240a3292036c047194201b4653800703fa324c132838d070a0a2c38c873b179101b600381fd008e324c037884f0d26373c000826506be214c3ee88511d421bf46518525192e01b42f740eb83b63d2412e826519320134650406f8c860082032c5e71db5013638e871923fd011e7cc8020806309747a14021800e080468c804719ce0d7c1008c9d009207f4697871d0e3606cc0108d550052019c3c587891d421a4c6e78d7512463574208862d0bbe17843038edb09c635da010c0491a5e47ec2f78021043e357435a80311af1011e003835306be0da41008d19193a07f469780471aaa00a4026825b08223274024871d0e3606cc3c587891d421a4c6e78d750c5a177c8fe85e1039a334c76d80ed1f91013664e8d55005234646ae804d0c4200a4024871904b61e243498ef703ba3c7412e85011ef2014e3cf8d78809b34640248d2f208235d2023cd19009234bc8fd85ef043e011c018c62b0061011e68c80211aba47ec6bc8637008e32bc0118f0c808f00846ae91fb0c1a00fc20780490366011c2418fdb09ae1dea023c0490e3235ac24c8cc100ae01d400f80ed19a6009403380650f1100c60cc8d74804347ec3168d75043e01240cc8d2e800f011c0268007004200c41058d1900a635e4075803f025e039c0378cd2825f35e478987c5066a16f2075c0531aaa00a40278d7881cf4054384406f8c3a10ec6bb82cf1ff9014e0378d5523f618ac6ba854900a606cc2a0871d0a9e0e3c2078f031aba1b9437380e7094a330402b871901da3b640ac8075017a32bc01191510d0e2842073c4a5198201246698de50f12125c6b5816501b63e52037c0530052039c12d878b1d4203ac6b985ed00de201c80a8cd281d71c7438b82470cfa4054231841b19a5039e6bb80291f26012467f406f805201241228caf08da2052029c0490e361c642e386091aaa00a40298d5d0c423c7c6ce83030dda140402240539aaa012438e871b0e32146c37683031e3e36740ec861b198500c632381b30bfa1c7438d80310bbd013e789822d0f8900c6327893c8043001c02681b3193a07fc2fe86470e3a1c6c2ef8021194a324c1bf83850dea193c1fe83f1194d0086648838507121b341868331123d006638e871b0822453a003c04d008e0e141c48639041600840298c91192e18542f38007193200c4000804f1912110c1988ca5061a18f465285e70c2a1c6c38b8851109e3a84349886303b6097400c85010dae1a6c6f98ca3083e322c30384148033017c2f3837f0a8201bc64d80db10c20614067900100160064854841f02ca135c81a406f94663bbc6438463006e091406b8f3c8063001c64c86150e36)) (q (ReplayFast.packedGroup 6 0x17a469681b50e2e011c7de8c9310a23b440168027038634a430286011a6a34c43288c5112761aba016c00519ea17a40198a2308ce34c42ff8e951a6900a62a485410e2e1c641fc806480070a54001802903f601345bc829500521c7438b802d052a001403781df00aa34146b985191abd015614a8005045e33f424b8055093232e410382018e3a1c6431782870d2d077e0028c8f045e327a026c1fb009901be2e48d6c809b001414a8ebf040d00b63008676805300141c6837f04a20bbc151400383f600140018d031aaa17d4014821f193a415403780491aba3afc68c402983f6000c6aa802d0e3a150438b854d0cee448c811804d1aed000e01680170052354c00280030e3a1c5c64d81df043e19ec89184631ade2fec75088511f9a1bdc6b841df800a000c019871d0e2e3a6c41f84630f7a19d440985ff1f2635ba01fc0331da2070c750806d035a101c38b871904021ac462a86830ee900a60fd802d03be1c7438c82f3061200fc0028c8f00661c7438b860f106616f442884631da23d8c10f867d0bfe00a4651430983f60bcc18480050e3a152438c89f50f1a0764881830f8042341a184c1fb05e60a5438e87190a3227d41849103050e038a184c7191d7e358424d8021197e03143c642f3852a094e002820683bf001467c85e9192e009c187851903be344a016c02d000a33e46ab822f071a0a541bf825316f100b62a0854f09160a540fd8017000a0bcc2f683170c160c8c192802d000617240198ed4805b0c940028309005a3422192c005071a0a541bf82531a0635ac117846716fd0c8e0e485410a9e122c002838d052a0dfc129871d0e3618342ef83231a0635ac117846711dd0c8e0da86151a2e119c49943178dfa005a184c5ed006608bc76a42f38dfa07246b980050e3a1c6c3058d7f05e6183430a85df036a3472179c0051a0a00cc01441fb8e02005a0efcebf1aa103d65df868718f500860108bb080ab0014683822f1af9005e07a8d7b002e35a42fc80550df214246cb405581ea35ec00b8d690bf2077c6c882f3103a1f1c0fd8d2500aa373c1018d3885e73c740fd8d2483bf03d46bd80171ad2077c2fc420180663a84768806d0d66070a0efc6230e3a1c640fd8d250c42015478e881d0f8e080207ac0171ad210242fc80051a1a06b42a487190a9a17a407a8d9103be365c28e8509189a0d4c341863b17f1077e07a8d91002e35a42fc8613000a34342f486f30c823654428884f1da23bdc7168ddf094a336c6788cc502b603b4192805702aa140481b8ca681eb005c6b486130bf21c6c38c80f51a4a18bc0ef83230de61bb46538d950a0240dc7bb87fa83bf072438d871d002e35a407a8d251e3618bc0da86390bf20cec2a487170a9a365c28e850918961c0c36286ad226218145eb8c451ab61384272874705720d4c5fc40f5800a34342f4805501ea365c8168f771f0903d602a80051a1a184c2f48f4103be213c1818ef70d09005e3478d970a920e141c4854d002e33c4290850d0882349419c831717f1005e00b868f1b2e03d47c68d7a81eb00146868d5b0bea00cc2fc871b0e2e18440148df31dda365466d885105e603b40ad8ea10f4201b401a84d722fe03d200bc68f002e18d43138d250612329a00bc68f1b2e005c6bd80051a1a17a481688511da217e46538027107e0c2469281b5008e07dc30085d2861300146868d971af617a481680270611005e38e871b0bf6005c764468f8a920e143fa8e128bf3001468685f91af6329c3478ebf0a3235a2347c5f90c4b001410445f98c4a1c1c0e486251b2e329c0028d0d004e1c7438d85f90d1e177c00c86291ad240a4692468f8c4a365c6a6868f036a349434dc30d122d18960e48d4d000a343438e871b06fe0e24312864d0de2177c6ca82fb05ba2422347c69f0d1e1a6c6b48441070a0e2437487f50e151a7e34781b50d3635a40238d4d000a343465380270bf217ec6ca8d5b1fda1ef44098f928d37072434781b51a9a0014686871d071a1c6c1bf83890d3635ec31485df0bf217dc6e881f91b2a362c69c825305ba08bc5ae469b800a343428c8ca68d1f0c0c0028d0d194e0e141c48d2506620cbc3fa8d691e921f1419a90268d0b18ac38d87190dda140421b40f59ab6362c0028d0d071a153c1bf8541196a0964249823516ed03c607880f506ee390233cc1c901223f4a324c1c9012e39c2321c1c90c0640ca31fc213053d18f6062900e8c6f21fc3be461f84260a94147429f87c60a7a30ec59d03b1186e1588e7e8c331db44334609813a0942303c7550a6117f615385068bc70eb460c45d39b1608bc69c45c9800a000c1178d2c85470e3415145c39d0614c22e0c1d1041916f62f380331445076606281d88a4f46647af42a3800a094a123c2a3048d146e3b6879a8a0f0eb41fd44f5818a3e7a13dc27b0165138e1ed87671d5d13260408714893b1d6c877448987ce0a42240c6c10eda392a236c6c72131105683a8d8708290a2e7cf828b0165107e1668f2e8837361c33c44198cbe124a20ac6791c85061e1dd818688230f9c805440f8af23f7a1fec36702c90fc61f390ac87db0e6c518438f874239d4095432787b23b5a182c87102550bc61b08fdc853716148fc428b818a1a4213dc6f521450996847878c8393072449e424f87b21a92123c3d71e1109162cc822d8ade) (ReplayFast.packedGroup 6 0xb761dc90450cde3a8c334801e804718ac751865300450b6e37190848547016c21e42878d4613b4365426b90de0d0a12dc135027e19e2129c0d91e7908be01c90ab0866181439b42078caa01e423041c98392112a100c1c922a507ee0e491d683ef07248ec41ed839246da0f2c1c92365077e0e490d883bb07248cd41c3839242e20e0c1c920bd06b60e490c8834f07248984149839205220bec1c91e9905ce0e484048247072484a408983924282037c1c9227d01b60e490c080d307247da406783920e1a032c1c91cc5018e0e4908a80c307247904055839240ca029c1c915c5013e0e486e6809b0724749404b83924062024c1c91d65011e0e48eb4808b07240be403f839227ba017c1c91c6100b60e48f448057072479140238392048a00fc1c90bbd00660e4801e802f3b242e78460800f166c370874880070a9c3b94001808a3afc0e48017008a06d400c86390006001438e854f0e3615242a0854d000233ec3098007004618cc2ef85e11ea6213c77b9037191d008e0e4854d0a9e00142a4854119f6001c0da871d0e361c6428e8c4d0e12181478d85df1a0e07948384007800a1404284850b1a16001c66e40018392000c00c8045002e06d4002871d0e360dfc2a48719071215342f480230c0a1a542ef82f90c1a18cc320851d10a23b440008bdb17ae070c0f3802f179a1b4c66c4001839200642f48003008a1c6c38e81b5002e008c30285df0c1a190442a8ecb109e3bdc4288ed10e2e00141c4837f0d2a0be436584d70a9a1524319851d0d5a1c64015802d1f0a14240008c4d189614ac41f81e50ab2472c5d780338c6e21c2016cd3d05b6333a015c03f1a91008e0e480190006011400b81b50c721c7438d80230c02019c2ef4023800600642f480450c72008c6a08d5f1afe184c7a982dd10a2213c7688ef70e12070c6ef800119d210dc28080068047072400180190bd2011400b81b50a920e14015802d009a184c7a9803d10a2213c42b8ed11dee0cd40e08ddf006632b4670805d01da008a019c2dd204e328a015c00507120dfc00182fb17b1005e00c8003002e011c02485e9005635447a98857066a409c64b402b805634f419b8c94805717a4015804f066e358c02580330bd21c6c38b8ea11da201b45fd8f630386135c16786cb0bfe357c3328c50809f17a438d85490e2e153464c8ca31fa23d4c16788511d423b440368bfb1ec6135c36585ff0dde327c28e8ca50cca1424625404b90a240b43778d64809300142a785490a82153467c8cfb0bce00140448c8e808f3afc022c0190c72000c312402d9ac60b7469e402797ce2d8c3328bdc803300b400b8053000600640fc80270df6328a013cc91000a323c64a871d0e360dfc1c283890d5a0b7417d80270dea3292013c1c90d9a0c341988905008d00660168053002e000c0fc8005004e0154684800519e6012467b854f0a9215042a681a719f217ec00c8cfb10361bd46854019800a33cc67b838507121bd400c83310d36342a013c02d00a6005c00181f9004e015437a804f008a35240308d22808b009c02286f5009e189c002838906fe0bec025806305ba10ea027cd471a42013c6c940639a420b7401589091a2617ec00c404b804e351c68880492076072438e871b1d42149469d85fb1272177a022c027009634f468880450a121bd46a4404b804e012c6b18d1500c33fb43dd825a8097009c02590270f161e247688ef71fda3e1437a8d9280ab00b437d801680a700b438d80030e3a07245178046809b00140268cf71a120b7c663404d99ae0b741708cca808f191c2df403f800a342c16d8cd8805b00140018017041215241c28e13036a327402e803f0fea011c69f802d1aaa1814384402d839200146818549070a05cc0158cd31aee03b42ff8d7304d600b201fc0051a0632740138d3f1aba012c034878b0f123b4477b8fed1aee1bbc7c28d78805b32bc01a8023803e01d483b4003802e07ec0018023193a001468187170e32009c0168d2f07f21dcc37e86f70b4235dc6bc85f3007e357428b8d750c2e07dc68c804900c61e2c3c48ed10d263bd40ee821f04ba09b415a80db198100fe0258f80805b0bcc37b8d791d7e35740028d03004e3c32011c023005a07ec179402d9d7e005c37b802d0a9215341b4851d151500b61c285491c260c8483b82850f1a005c37b871906d201844ba80c5004100a60f6868c804707ec00b8023005a343c64986f7005234dc816884f1dee1e7c75f8d2a805b00140e982068047005c001802300521bf401681c90c2a15241c287190c82214442788571da20cd402690771c261e3402b8ca31c5a322c076815b0f82326428b83011942175401f8021192e00f4860404d80921baa016c01707f21c5c38c80030ee6168437b8023005215241c290771c2607dc02b8d23192214648168d1510aa3b2c21e85010a5d008e00287170e3233d41fc87730dfa1bdc2d0802d03ee0dfc2a4838520ee384c06d8057191e008c12e8f33056900b6002802d03ee33ca016c005191e074c0028d0b0e3201240118f8104ba33f4826830e80531bf40164003802e07ec001802904a500b600285e90bca3422011c00519e634246858ec11e1e3f32001c00303f600b40118d2f040232f40028cf51926009c7b287f8805b07ec00181f71a5a34cc029800519ea06b46998d2f0c1e))) (q (q (ReplayFast.packedGroup 6 0x1d4c2f685bf12560ebc1f6841511ce067c46a45ed8bb617542e685dd0bda14944ae45ed87d61d4c2e488ab05160684473428b8bb6175414544159156176c2e684148bd30cf415c82e48b7f14942df45c98bda24aa295c3bb0af6176c82d90251c8514961da80d487db05bc38b85c8865f046c49542fb8bb617346c380a90ce90be63aa847c836b1d6c4af411b918e23540ce88e701aa0d8474c88d502360674473411b823617543b280b30bb647bc455411b92c6235408d833b12be067447388ab0eae03541cc8345036a220c0dcc77d11fd06d62b381b903661e94439872920a21ab432f82ff05f603e41d8817b010214940a8c4b9037d046e4af88d5023606740a887d911cd054646a80d502360d840ce8963078e1d5c0da8151115506d62b38399036e06e40d983b105f60be435680f90e520fb443d82950f0617c412841518eae0f1c1cc83eb02a20fdc2f4834511cd0546404887f123a11f44a8411b81aa23542ea81b5002a00742ee81b90a561bb41a4811b06ee0cbc0a880d502360ec42ed85d5001e006c45a88cb111e17ec1a28697118202c445b8687010e36b2295c0d506be007400a80d50a56055446a811b06ee06744588599032d14ae0da83490a5604b22fdc59913e117e606a87728a5f14bc46345f5836a06e41f09154893b156424e45f38b0a1d0a2f6c75912c5061e2bd81868bd323fc47a82971255179e2ac87552395179634380bb1c8917861088efe8bbf220c3be45cf8b9e23d22e9c4bb0cfd173e4af8665128917261ec83af1cf516fe2ed85d50b9a17744ae442f885e13e22a6c4bb1e6914ae0da8015003a06e40a8911502a9035606a88c6883724ac20d895e837f15ac50f40d591560da406a8a2f056624aa06ac1bf01aa257a28cc36902c9035606a88ab0a32239c3ec83450a561d94487891d11fe258c2a6833d073616f61908efc8a571f642cc822d23a2243c46a891d12960ae419e913a8a33176c2ea875308360a2c47340d58a3222ac0ce852b067606240df85cd002a177400d890f12c6235451782a922c6059447f80d502161a1c05d86cb12961acc6e1452b8eca0b6c18788cf067a234228cc519033a0f14455854d07360fdc4058873121e23541c78a7b0a56252a2a6c2950a5f0da45174519833a1462295c5370a4b23d429889448a331d4c20d830f11a9145e3b28488890b0d4c327870888371d5c4b141bf8ed615b40df83bb1c8616dc0c2848511561dac72185db0b9a106a276c1690b2213b20dfc8c70ada1dac84785191c7e149428b83551f9614ac29783dd037d14be49785db0baa005400d88fb0d2e035434380bb1b7d14ae292819d11a9145e3b5856d0892423c71f83690a2d14962b6876b211e239a28cc8e7067614940df45178baa003c00a801d0bba056437681611f7204820dfc76b001e00742db8d990a2e12ec25c81bf0a31149619d876b001e00741bb84ef0a3304840b245179136067444944ff828613fa286c55d09db11643ae44e18a3a147c36681251bb512962cd91688237003c00e81b903660bec17c86c70235125e25a85b6838f071c102446da3ee26ba22dc5a11fea2a5a135c46d1da643aa0dfc5690d7e1dac397826b037e116a21bc011001210da202c2c1068e0bf21c3c7110abe1f8219ac3e31cbd093606c8ae923da2fca06cc9db066a093460980d9080a2fcc53a8c491d223cb45e78c15180e04ac438887f03422ccc24b8b9f0efa305c1f3900b070d125e2028bf3049a304c0d08b3301b229d47968c070c3a0e1a19ac0d9049a304c2028bf30eb60cd206cc24d182610145f9891d092e2ccc53a89db012e0274046809f02fa2dac601849b173e0a5c2598f83182e125c59989db011a29d448e809702fa126c5cf84a501b2035c06986871c1912961268c13201a064c6068377030614a4603449b87c603140c943f18b3e0fc224bc24d182610140d08bf2849b09344ed4467852e3bf2126ca75049a119c603856f0ea610145f985b70b660c3c25884b90afe16642ca8c1718062ccc60687130eae157422c8169098e30544008e911c862084040877e88cf1d4c2028bf303060eec1878c150eae305a126ca7b16d615bc1268c0703063cb40858537077602046018c150ac614c4332845910f2208423a84770962105c7e7424d849a305c18bc765061d09362b78317182a0934606844b8b2a10f63b585b2849b0c5c60a876b049910de2cc817d0182065218bc56f086e0c5c2cc8b32886f15bc7f78bcf025610f460684c710ee20bc43886b30abe1c4c0b48591086e1ffc60184570972103c04f80f9091a105c275443d8b2a0c5a21bc59102d21c4c26389f8880b29d44ed83ad06ce3cc45cf84050eda305421e8c1720de301c21b844b189210ec5e7444b94ea276c1d683671e622e7c202876d182a10f460b8e89180610dc04e8b6b088300cc298443d8ece101221dc033025510de3a984058656276a1fcc0bd03910cde1d6856f024e0cdc72043899c9243f403143878a52303219cc3650bf90cde8f9830921250cd67488c14864b084c1448e790c860942191c36102c1046627d811909ed0c8631b8808862f16c425d8bfc85bb15ec7218e4b05ba4672011c5970ada1d34011874e861f15bc7a5424d8a52304c5fe84bb0b6d0906120824d07210c2603a803503910bce72482ef86ee0612170c3a91e61) (ReplayFast.packedGroup 6 0x1dfe43881b38256244208ac3591fb904160d9900d020e03f437540798b3a045c265857502da04147238e4109f20604361837706fe109c143819700f2012a082c59d0996041408a8385203e012c00c84390b7d0e162ce84cb0aea05b40ca8e4905e6012c1c288688ef7084400e468f8cca1a3a3b0c3b71b0506ce09e900b201a06cc1c08377018239048d582008e93167437581950e920bca3aec59d049e0f647488fe305f6065a3a4c08d00951cee204840b0b06129a39bc13d02120c8a393c531052e399a392c4d3028e040c7be4723826a04fc100471ba1aa1bac0be81928e1f3f8c07e8e910102407420386970de61c3c369883d12351c3e203883d12910bbe37582ee8beb101c20588df11b623843ad85f48aab15542ab89408df3478439546a3830a0ddc375819305e604e4351817c8dd7030437546f3a01e1ad4375c0bd00311ba6085818322e63cb41bc809521aa05f400c837721c6064a373c3e300da064a36bc17d1f051b5635a83df0aea064c72481450a8e080420d86a48d6b030480346b181ae20a2357c6851f3d1a960238de28d47151c20d468581821a12117c3bb0af608bc0c3803d1f6210cc300864282370f6408d8f8a8d3f0c9c11f469b89f6256a34bcf831d223f8c17d8f9e8d2b1dac84746938ee208b2347c4070816158c6f485308c1f3e7c0de860e8b6b16d43b08fe08d0b02f4023840e8d07012400c842b09f106d68b981b48cf3434c4414677800215422fcc713081a102c2fc443d8ada10f232ec4bf1e9d0c067ac851f0dca0c0227dc4fb1275104e7c186212152104a324c6810eca02ca30bc13d1eb21bdc0b144fb915a12ec44088ad0976103420584fb0b3207642db8f251e9e259448087530aa6235c389858f0efa059c27945ff82ce1f8227dc4fb11d117e63be858f09e517d6298866510f2208423b45dd92863f9c46944fb8bba1dac27d454d87ae3eea28ac40d08121b4c28a44fb89f622b42a6892c89f713ec2eec5b7097622b22eac56b1d7113ee2c8819d0ea625843888169081a102c46488ad11ae12ec2b78fef0b6224442a284fb0abe1fba27dc94d0baa13ec2edc6fd02c917564a6810b11ad173e07c81648b9b23644a48537115d17261f080228b7f16746c0452f88b2185a295c40b081a1f82292c3dd138910de2b886bf23c613dc88584cd0cce007a20dc2011f4a01fa1f6c0fd040105de1508176871304ec807815d017a030402440f182da03c42a84373877642321afc65f0ea6390a19bc3b703090cbe15c8e34861f361c7f380eb1c850c26062828c83e317fc32a801e801f003c0f84249801e092217dc00f06110b76007843684b7003c12d428b801e0b72011c00f004509d60078388846b003c19b4201801e19220fdc00f0cf1072600781c883ef003c10041ed801e07ea0f2c00f03ed077600781ec8383003c0ee41b9801e07020d6c00f0359069e00781a68293003c0a4417d801e05f20b9c00f02e5048e00781228113003c044406f801e01ba036c00f00d901960078064836f003c1b94063801e018a030c00f00c1013e007804e809b003c026404b801e012a024c00f0091011e0078046807f003c01f402f801e00ba029c00f00a500b6007802c803f003c00f4019801e00620dac56b0b62151c29b809f114605420d9c17f03020ddc08dc53b032d035637090a2803b0f4472a400f801e14ba00dc4b701c900561d99074801f22ac159800f125622ac00a85bf036e3f9c463852b0d050056292800f925606d445582950bb6175415782a911ea1a4447f82110786035400785cf003a258c0dc8687110e1f5413a80b5002a046c1be9074802b24ac0d985bf0ee6027c6fc82351b65003e45582a90bb6175434885cd055e19dc0da801d11fe24ac4af839b001e005400d896303721a1c4418e3b10e61dcc2fc872702360d7c35681e4803b03547c185db0baa22ac15486912146005400e85f50dc20a2c0aa40d58b9a176c49585d50bba239c0d088c701aa2572145c8ab0bb6175414584f50d22428c37a8682836f0bec0db40d58a4a03547f7811a836b06d445582b30b92149420d41b587da22ac1598753036a0c3c19745c98bb617542e685dd0b9225720dac5db0baa17342ee81b512b906de0db81b3013a1972341c3691bdd19f67cf87728cd30e9429886650f7106d60da892a8cbb0edc12c41f18aea011c723418f815a1eca065c1f1032d01ee02b80cb019e063c03d46518c9a44f229cc56308b214e2239c66508e5121e0b6859b0996121c6c24643877646ea177c195032614ec1774641801a00240aa463b855e373231cc0f902f5048e1a4812284830014120433987ae0ce2193c3a9064d17d637185f489ff0d5427f4637875644ca31ac59323a5019e1c1806688ff036457442db8eca0b6a103c47f040d18be335865c8c4b0f2473042d7873a0b5a113c235044d07561368818835f06bc0ea4621a1fa42ea1b9c7171cd90dbe1b7837286271c4c189402f855200ba091c3dd024513a62c584e88c2f05a43cb41ed876607b230ac5f722d9184e1d38fd88c230f44727460f8b3e42fa1c6c36122f1019e1c6806687f31d7c277429187b61d9c148424984920fe47cf460ba19e3cb2011c761004518261dc8673108917f61f283908be30edc304435f86be03522f6c4bb1e4916fe4ac81a311a9105615c917687db)) (q (ReplayFast.packedGroup 6 0x14561ea834b0a0d008e1dc802289f71dac12244e78c56371c7f5440d88464042205c57103f610ac7b344098c62139a067c0b52019019645680650d36068c295855b02ce102427d80cf1262102c2fc88fc88171034205869b00ca405c4188585034622f424d861d0c7a049449485151229033e20484fb00ca1a6c295855b02ce033c4b0876d20f21e6446685f91171033e20484fb00ca1a6c295855b02ea059c206840b0e2215544668585202e17e43fe8831117221ec15581d90936187472d85450a76049446286ad0a2a033c45d81a9023115561b385550b35168e1d5861a8b3714ac032869b0ab6059c4b285f9120115561ec871100ca1a6c2ad8167081a102c15581d91e6203142bf837b10020a3c3c086811dce12c439d44fb80ca1a6c0cf88e88813019434d819f11d21a6c2c180650346067c295855b02ce1034204840b1f3e02d42aa80b320fe1a0436f84af0f02200427d84e71acd15563b3892c8a5716a434d44fb8522122446f44e79d56110c02d8f0085930b2482144cf8dca1b6c00f44a58caa3a8a246c13d094904fe09f80a488e305240c9419b8b3a012c0cd406589f601944ad44399cde17a20d9c545099e043c08ac06d1c91019603288d6819f06cc461406580ca2584464848d022a3f8c74884390bea033c1f6876d06ce27dc2734439822a15ec2468e911cca101c44e8fb71b321db41b388a120da0f541eb84e71d4e43c2203ce911fc60fb41b5c14123010456246811506d622b47f18e91020a10e41f6436b8bea3f8c74883ed00be460208ac36b0b0a1c4c2468407081a1024205859b0bea3a447f380810aaa08bc6a7852b0ffe169c0d08883103e11c408a829b0e1e17722cdce9101020eec2d285a70342166c83a88ac8b3716143898407081a1024205822f1a9e14ac3ff8883103e0a6c23886cd220223821b5c96500ca12344b0859b06d61d7c0038e430c5a05ca21cc4390f190dae3af85d9022a06841b580ce82e70eec3af800702e6194c145459b8ebe139a1b5c79d06d5139e721840708123a4485585a91c4d029604a80a50031123603289611c7a2322243c421096e478c246436d83060ddc805406580ca23221b5c8cd11860a440d9c529118901d6307851c80cb01d42ac8711081a102c2d185a900ca0dac43887ff02d2121c0d98fbf06da14a43c9878f0d46104445744878ab2102c20687110b4601d41b588710ffe05a403284d703063cb42e687b906fe121c29b879e86d701942d4855906d641bc0c1810b07261ca435684e7124a425c49044e786d6042c2ac85a903060e4c39486ad09ae01940d087b90a6e425c450436b80ca16a42cd81a103663efc1b6812b06d6244a1b6c8e30d46229a1b5c5290256242c20888dc836725244708941082214a44a140658b4e16a42d185590e22101c206840b0f7601943ff881f08e202043e2406580ca168c2d485a70f7615643c5865f0d1e118c0b4871b06da06cc0b4871b1fb616a43e1803901260dac36b88e286d715642d4836b0e521ab4095891102121f021b6c8f111f2236c294841111e501962d185a90b4e1eec2ac868f0e22101c206840b0f8e0204238881f10421ffc1b687290d5a3a740b480650367253c47585290256255439b891280cb101c0b481b302123994666853b09ce23c447180930e7e0f9c03290ac836706cc4a647c78b52169c3dd87c5989206cc796894c84930f9c12447bb8ab21a3c203840b10f2208423880811e5a31244a6855912221eec07c817f076e23da3e1cf2d1fb631240b485590f861f1446d88dd076e3aec3dd47c58a520f9c80589528f873cb447888e3076e09647c1817f042a041c0be47c186c20bfa3dec0391e551eee203840d0d6604ac78384ea8b371e743dd84110b36161c14888de8b3710442cd85590e22101c206840b0522249c49288df0af202a47df816911da241c3ff86e1074a1acc416887109d61ca407c8753233e39023ddc79d129224c42bc91731d3e3e2c04a80fd06ce1e867f880188f3b033c27189550a52253a03ac07512a61e7429485a70f411c6e75b81831e5a225c38d88da8f73250447088a50f53060c796871b86f20ddc04b808d0e351e863aa89470d1e23dc4a691a511591e764a985290f3a1e7e2fa889111421084837818322e63cb43d4889d06ee02542a284cf0342006487e88948f3b3a2404f879f0f3a06844938f2d11791e7e83a8377013e1a8c46188bf0d0a12dc8968ee88d47103c04f85790d451e7608a8f2d11651e4e2ac8711081a102c43887ff02d223943c9809f11511e4e2bc8f71118a22a4351d17301fa1a8a3c5c407081a102c237882110f20db439545f5915214a4453411591ca14a447140cf925214a4493407591921d542c285590e221034205807520de060c75b8f2d1eae0ddc1c980810d5a402c39488710ffe05a42fa809f112901d646487550b0a253408a813d201640340828377077e0f8c39b879300b6033c03a81850a7a1e2c7ac47938eaa1614291878b8d9a1d0444188730256226208ac11505e21d542c285590e221034205889902561e2c43841158eaa16142ac81150f261e5e08482c31892057c0a082008f271d542c285590e221034205878f0ffe21c40958907034223723c7c407081a05a446e812b0d6621dc41784eb0eff03e428c41158e22103420581150efe1e2e3ff816911d1) (ReplayFast.packedGroup 6 0x1ddc269800f239a008452f8a5714c225b45298583040e294419e82b900962964265857504da01e427080c1017a0004267404b87360e3c359812b052a1d1c43b887909ca1f9c4108beb107a0b8c32f8665010206ec12a8a3a8043003c542886b01e2134c0a6802112ee2a6c5388a99040e1df4532888311160cf4439880d0256076c54991a514890086542814d001e473443580f109a61ddc41c814d0b3a081c010825904da030405e80630d4a0ddc04b804b032d0966103814d0b3a122405a8e49032a0ddc1c181470296080433e817f009600ec06f8295070a1fbc3be888310e614c48b8865f04b228fc19e8a3c870b0e6c08f8efd06420e12244c4890a561fba244c11f0a560e1653c8a6f1546293c35982b9076e027475d8746804329dc5368ab3067a0e5415c852b0efa02d4442888b032a1fc440681250709003e542886b01e2134c0a6848901aa3e7c010800f0d0202d41038a97155e29ac54f882d1d8604aa269c7530eb21d6c2448ab281e305342ce871701e1119e0d18a24870b20d477e41db872e119a08fc39b0e4d005e29680ad023d003e3a9859d02da132c2ba80790002154413680bd0182005c0ed800e84db15d42ce8385012e0bca103c59d0e4a081c04b808d0dd6012c0ca42078b3a1c9408982ef00961bac33e418f807e095a078c57b1d2240740c78021011a1d2402580f109a6081c32186ef0a41063e74883bb0af609b429684ef00f6063a08cc59d09de132c2b986c90d7e0ddc08c819682270ecc089817e84db167438b8e430af63a4480e820701e21d22010c02100f6446479e901b1d2209b241cc07b12fa25fc4b5896d12ee20ce01986068fbb12cc4f1467d9c920e0c3ee82f283a31344362801e804346a40108f9f0b42130403d880303a23a9c291845284db168426082b5100620ca010d1a90cfa1d7c06992010b42130403d82b5207e008470641d181a6168426082b5207e36dc6fd8e0d04da26f20c3c1d1007600dc0c3467d8b4219f2419c67b207e11b470543238d520c8a416c5831459207e1b1820a8d2314ec7bf42179b8e085c348481d90b2147a219c44d08a600e4219481b82ca3ec422848198eaa319240bd0510e5620561d08ade9027171c7d746c3838a430c739442f8d8610ba3bbc5590aae2a62382c6230e09180e37a845084a3095c30182508c5300643bb807e8a473a9c37a86292312148a408c3a1073e2bda372c6e50eb21d6c64146e5987e1d5461e44a5878e0f0459a44298b06116425984a8836f12940db427784ee1b942144301827a16741804807884e1142401c4b313f9085e10b82568bfb1c6410985fc9003095c12a803b0055192e22684530867192c21941bda14606f478044618cb201f423047fb84123f6c22847318e9a1d3c785873089ff379c75f84fe8ff312cc4fd47f78866114237bc6ef0dee0bf2002c00521e51fd61e383d1239d1fbe53c833d14dd133e00b85508853132c0d384cf085247723f5cc3d0fbf04ac61547dd8a7e01fa3e3c33d08fd1a7e0a0869e8eef024c3bb470f870643f401541ab833e264203dc07b033e06ac4c842e988ae020403f41ab92f606ac38782e888df11647fb846e80f701ec4d147c58032437c37b87a08d3f04dc00c41ab92f606ac174829104961f022eccb510eaa2d3a0d5c97b05d21a7c0d585d88f770f3c05d852a8bb30ba48378a03137a0ba4148824b0bb11e7e09b80fd02c1176650789cb07ff10ec508432380560e42125c76d04950ba603d89e9047f06844d141ab82120b0c624809300320504191407b82de16740a6879f076e02a403d83e3042639240cb80c70bb2012c05190fb02fe0cdc01d854104b20e440d5829880f71e7c1db807b0eba0f643dd875307fe0ba411f87c194221d5450747bb8f760a4450847bb849e02d405489bd13fa17361e8852a8aab2ac4175c755155d0ba62ce83d9032e051c87e816f21f600ac867882523ea1504174407b8f7201ec3a989e90eb212244bf407b8f721e7c05483b7029a16740b7897312da25dc4b885570f7602d42aa897f0e320f9c34b8f8321fa25f42e6896f00f6433c2c184b308b205fc1758f330cbe45c443887eb09561a0406a45cd87ce09d44bc86970b9a25f23ddc14d12e20edc2ce8e49032a1eec1c18147029625e43e08019203a028c87d897d02fe25bc3e1c6b301f20ae419e87468aab0f0c054855512ed1f06049807f0a7e0cda3ddd08907091ee609e91808f231a1c3c8479fa2b627a43cec1a313211e660d189e88e7b1b3439e828c8f273ff483686428f1f07841a891648f173f842db477781460062337c75f0cde02cc83f86d901111bb631986ec8d570f8c10983b70e2a032c373806d02fa1aac72440cb826603f4065467787523eea2e5c5cb1ee912d62b585ad096a19da3bac3ab055a39fa2e7c5cf02f51cee1bb90ce8e3704e48c04655878e1952211c423091d1c561db8da88e1f0d9c77146db8d22428a34fc107014647d234dc77d162106be3be8c7a80cb01940d7468f80ca1dd229ac0650eed0b5e439871122e23bec29a82d68cab0f0c5e1465380da449a315c75518f5186e1ed87671dad183e3aa8c788bf31d9c34f45f5842202ec30845dd8ada1a522eccfe305f63a422e6c6b305720cf43a380f9219e05fa2d2c76710cd09f613e87148b3702d48044555816a14ae34384b30f21))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43122c8c081189105ce0b985359b0e2c4c640828b061d141624d83e3018a04cc09c861e89cf030c05f82c9838e0062145c75f077205bc273417386fa32040b984f507ca2d343af82c9051608de0ce8b1282e72e3c5e282970ebe05cc5898087087a304c0ce8b4d1f3e3e0c83f80b3016a049436686df0d02371c11b8feb17c910f68a5830f833a2d320b9c75f171e2f1414b857b0d2e3a447f18e65087a0c3c7218e4b169a020407c8be5182605cc32f86ad01760cf463b8e1f0f5e468227dc2a901bd0a2e0b6857b1fc639941dd830f1c960a2c07e833f0839137e29a903a895703fc0868018887b0c3c7218dc709e10b2676786e309e20d542a2853b0d161a24164801f0d7a464c397437d802e25ea0f7c5950d25077e41384aa8387143c257418f8ada1dbc2244017802e0c54555414b89be05ea0a3c7530891046610882972011008e33280230a6103ce10882970b260462034d0f90a61008e84e8878802f2a5c542897b1556005c0348599068a29ec52e8a250786059c2b2839908b2008c55887130d0e163c21e86f7155e1df444187a510e61f842d58e5b0cbe03cc55282af028e02d437f84b108d619fc0ef817a828f397c1be8f110706052c0a3818e81e7131c54f85d3151d008e53d8a2502ce16640b787191f3e3e0c1f3876505b6145c0608023016641fc1a187d314ea2a9455786df153e03cc3888e6901de29ac3f182b9067a184a077c58916f501a64bd8a7b103a28d200bc97b1556005c034871f068a2a5c5428a5d009603bc55886f7006614aa077c34514ba0f0c54b856314961c7c38885991f3e0f9c05a845901de14ac3a981ef0e9e1b8c37086810686070c5528f51153e28942c487d1098e17fa077cf9f016a0f0c52588710f9e19247a84069955e15b45258a970b322a34558871309f61dac1da8a2508920d0c5358aa5153e162c0cc401792f62a5c00b871f1556292c51a881d0ade01a471f86f680d315bc51a81690ac61c44298887110fe11642c887ff00d212ec3c640699b823d6c5588aa50a0a41ea00bca97155601a44be80171de501a65578aab102a1c4c41a87170ada2a1451a881d14ba05a42c9819d02da0eec7f180f90ed60ed4224900323b60c3c53587b3154a2a7c35686bd0d6e03bc263806920fa0f743c285e908fd20d640a8aaf009628d441a8a4b076a1dac1e88a85103a29ac1f9868701763a447f191db1c863d4404080f90d5a197c70f87d08097012c5424835949620b62c9821102331a1c08c481d950a0674512481595622a345574311862218d20ccc167088e131c0cc481194a61b4c52d44698b3211a23dbc7b709c11ef61bd821921691e6e1528e78802f1dac00b462788aa189c22641c38eca02cc28b856f038517f60b683b70bf91bde5588413950a1d5c55741df89be2a7a0e1c59f07ce1c64209402d87661c641f3859f005a3e0c87e8f9f215219040ef81c3035a3b7405986f72145044e7c186b51f3e051410081130dd519be3be8ba289cf19bc1f380b320fe3e0c27390590652435a3c9c3ad22cd128e1d684a28dab0ea43cd462b962e1d5458a460f8c1e18ac63e40638d6a1b5405e80630d4a011c1bc8097040205246d846578dd6037a016c3b7013a00b22a0c767065507360e68088805b3e0c7cf8641005a05fa1a4c57b0e2e0ecc1a44337818a076435a849b0a76151c0a2841b03b900ae04e83b721f60cdc0bf86b50a82040c015909e86931b048df909f0692195c72990c28e7b0aa40f0873d1ed91e3e32187bd08a114563c78bc088f314a45a2424796b614c45e341f38566145202ac0c507563b8c23c82471d0e3a1402a81f3220d1e3e8ba8bb68eef11f43be8ac88ec71db4296475d95621d64542461f854a187c01f83b91d0e0c92000c00112f51a361cb8395134d0006346859d03b20002346ca3503422a14000833902a516ae55791711509005e1dd857b1d2240747f184ef002d1006200875b163109461db809d054a39e433a83b7042602741284555817e030c00c440195ee1d5457c42f5957214c457542eb84361a32127c3ad231a3ca410040fb8a622b0a000c001052203ea08ec66504f903ee07d8a96823302ec00e40fb94ba000407d81190eba093c2aa80b50b9a2ac208ccab1000203ec1d681190ea60bac3cd857b090228d44bd8a7504be29ac0b480bb14961a84343882705e904663dd8a3481f72ac40008747049e0f643bb83af0ec61d4c2d5832702321004512897b14d6047454f82b101ae036c07d91df1b4d1d8e3b180008eef15543a38ab10ec7093c3a4c0b50b991d1e5128727833e28d236ec76d06551b262988665010e09f2350c3d10e26465a314c629160d19f61d582b1105118a68ba89688c4b283c29889ae8c371a1c5a84605969e14c458e4539874e2052295ca4b0a622aba1abc2b306ad147640e851c8a431d8c84044e5805618a225ac7530969121e2b8848689c31c4429c42f5896620b2002c2f5000900de01b879289a70f743c744cf8dca1a82252c395102112261e284a485931b7416443858752186a0bbc21302ed0b8e1f38624850f181414342278e22089a0eac71303a9096605a801c84ab0f0c1e383c5165103c61e183c51649000622d800080f312cc612404b852e292a010c33d057245f2000ca850342000451a400f834228d2000c86b150a41842ce814d01e2) (ReplayFast.packedGroup 6 0x6541c080c10dd606e407b452d8a6a033a188c3d30e26084434380bb0f2a0c4413c4307a01e04ec35a8347060d14961768faa86bf0e74108835e858f0b1c0808db0895f083c14440cf819e1b7461b44999c9a1df2238c355087d10f6159882885c70f7c2384243896e426a11bc2b31c0508ce2bb8762819f12bc63180cf0a4a2d34062849b1556064609c813303f613ea067cb8f072e12bc6318bc5093208440c88c13046e14945a68aab1fce2c4c0b38c81178a0f0c2bb86870b1e033c5f290ed0b7a090c3be40cf8e260ae42748233019e31da11bcaab095e318c5c78bc5093206446098237169a167c0b78577087a0f0c1cb84111f0604cc171880907ee1d4c030d07f01661b6482c806120410b8e6098bc509321f3c3f6875f05c510f619e904917c906465c78bc5042212641cb84af18c614945a6843d19022aac343871307be0f0c7f3900f02762c4c05a816706aa08cc30882b7032114962578c63046f3f9c11b443d895e318c7f3843d1625141625b80e089bf110c38440618ebe1ccc1fc86bf229a0de41bb8ee50cce018400f874b0c461c0a012c02509bd13ce3af86b71dc91396080804903f63baa257c3eb08c600120c3c3bb0af63aa40c34499852e2e3a180c301201911d622c868700ed0e2622c80ee86bf1a1c274423b84220a5c3f487e50f9a202c11d835f03b50c1e05e84ab02b90b5e1a8838884b30e6c19e82d7238500160028c628487221c00e87d503aa09c2010ce57201e15fc12c4005986e008439c8005099e0df4121830718fe2d342b181f50c7a139c63b8c13225219e423e43078486008439c80050ee6133c1be8b4d178a0c1c5e28739055e034c3438e1706d20fbe1f78e24860f31fc2b1839b078e1c4c33d9129171e36248b8811f04220a5c438833f00d621fc609830708fa377409e8c768867027437582ef02721392121c0210e7200143b984cf06fa090c2198313046d10ce33d912905520da42694313876e1c5404e817f09f603f42aa4181820e0602121c0210e720014267837d18fe2f141218237234a1cfc637843b17c9090e63f91290b222e3a002c005186d02c634f816280ef1c4c26384f30e8900de1e38848800b008439c837d048600146c385050bf900d615c833d22ed00161be802104860aa41b48037162606745a6816f03ea0f8c06284fb1dce12f432785192292083401a8deb0162114403b80050bdd090e1e387390486361c1578bc5162606745a680d30d0e0da418980b5018202f40e0843307ea17fa219c6870b1e11643be86ff110e12c43c080e5189e12bc21a84328627037c04c808f059305f40b142438e72090c1648ac1169a2f145c78b13052e021c1b4847518260c4c1f980d30d0e36b470191c901ae03748068dbf1c3631dc24c86d31c323ab4711431384220a5c0b383c70e261a1c3be83131106221c40487950faa45740ed447584221c4c72b814d07120cfc29d857f18ee31bc3a9852d03322f9219fce57201e15fc2cd42c9878e1ce43898e911c7a3fa41648369169a2f145c78c6f17ca304c08283970422157415c833d18ee163c06984c708b21a1c6a18f3684871c5c39c8189033a11d43a98b1302da3a447f18fe9077603f47218e4b0716090c19f91c688eb06740b483c7178a2e3c5898397052e3fa45f2838b18261a8419e91c2806f3a447f18fe9006e3fec1f6438b9d220b261b4872302c500860108c3684a33cb408581738e460582010c37d02e611d42928c8104a2197c16480210ea60e2c30a823685930b245a6438ba19a0e2c5a64615855e05b412f83b70e7e027429d825702fe0e0c39845258a4a3202273c49b018a04cc09c803f09f505de15281e1228a05dc1a884e68bfb0c3c58945258a4a094627a8b4d039a094411b4525855e0b245a6802106d2137430a86750bae08dc3a991a50e7e1b2c8708c4e80430b240108b4c85930da4164402198fe158c1c58c13046e46941db873f013a31bc0108be487170abc1f091910dc608dc292838a84a30edc39f82510bfa02742eb829902fd17fe1f98e0285930abc7cf8f83219a213406080bd02660b221c5c2af04be0edc04e853b04ae0e2c3a8452584be14ec6e3875088eb32041be81730cf644a42ff82a906d211d426ec3f50a4911d60b9912918fe158c23a917089a7134c70a447586fa05cc33d9129171e17fc27a8b4d06d2192460983c502d231fc2b1871109ba0674589847505e22f9223ac45910f220844388397067a0ae46d0806b044611d47cc92030c9e387226ec879104221c41b482a909ea2d34700819d067a2c4c5f2908318920424637808109ba3722324c37d039a17fe0b98c7f171e0df45e283c3052e08442ff8b4d08223e7c8668c77016a030405e8c130b121164324875320fe02cc2048681053a12c4901864f08a5192608f833b067a2f9430fc4ab02c917fe5e2817318fe06241be9129171e0e5c14b82110b221d4c2ff824d02d20f0c2b18369033a2c4c30f8fdd17c9187e38882b900d6022c43880810e5a3cb43598c6e8bff0d541f08169078631fc38885c58dc613c476786810afe02ec11985c5056e460a2c8c16904220a5c1e185630e220e5c08f91710cd206744388879162601ac3e682d11fe616445f2452587e63802269c3ef1c4107361aa86e3232a0aa47b681e1228a08142698525017e073400c45ab8dea)) (q (ReplayFast.packedGroup 6 0x10067a88ac28693124c2a290ce853b116480b821d8a06129a0cac01d12f62a14016c3d906ad00ae2a7821c804f14a454f401d80562e5400e802b005a009c0d181951f063e7c05e817d17ba0a745b182ef15bd0a7622c84b30b0602d41e1829704220a7456f8681020e43fc0b240618ebe15dc0304027803a00b4015819501a62fa48f481a306921df4343888b101a009c56f82ef1d224074200808d03b605f44c44027a3d2068c1f585a10ee62b7c177867b004e38ea200cab716c238f42948b5e869304148068ae10e922b6a177c76104be1c5407e853f0865065600e802d0d4600ac0ca42bf818202f486a804908161baa0cac1a315bd00b6535802b8056007401682bf14ba06548d881a315a214a456742bf83720002133c87f03ab2f2423e8b9e805b007401581a3002a2b4a015c01d0056167c1f3802d1f3e43f40d8c0bd022712ac714402d89aa000423381130059040e14b8ac281d30a5c5c840a3896e030437581fb084500ae00e802b0146040c0d18d8701d1040e6c384668147028c7f481a301d306e42c840a387d61d7455881a30d82010c0008a250692190c748865f0102292c7f98aa508fe43dc3e440439fce2892015c3eb0dca100400e81a300560fac2d08773032a0ec40dc80a30a5900ae55881a3080200741f585a1057e1dcc2de8001144a00ac3b0809d21f6040c17786eb2226055406f804300ba0a541cd85590b0a1c4c1e180d30efa1a1c441888b1c5e36946ff8db31b8a363c439880d093e411c13387950fc212741fb81d50f1203a434e81b08b7b02a451244eb8eee1a6a200c01d07d6068c27587590eb610040ca8ab28b57068c58b459b8d36170c58144eb89d606e40ca81a30b2346c4296cb0d0a4314a458544eb834613ac5148207022e2aa42948aa289d7068c15f84eb142e081c08b8a490a52291a275c4d5000213ac08b877d110621cc2988a950a522a4a275c1a30882288226ac01508cd0afe5138207022e2a820cace651892025c0468194837306e40868093827a057a00ec97b0346024c00e89b31fd2261200ec093034625ec15f89870d2e38f44e789c90d0e00744d3845780f60b1200ec7590b0a0a5c108801d016a0fc680682c58a52282215fcfe90f39024e0d1897b012626cc4c28737022e282429489b8812725ec15f89cb03460d840498990857f0f0c0d1897b07d60afc4e689a7130e1d6c14b8211058a273c7cf80b507e2271c08f85310cd20cec43881bb0f9e3d44340827b056a08321f8cf8302663e7c208859f0e3205bc2bc86e907e201f603e855109aa17442eb86d90db50b161088297139a1d6c1628441138d0b162c289cd0eb61a1c00e80b5201a282429486e913910afe4bd83eb06c20b143ce8fbf189239944f0853b219e31240408fbf07020f9c15f8a1313622c0450086ad21c90b164bd82c505e2115a17cc6071d060be222bc1a30eb2264c4c1883313190b163ac858503460fac7df899313060a5c10882c514121df44418873093a1ab4294898f216e262a162c59b2019028e1b086c7071a26643868707058a44d2049c1091892028c049817d02b9106619081da8667126c0628ee709f604cc0fd84bd0c9e206c38440e790520de41a583d90276039c19943b9840a3af406081391f110b968c98e8c849b45cc207907501fa0de46fe824c840b0d8c40f82050c9a461216ac5670e220e7404382e50a6221c443d806b0f060b52073c32b06961bd42d580e7103d0dbe09d815d01fa041c3794351879e210a073c3511cba059419680e686a7059480a870c867f15c434142e58cca021c8908530844b0f4c2c981690e221d0c2938883044a1e52168c12506dd001615980048593371c2e38e8c800b001461b426d82521ec48d04239826a4562078c42101e23ba20f4c65f0f7d00165f28017000a31fa078c45d091e448c2434005855e0aa40f480f1000a0a5411c833d171e2f145558c130422433419f8c80847308e41ca8bc507863bf41c7880918de21fc357877d190108e65c78711072a2f1458983c31dfa08440b3838f101201ac5558c6f05720b5c60941e981e2001414a82af055209b419e85fd081e03e483a837706f215e404f817516461c441ca8b8f169a2f1411c847f155608440b4812b0d66157c825887110ee21ec63b806b105e163426382d10ffa13ac0f48457082e1062136cb23071e08e2126c019017e449a11ccb4d18de06745558537162503c65f28017099e1d4c14a82af055203c47c180b320fe1b3c09286810d9a2e745c78bc51826084441d87f30faa3e72078c01718fe0aa41578395002e133c3a982950e222e3c5a68bc501e205a4108823906a60f842e24239855e2e3c1548bc504222d340b480f10e220e54002824d07e6067415c8aab162601ac29b840f0fc631bc07c86b305c90856342826c83d31c4477882d31bc208e207bc37901ed0036006800902b1069e0d38484800b0acc00240cf85023404365400b8016414a053c2af0cf5007e06b8f9e802f148400b8aab019e39dc35e86b707720284339879b0e72034c317801f20e61bec37e82af014e082c30481e9042a0b2406782af0c1208541dc80a10ce61e6c81c4017819e005c29a80048a43148429680cf155a30ec29ac2b10c31148629680cf0e3e3a94839852100090b0e1588c188373403416186ea832b05f429e853b032e) (ReplayFast.packedGroup 6 0x76429d84f508ce0ecc0c28117018a0f8c11791bf01d63b1414983090436037482d844e841b026c28241e3822a0b8400a886a822b0b3c08a820d003a126c09c836103c617fc30f41e38b42045410682cf003a46c40628ee703c612f2106c2f108f1078e1b0816302ca0aa48a4864f03c6083425582f7017e137c306447985f20b840e8cab50247068c59c411585f20b3c08a81170bb211e4091862306ad048e7df8c49225602b408483610246074483145d99cca14ec1b082cf003a0f8c2ec8e488c4714a44cf4479822a169c7df8fe905c216843b9867b0982108e2368e32822b0b841678981003a108c36381d70229108e17082cf130200741f1900b08450d1e4ca81a313d90b8616783470b7a0b8423c460590fe15de23e80d888f325ec1a3c3a9059e0d1c745801c8847108c5044347868e46c41678e7d06ae0be423c4179874a1c7c1608b4110f219940bc90868a071614202c3cd1f8d0d1e4d182f98312067c0d082f9068e28742818604868f0bc40d0819f15ea0be61c281a1031218ac3168503022e15dc3168117031218ac2818405034218cc31f83470f2e188c5b78c21185a2fbc17c8c288c4718b4202862b0c6618fc3cb8c490102062428181a10c8e188c294811d1845191e2948c328c7f312404081890a0606844f589e31356047608e86068c67045c0d089ed185e1e5c2948c348c5f038c06181fb01c918b60d0819f15ea18ae16783a906b618ac2de8f3112f518ae17883a903120b3c1ad862b0b7a3cc44b3462b833e46c458582cf035639f429483568903067c56144058342062420284810a063fa4302c1170aef00048da44818aee10160cf86dd09022642160c6051681048e08483b302da0b041ee812308090d1e1a381728c4714a45b84615968a14a45a444d1896e10320e8c36109a21b84770868b0d1202240e891250e1118462948b0c8c1f015c7aa428d8d760a32306c45108a63f6c24185d08bb3031c064861e8007083410480030bb104561f190db15fa0452304c64f02c6137c85e42f585ea2b922ffc219017e117c048807e8bf312dc77442e186b60b822f5c00115490a36362828d011202ca227c44f151d179e6ec850b1c550a6e741829a8247107409142eb818a0f8c18482890c460baa2ecc6ed0e150a3636286bb0dde1762033cdeb00ce0a322ecc0892145175e06283e31bd60c24033c2891d0e3a143168066864b03141f1816f054a084c1d8863f014242c4192419580be06522e8c2191dd5066e1f18725200a01b4893819a8b7b0d5c00e8a35033e289408b80268b471edc1a8457d83422a12230c03f10010d66327820c86af08cc2be8461003a2d240cf8a0906ae2a9439f8b0c86af2d240cf83cf02d20ea455283590b7a0d5c5c48c79161a1c447df81091892317c04085a28b8b1eb41a845bd8dba28221abc7531ed20f6c30742338afa118400e823308c600041ac8357033e17140ae82910ba218ac2de45d18dba17161ab819f079e05a4231800106b20ea403d829113223fa40848c490f8202045088a0f135e1c4c2d1c2110ba10d5e231800106b20ea44d1815d0bae0d5c15885c507f61d4c1c083db0b450d5e2eb846300020d644d1815d07520a4455a8b1d0bb20efc1ab45d982ce17642ab8211010e0e8c3028b4f10f61c443c186390ba1175e36e89a28ba314c41d28665047917162e2807a8b470e3455a8b4f16a22d142c284da846715f423085a30ba2067c2f387531ed20f6c11989fd0dba175a119cfbf046618aa2f3c19f0522179c582835902ba27f22f3cfbf033e0d6458b877d11121ed41a8812502c5175e40c8c6682bb0424624808d012e1a7c0ae45d18b4615f44bd80011d12054a2e2c2b10805168e2be801d0b22268c5a0878d06b20acc0b284b70036038c17dc2fb02c5164600e8a34847b21c443c806b0f9a0adc868823c89b7059c22c877d110621cc1c384db1cb51476753851c862305a43be8883110e22243ea87b5062115de0d085768afb00742be8c3103422d222bec01d0afa168c0d085908b8712cc58245bd960a1eec58b4591800216443cb89a28b4700742be81a10afa140c2c8c1a3156915f659c857d000227a43cb85768afb2ce42818577833e2bd2281c01523523efc4c0449d96720a5c58e4461972a297400e8b25033e0bc456943b98a522eba0b9c10902e63122191c01510d9007600e850306462e540dc91b1177e14a45dc402d9f0604cc2cf83e721fa3e7c38c816f0bf21d9c3bc836720f21cd40e084610afa43d200ec02d0646150400e40618b3e05bc030402d805a2fa400e8503064600b424e83b90b461df4441887320f2153e5b18bdd0a622f9a1dcc02d003a140c24e83230b460ee224ed07909390ee60168323003a3a2456f81670a06007483c877d110621cc445868707a21c4c848832301a600b44868b6317ce2f8410883a30bce414440285eb0d3a198415980e7077208145e7860d0c8e18cc369868f1c6e213c7c84503805a29aa10ec883110e405c3c0821c89ab1d248064323805a272a14cc16f0e2a0edc0658e5721fa446c387832302fe0e44851828105310076016801d17a912765f4875517cd102e1ec8506832b10247d190a2805b00740ca840b005a127224fc47d17e512760dc91b1086730c42948c2a88170654205909114120d8472c84238a52280a205c01d13d1))) (q (q (ReplayFast.packedGroup 6 0x280a10ec33d023d00ce0198411058a008601080331f0604cc7cf86eb020e14620cdd17b01b100ce0cd80331405066e019821d03360984131852914120084806900b06ee42cc29e80b5029a42443fa801d0b0a3d643668741110621cc09589bf0b9a27fa131c0210066066c1b983f084c300cc0fa82c48477034c81f82b50ee6385c07bc6871379032e8b980cb0266194c0be40cb87c61b9c0cb80fd0196151407b421d8066087411d909113d908ee01982c4843b066c01980210a52282480681f5029a0dcc00e83eb14262704580917b13bd066e01980210af20b14806900b03ea45ac1bb818506d60292019c21d170a008410e823b03020074351839d033631cc01982610c0e31c2130d1ad0df2316a0cdc19b043a41e4615423b83022ee210ec19b0042060400e81050a5208ec10e8c7b087631e210ec10520f230c20cdc0210336060400e86a3020a0e548e68261043a2e1c5ab8b8316fa2d9c3be86d30b9a0ae419e8061110a098c18d421d8336060400e86a3020a0c246028bb718ae0cf410e811f18d50c260cd8181003a1a8c5dc821d0612302c5ff844118110c2614b8395067a018463a811f18b90986010810504c214a45c442618042066c0c0801d020a14a411d821d04c2304421d8c0e84c30a5c19e917b03b60c8463e423b830204145df421d830200740cd8fe31d2203e404080d9035f084414b8395067a08ec0ed85e910161ab43e590e70c85066e1aa836e8303076424d80c50a76151c09c81330402106c0c08018808b1d9c299402d89d61ddc5684021805a066c4d68021015e168402281a313f61fe44f2808720f2130433d846d1b5d066e0d78411033506be01681af135a008458589fb010e281c4b487f908b2087450286070cca098210ec1af005a2c2c0d1907913c906be01681af0089066e01682c4808b2644016c021008a3e7c20880bd033608740d185a1005a30aa17bc21107920b5210ecb0b033701147cf80bd082200842d0819b034614a40168c30833701142088610808b008402282f70346066c10e8309212231a2184cc21185240340fa80b50b9a2e9210ecc2f212231b20cdc2f703460114010896900a231cc62c83090b4e066c2c0845917721df4343821c8613059c0288bd116de021c1848ba50b9a0d7c05a900f17dd0c261cf849b0c7a04945f782b908fa0dc4441833b0f4a173a17bc045161503ae14b8061867a00da022c02112d2014403081a301d642442c18529008a0bdc184819b20f231e478c84db16b10c268488c5e85ef42445c68c611e3241e463e404587b205bc02880450039086e6cc8bb481d714a461f87130b0a0bdc075900f029a02d461185cd174d03ae028821b02ce03ac1848b7109aa2d52184c7f50b0a059c22387a30f5621fc3a085f30d9a1614389803120fa13147ac40eb97da2db40758ba285ef014410d816703ea308c5b88087088e11643d187a70ffe208426c883c843700740fa8bd280c30184848852c83370f640b7804583b2126c06282ab0a9204e409980df008a0ff2030c061043601840cd427f957a135455f41dd873a2b345788ae5052e0cf477e406183ea14b2010c051004201840b381a303ba433417b89ad139227944eb83a320f20ae45028711219a275c7cf80b50ece219c059829504fe1a048f889b885ef00840ee841105890b8602889ca83bb01840108a03035f068c0b380510a5228240a6909103ea27441a389ab138626d4075c6a10bbd01864c8802180c20084073c7670681008603080eb20f207740b381af05ee31cc1708b8504221a1c010829501cd0b86639909105c2007217bc1dd035e007484882f705f304ec72e42f78b06059c17b83d10a5203d43a1888310e604ac60786a117150bde2948c7a85c32e14603835f18d107760d7909107b207742cf8f9f1f0643f405e817d177213441dc41dd835e2ee483c81af003a42445e481dd045f0d3409d816283bb160c2948bbb173603d4202812a81d7018484883d903ba08bc2cf8f9f1f0643f405e817d16161344075422f835e41e45858b170efa220c439801d02562c520eecad3035f126c06282ab027204cc08ac1fb01bd01860d781a300c2104461581a30a5230c2030c11500c206bc0d181dd1751078e15c85e083bb160c00e8c3f07a21a1c3a1888310e61faa0d7caf5022a06bc80790cd03c506be030811500a20ef400e84a502de066c38c8f9f1f060f9c092813315a60f0c081847f05720cf41fb88090fda0c7436690a30502107a030c11503ba068c03081af029a10ca0d7c583003a059c5d481af20160efc61f8687045e1d0a0d7cc3f1752059c0d7822f91062dcc3508bf2835f127c0d741dd822a0774030cf83082204cc03041dd822a077410dd00f03c702d457a8b17078e064444387d515a6040c343840083bb04540cdcaf5003a473458b8191111620340cd810315a5066e1ca87c707ed06463be8ad2822b126c062819081d714a457d405185c2014408a819b0002282480d811701d5066e80d8117059e16f48d4819b141203ae294897880a3045417c8a35022a0b3c2de82e100a20cdc4354051822a0b8454282cf022a16f424d81e3000242a432081d90a76116c27a82e10b42119c1d9811703ba061402e805f01d61dcc028821b01ba192a10dc05f00ba183c1758e850fed014633d84bd00a238ca075c2cf0b7a) (ReplayFast.packedGroup 6 0x167409e8f730d9a132c28f843501ea161480680b5201607d41df8741110e1e042568687085226da07dc021000600b4504857102de167409e84cb0a3e3dcc13b871d08ba04c207ac02d142102be15c833d06e1000e05780211e5a020471e8003005a11b44fe827d0c4902be07d800303020f646cc867b005a200c2d084c1015e11b46d789fd010e26ba001c0210dd2000c11780f48007000c01689da81eb000c01680fb034627441ef813b068e00842d0835503ca03d411d86bf020506de8a182ed1d6106ce2108571212e06cc27b400386060084028818106ce079400181b71ffa086c21082438c9e08247538450843700b44fa41dd8886180a0dbc021005a06041b383d90006431c2b889f5084218241a484f680071684010818106ce07941ec8d990606140402880f5026605f403685d11c9202042a281b70d723ff415388670df6000a0dbc02101f6156c01687db01f20a9c73f839302f61e8c43f847d14210606016879901f5040e0cb854523ba10844fa40fb805a264207ac6e702020582074c10f085613f2033cf9f017a0f9c2cf90fd00c100b60168f9f017a0f9c2cf90fd004201861b481c0805b019c07a8061005a008404987a905f230045b486c915cd019e033806101ea00b417c8c030d922daa033c06100ce03d401680210e3e1ea417c8aed05ea21c443f877680cf03a431e80f50042024c2d0806703462fca074c0e901eb0084049802d00c203ec081801d0f5206040db8b89079a161462f853110e221fc07a8742836f059c5c68c6105ee2f0a0c0cabf0b362b42081c0fb00421ea410d81a3057d03ee0308103003a060423e888310e6221c3c083cd057200b401087a901f606dc298826116b506de0308711003a0e8401087a9005a21cc07d81670f2a2ecc1088b7e81f703ec582418180c200b401087a9162e319c3648b928207060408183030042024c2d08067187d040e18180610ab200b401087a907d60e6c081801d036e11f4441888b034621cc406872b03ba199456141dd83ba2af20dbc33d03462b1c584811f15ad040e01087a9030216aa049d00d018202f4024809280c30184081802105f2068c60a917517e5040e17c847e81d318f423f4061804200b403080e9036e040c1b79175053a2dc2081c1a300421ea455f861d04fe040a0dbc06101d216140db83cd0042090c0b381a3057e098c35088830e821b3489c8c7922ea30c2131c4d705ae424480584cb0c2e098c5d542d78a2a2e9a15fc3030b4218740338c308487018401087a904860dac8ba8af3053b402c265861704c70ddc277424380c203a40db8021067a090c20c810284871ea410d41038f5205bc568810315a9086e30e8b0c836f00843d48051003a187456e8be322ea068c5e940e98042018407487a902de2c4458c81038b3a402c09e84cb0a3e3d6430b87170ae60ddc0db855080c300b401087a90206097400e821b08fa220c4438781048601840d1826304c22db2131c3d91b322e04130c6870966091e2c0829c80c32b148ba80611575090e01087a902060f2412e801d0572086c23e88830e2645bc0b3839d01d62bd41ec8d991629086e010821b01d3068c61f83d901d1086e3d48b168207040c0c08ad3020611f40d18181110621cc0168ba907b23664123821a8303060415c847d110a1fc436983cd004216041f1849b018a049409c831d063e0cec0e981c104320aa414441818606140402885a1003a06040338adf03462f52081c5010206090c17c8ba0848718f460b41038042040c5e591751c7a2eb40d18ad68207060458b83030b42019c0d18c3e80cf126c09c80c507c60aac1b38e7f00ce038c06f837b066620ac7ea40e99b32320a016c02105ae00b40748c0d02061a8c0108033003a00b40748c7b07a203d42f9888317121a840b38b0c82070084074802d00662efa074c31b096e0982016c103004200cc00e82d701d20e84351802d0486008438f82d717fa0c840d1836717e5090e01086a300660b5c074801d0742040c131802d02ce156423e888310e61a8472d872b0d5a197c1218b78805b14042ac802d110621cc39587290cbe1ab41218afe84c70084351803305ae03a400e83a10206098c0ea8559110621cc72d872b0d5a197c1218bb084c714042ac802d110621cc39587290cbe1ab41218aca8207008416b8c1700420b5c0748103006600741318b9307920ae40b383a10ab21c44108806b10e2396c39586ad0cbe090c62942638d462c5a081c02100662f22030c39500c2068c08141b78c6206da130d00b201a0e0415f40e9804209841318033003a1a8c19b80e9069a1df4441836b02ce0dbc3508c0f21222fd21b7cb8b21222dd21b5caf721222c3a1a6cc7b212230fa074c05116ca03a4641877d1116203477e833d03462baa19bc02100660984131801d0d460cdc60a847d11062c540b386a117210cde1308c82864312dc07881e502c602440be426380662f1a130c02100660074351917504c6098418d80f5177e303461883c9072a0cf463d85f31116068c40681031df90c6e265830084c30084019801d0d4609845fe831b16e62bbc60f816706bd0c6e18d81a315850c6e1ca829700c216aa184c39500c1098601080330d4609845d442638d7e090c21084b70c4e19b421b426183462b4a019c1d9093617fc2a2813902660cfa010c0210066)) (q (ReplayFast.packedGroup 6 0xe001802b033e0222015c003005600bc8378ac28007000c0cf802f005601148378990808b00ac0738103017e0e94015802f20de01148ba836702c6059408080f10c52049400181310b7214c429388710d021eb443f86350efa02d456983d705563b1c07a4131805600bc8378b04820700bc015906f162d03c625b842101e2113402f81fa817f00ac017906f22ea2c52022c003033e00bc015906f15fd000e015802f20de000c096802b01ce0114015802f20de000c0288131156a2d3c5a88167017e2c9410883d105aa2d041598137040a0dec8c0851903a6017427280b50c36126413c40bf80062d44098802f005601441eb82ab01ea0d9c56c8103038207842ff80bf20262ccc16086810a0504de07a834105660d8c21e82052302146402e810f0202056475e85230b8e1702098c02b22ea00be01789af005e04c409b802b09c60eb41b38e891e622dfc5c987bb16b504de017848102630224017c131005e280a098c131026e050c01781870056138c1b382e1025621c443f8a1120f61b342948a090f3e069c32783390a3211c43848fb1202a090a0c3c187005e283a098c02f0261069e8b98e9f012a1e820c3c143005601440ad876d06ce0ebc6cc851b07ae3a5c327816506a608248d18f3882b71db41b383af030e3a447578e430a360f5c8558242828700bc4fa4137805e000c096c1ab134500ee17d8164805f00ac01d83ad1d12000c27183671e6200bc6398b4518b21eec5dc402f807600ac1b38165020e03f401783ad1e62138c0ba800300a214a4096813702861e84238808d104a14f429d851d0205050e0158e8918be1eec5df413780a2000c015803b02ea138c1d683671e6200bc294812d0b0a1c4c0b2810701fa03e4744867b235a2cb430a8b4f16822c94160839d0f4211c4332821107a221c4046847f10fe209415c832f0e8214f429d806b061a147468d412d96a231ec5f48c83179205a4238839d0e2204ac10883cf1e7611fa081c2b3040900ee001878d020600ac028836702ca367c09b812100760acc1ac4103825a067c29640f586ce3cc2017c6dd005700ac0818b72805700bc0d98143020603d401589eb02b6069c4f2810b1b0a378c20b80810fba11ca0d3c00301ea040c0a1802f036627ac332853110f2208443887110aae266c0b485870fba11ba0adc143020606cc01789eb0a6221e4410866500560b140ad89e4805f00ac0d38103028606cc001805116722f5461e8169073a1c44298887108e22fcc1e582b900d608448c08519175205041f6802e834f00ac0c081a6836706cc08189e8836700ac748901d011a079c0158e3d034f040c219414381ea3094081c1a10112068408181318006268a081c1a12302000c0158131026e05041008f2d168a04c40a0802b026e08040a18051000606f4596839702061acc0d9811f0a3200bc07c804d034e2c7a0d9c051000604c45968143067a2cca081c1b30205079e34f9180837b06f407a802b00a2000c09881a1133a079c01cc10b1b0a378c01c808d03db1a7c0af41e796862cac8d78b3f06d210fc0b287c3166106f60d080f5000626740d9c02b080e04c20d3c439027504c601581310303042c28c415b821613246f1413b8782475209ac35504a104c60d0812d80061852081c003169d03ee24184f880b30ddc02c40f581f603d44f440fb81ea000c11f40f581ea000c07d878d06d2040a07ac0030056027c07a4103805645cc20780fd0aaa027c7f385370af2000c028816320ca117c2488fff0c1103ee25b878c81eb14143c640c987a60f3c5d640c785524514317408980062c72037c135058d013624e8b24808b000c0288b2c8057000c015802d83420742015caf50043067c0e8400380060084016802b20f2168426088030cf61d9c211402180060f9c2cf802d004201143058180808b000c0108045021607b4796803900dd01160108003091a00ac01685a1098201340108051008a0ef400180f50192031c02483e70e3205bc0b2901121fe109c212828300320b2c044406f89fa03ec03790a281eb00b44c54045804200b4001802b0b4213044018044809b3e7c001404587ce123435f83f90ebe28241bc80b320fe453427980890812180432885e702b613f2015c0030056008401685a102de1c642cf83e721fa3e0c09980f5099a152c1b38767008a194402690cf222d00ae010802d0006167c1f38103091a00aa081cf2d0196433a07dc06f03f900ae001802d0042040c01580fb096227d4210845504f61bc48c7909a81f700ac0818021005a000c07d90a309620f9c4fa82c9218e429a07dd0a307ce01bc0d989f481574374758402b8156000c015805102060ef40168f8307ce1c640b78329219502ae001802b0812040c02883bd005a000c1f3859f0e3200842d08f830ae205bc09c8133065203d420e83910a960864024817d085613f43789123230e122a015c103005a000c504802100a2168409890a3077a0f9c38c816f05920ad481f8281005604ec78080fb22d6446416680ab06aa04b488b81e708ba069a09dc13b226d00ae1c8802b1f5a445a098c0032146008403780e903d9040e00181f7004103ee0de84c31c12383c2898dd481eb15c42a8845f067d000e016800301ea424450440f581f60084001802d14120db407a87dd0966068c4c640f581f60084001802d1412) (ReplayFast.packedGroup 6 0x1df444187a510e6205c394865f014e292c1af916f14ea0b64169834f02f608c411b40a787560ac433e80a104ae29d410784e88113008451240798002008403c8fe7155d01e609880210dba2aba030c02108cd012e7f38000809302242c8819f143500ae05a8685148e29fc52c81191545007e54381a1146d0006015854100420004552802b00c20eb402482ab01e220a41ad833b003e00840258ab0809300840448a6b00422a5c030802100f22ac4024801f02d2008438983d3155e0e8405380ab14ea292c0f1852a815728ec0348a52814f07cc015407980c200848d2802680c3007c0108152809729ac20a8a74809300ac010804922ea009a024c0210bd500ae00f80210af9007e01582b300560aa400f4023804228d200fc07900460084098802b146a3e7c00f80bd01821a92011c07900421644098802b146a00848d28a85052a168403181870092018405580e7009647343b980a70422199408f80231b12089c33440e7949e29041848a3e81572a6c53e830914e101860308a60805700ac03cc0210002009c552404b80f22aca015c021005602ac51a80210002168427a81d90936151429d81030bae045c8d2918d049e0eb407884a30102039c307805d097a3a1476f82eb0f1e1bf402584f6822f45d401084f500aa2a5c5578ab123be0474525405589ea0152055c02b004228d401084f5093604940988175022e018c5358001008f2a945428ab1015e11fa015c021146a00842c885a1008e0f64081802b234a46341278fa90a0e020407380c1097a3e2402f91750e021144025c417152e2abc2398a4a8057011c2a080210002012c5588aa50042040c512802b152d012e0108a5c808f0084000804b0e323e7c7c1859f07ce02f4060819510d646942ba80630d4a011c320862104a63f5c13d84530155012e0108131234a018c0c38049150a2ac4025806180c2295a0c3c021234a2a1403180011d223f8c04080f9030e296c52481af14e5061e01091a5150a018c5588a5d0097012c1848a748263008443540f59432068c52a40e78182038a03cca4d14ee2a1c1cb80ea80c3000452a8a5f1476204414d85308093000452d8a8114922a9c098865514e60844332829704b100ae34381a70ef90086010819f000600c415883ab06ce0fec1c1802b0142095c32f83bf0c32169407a8e7f00422d3c828887110fe048c2f98b508057000c01882b10b4a0eac73f8021033e2d44018800305620eac73f836707f6169430c80f50042067c091806107fa03e42c183bf0ab61d0c0158883059e01240738b4680c300c400182b10b4a0eac73f8021033e0d9c1fd838100f20ff407c8b51005700c400182b10b4a0eac73f80f50246160c1b383fb077e00842ad8743110600ac024c8730f4a0e9c828817b0cbe02047e2402b800600c415883ab1cfe0184010855b0b4a160c1b383fb077e186407a81230e86221c3c088830f4a2d0c0158b2f048e02d41cf8b4b0092037a091c61b164902660508098806300c40cf80208157152c29f842f2381026625b8421090e17e424786270d7207c2018c031055e000a03cc3b1071900c6001803109ce01e2024c0810132023c055817a806300c403c80031f3e3e0c20880bd018204cc01f80e5030e012400d8c1a80933e0c0be81950b4212f421980490382109c7f2880680f3061c59c4031800600c4050801b030e306a018c02102461ee40c382f9184a30fc03c80211752064401886871106221c3c082471861069e44188870f02091a0c8c7f5175a0f245fb40318b0617cc3a080310efa1b4c5cb418783460082055c0f903d9018625884b301ca02845a040458d0e2ea2020c17d20c900b63378c2680572c9c5a185cd16a5008600185a100420ac401580411d120274189802c808300ac58a800300420eac15883671cfe169479883fb156a2c5c56983810b0e010429c804507563cc456982b1014218ec7e280df09621df432f80b50d0e1e1a022c7bb16090106022838d0a4100b607284bd0562027406f8e89017e0d9c7e281631026015c75e91488057000c29a8021800600ac6c3809d0e7e0c4c1db817f1d6e03e40168bd5004205a46158ba9187a14a41e78c31008204ac43b87e710e20e8438886b305720b9c03581bb041e0abc2f8402180422ce4016c02b000602741db817f01f23adc39f8d87004206840168b4f168a04ac359852910ee2d243f385e9008311c423f402d83422cb2015caf5005a008600182ef15ea000c17780211f3e104406080bd161a14a40308b0a8043008400182ef0b86139c0158583162e2b4c582845903221a1c2e68885110e02d43f88781201e4034253847f161a142c284883a8043000c0548af5000602a40168463000602a4050816f005600841678f9f1f0610441f390cd017a05f40208003015214b2020c10f085603a402080ab036e09020a1c3cb04d904ee2af832e826f0e5409d413180022a52081c45b06f903261e280c881e30eb479840e78a0208ca05fc3ab0585022616785bc808b0b3c1ab402f897206d2010caf5000600ac27380a1004215645698b170efa220c439812b21de2c2c356848715fd008601781a3184a068c61e81a30042000c145800320e639dc2d08df50f7210ca017cb05162a00bc0d08af4805f07440018673014241cc73b86fd15fe0594282816301da028a015c4e70039)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6411a856f005a009c847831700a21d4c81f806102162e945de83091731009e016801d0ade000c3ec8027211e0c5c3a9812b04ce21c2023cb9708fa2eb2016c01d0ade000c11a87d90a02011c02a802d00f2423c3a9903f00c2042c6398309180d01e601680550006009c00e856f046a1f648478753207e066a016c003003a08d40168061021630aa016c01d0ade000c847875300aa14040138047046a1664095887110fe2dcc01685d5183500b6069903f056a1c7c33d802d0cca27b407b8e1080c70ddc85940618ade166443a873b1c810156001801d00a31c6c02940479f0604cc1f38f9f0e3215bc2cc816d219e42b4796807c804f007400185dd141d000e00189a2801f00045a64003937a000c013801d062e01840288003004e007475b83eb056a40fc0858875062e1c7c2808055008e2844079800e808f042c023887480ab19ec23680ad1e7e44ac6dc818b1bae05641aa8164808f0d540234051804e000c028806100aa26f2030c757142101560288a0307fe000a028c001062e282a025c16907421c4415c83752341012672880a4808f01bc09f816080570ab45414027934626f40b4801d00060e844f483ad1f1e1dc41b38071004e284407b800f042213a44ed4027875a01c47c7906f0b1a02a450184c702c60494013806100a9009e0308a008007000c507401f80022f12001c003003a268c1dd8127010238f40b4858d003e1c4c3b58e430cbe1e2c2db84b1140627f4263850c803f3f8c1dd81270e2e0fac0b6801f0ed6392c72183170055007e1dd85c9142100760008a0a801f17944d44003801e007400f8027178e000c007801d003e009c1d6804900e22d3c34380471c8a3052024c00f0ee2007a00ec00f003e283c167876f20de007200fc001001e000c63f83ad003d00f60008c6e803f00044dd89a10eda01c42f289d8801f000c00780a9207e0ad4068899b0e72034c4da80f71b75003e0018021187a2ce47488e3d0ed6390c32f80810e2627944f184c70aba16dc25884ec8007007c00184e31906003c013c76f1fc23cd2001c0010006007c61f85b50091007e013803d003e009a00ec24b0039007e125801e809300044f3403d89c6320a018c0011901009e000800300422a3461f4021800230da00fd06f059e138c007876f003b056c423400f80022832001cc39062e3102000c003034600040108a248003009c2d480310002008400181a1002a003c2c880791455003e01880270042000c0d08051003e16a40188001004e00840078049003a0854552401d8b5200c400085790152027c00e8585004e00840018a59153a291c2ce803c80930074018802100060fac2d4812b0d6621c443b887f0fce1df4044400f8042003c001401f8b5200c400085790152027c025801d0b0a009c010800307d6007c5538a4d0c3a167452f803d85e602d408c401d804e16a401880010042000c0d081a3003a28a451c8aa9009600542078215029a2acc53780f9154629e43f7813a804f16a40188021000606840138a34806325ec010c003034601ec0104003807a028c00185a901aa009c018403d8006297406a80030146018c2d48027007a2a940a680ab02ea01240b3877d110629d43508a4a807b028c01e80d505623c9a06ac0030e4e018a055c01d00062ac2051c00312f5018e0018a25000600f4031897a807b2a14001c03d00f6028c2d48775000500862d480211321028e2d48021025901ee2d480031d6e008450185a90006008422b40798c3a29a203ac47d1829014651a80318c3a2a92011c33d0275007601187190b5200c4028807502de167c1f3801d1f063e7c40784f502e239ac036807b02aa0d8414681ce80eb00c403c85a90b4203d40108323000100c6011803100ea13d400e40758b5200c4010802300ea068451540758b5200c4010802300f2298a018c02300f216a403a80310146000c4b740a3804600741f3859f00f60edc3558a0904ea14a45334031804601e40184075930e068c4e14031938606844cb4023804601e443580790b5200c4011879d00f200f62d4803113d1008e2d480ab0042000404f840f009602a4011859f03b23e0c0138f9f049203b401e8aa50dc2035416480a321ba01d2011c0e7034216a401180ab81ea02ac4bd40f5847e039e2d480e7004201e454240e780f227a2055c3e70b3e0b3c38c85a900061aac14c40a796160e24582404b8b52012a044c5a9004e000407a8a5b081e053407c85e914a501e63b3832b12f6366c03c85a9000625ec01382911549018e2d4806280f31d9c1ed87930b52000c3a340639d120002030c1690b4501562f289d4808f02ec4df402b87d21492013c021004e00745358001064a0142013c001004200ac02386af004d011e01584f500c200ac1f3859f0e3214040008021150a14a454f85712222188422e8767214900ae02a80010a523a2428080210056011c24d402b80aa0004294907506ee02a474485810a0200840158193008f04940ba8a9f00c6011a02ac06100f20e8438f87110b020004010808902ce14a4053849b024a03141f18a8515622a7c155805514ea0ae41e6847d0da60c7c44181d3095e1e5202ac055055607642a3853b093617fc35a8829028a05241bd81fb08560a7c7478492814f01e4030808901a6059c1d085590e220b3c0008021150a2ac452e868707a2) (ReplayFast.packedGroup 6 0x14e1c48bde809b006402a804d02ce0e5c6418be90e2206745a882f9068a17ec8e68c171792319c15c82970422021c332808a809b006402a804d18f22f843ab819d16920be41a285fb181a2efc10e8c5e809b06742c58713072e01341a28b4f165a1d5c029805d00b5014e5a7856702ce087c5a082c11e32116443d8b450ffa15a42628052809b06740b3804d169e2f9c5e3835f05f23052026c3c70e26059c1cb821f0eae017c03685fb164a01343be8883111621cc8b7880d1cb60b4c1fb406d8eae01b45928bb305f201a45cf406d8eae0f1c0b3821f052e08440bc82d500d9017e59682f90bf62f3c02bc06917b9015658b8b0d00ae2ad417c805480af2b7c58a875701e600d4569847f00ae017625c80c680af2c543ab803508fe03cc56981690b161c4c58284590ac614c443887ad10fe1ffc83d85110c6a02d439e40198032015c5c4819d169200fe1a282dd05f21464157918106d200fc0998121038e443c8b040578032015c2fd805f097218ea02bc01900ba015a031c6bf0456453202fc19d163901763b585b7097617740ce8b3c80af006402b805d1726320c5f4805f0ea616dc25d8c5280bf0be460b82b9067a44ec639803f85ba1464157918101da043c01f865680bb0d1417c81670b16017402f87530eae423c8e88c65178e30542a9847518e1017e1a282f9239a01b4027806300be2f1a027c2f9009e2daa036c2f9009e300a031c5670b161c4c1a282f9239a16640b3805f173e075419e82b9015e220c4438459227604943f0878117723c44287867f016a12c4254405f85ba1464157918101da00fc06f80e5016a12c43c8405d8b160d142cc816717ce2f745e78b950ace1a1c22c807717b2174c5ef40578032015c02cc19d16a1015e00c805900ae1d5c8f3405780ae067458e817700b5016602c87530eae16dc5a78c65178e12c42b2852e80b3479c02b819d163a016402dc04f166501661aa819d164a1df444188731cb61ab43c6864f090a0abc8c0832d0415015e0ce8b2c8033006458682f90bba015658b8adf162a11fc3ab804f815e0126092918080332c3455a80190ed600a62db84bb15fd006600c8adf162a0e5425c85b70ea62c5c5618035014211fc0a883550cbe19c4335804f00522b4c15283dd047218ba014c6870a4e157c585809915fd006656f8049162a2c1400c8757162d00662b18169162e2b0c01a847f06aa015403781e5054a084c2aa80ab007e00a400c40558e222c2c053830480932c1458a8ad3162e1d5c58b85630e2216340b484590efa220c44388890fc21e043da804880a7159c04385310cca116443c887b10421e0c23b85bb02f501262c583510d0e02ec0e1401380b6000c504801d0b2a15bc2d98753062e004434689cb0092004c02985d509fe122450880d9067a0ae44d18a03071e04ec2af8295207e089407c868110ea01647204049803a15bc0018a091eb612c418b801100ae272c02d87110b2a16cc3a9868d00aa12fc0248471091227f44ed89a314061164312833d057205a4359887d071e2014111882280b7283c02bc003141215ec225801c80a7000c50485950af216cc806813d201607d48b5837700a6049a009c10b002501560018a09201a018c8054053814a016c71c8ff0809300440018a0902da3d5c0c18f2d1b0a109c1bf847b050d004e8b9815f1ee2025434f40118006282438a80a9003a15bc7ad80530022004c2ca85b30f8a12fa001c2f10005008e438854e8007272c00e80031f86007418b8049004608b42db854500aa3f8424b805718362844507875700bd015e2b7810b01f63cb202ac181003a0124011805513d215bc8478317142201fc02e4055908e000c2808e3d06d2015a011c01d00460154796856f0216176c3ed84fd0a8a120c2d84055803a008c3b5875300920c5c508805500bf000c065805c80ab007418b80490ea61dac02a8a1080470da4011405d81a202242bb4023803a1dac3a980490a02008c02e865d00da028c02a80d100be03e4056405f80be21d2056c9d3067a04ec501405580aa30f2036c10b1e5a017e895887502c202b40ac405d803a000c02485010302015e28c864f020e03f40b1805702b201b419a405780ba017c3fd40558fbe18144384023803a014c0b1805d00ae049475b80550ade0edc72080f90006084c3b5875300920c5c15082890c1e0efc34080cd02ea008c2c58743110a1fc48ab80d881a3277401a89a48047284c23f802318e5033600e8eb70ed61d4c18b8c3f0b161d0c44188730fbe307202ac01d00a6058c001805d05424522024c049003a015424b856f04c901fe3ab8a0e80ab007402483550006211c02a835503c243c432783528093060400e80030a0201fc8b980a906aa15bc0b691451ca2012400c812708be0de406a4089910621cc0958a0280ff007403f87d90f1901fe00e835500060154044812706f20342014c3dd00fe0a2414786590051022600e856f00060d5402a87bd0fb2140489580cd011103561ee81e106621bd43538209096a053a068c35507ba07848788f47066217bc0ee40ab87ba07ac4468dfc8093451402440a3803a0c5c508408986aa0f740f0864f05263e8c3fd407da342451c18c407b80022e3a03cc5e5179d000e00e8fef0006272a02ace5100a501460008c7e805b43e4394402780022f92001c003003a)) (q (ReplayFast.packedGroup 6 0x220c4d788731cb61ab40b5402b80be00ac011405f8022268c0a689db003a004c4f4833d0572017c501813b227625ec07c899103ea018202fc01d0022268c2cc83430cfe132c4bd8f59027a0c6c37785bf088a1a62015c01d1fde25ea009c97b0022268c00e83d9002619dc01140138022268c02f899107b200743b88fbb08d2423c1d58a030ad626bc78c89fc802300744bd80110026264400181ef1411004e4bd801d002202940158013141e029c2b5856913fa280c78c86d1135d004e0098a0912f6007400883af015615344de40ab802200746d18a1112f63f2c05540a78056004c504897b003a00441b38e3f1422029c1d5863700e226f4055c5e513b5029e4bd801d002238fc50880a715060a544d785f500cd029e00e897b00222a0c1b3802b0026282436686d30e16276c1ea807106f207e4198402b80221dc400e4013803a00442ca8fa7002200744bd818f141e02942b48a030ad627f478c802b135d00460c48f0513d225ec05282cf0022004c4d740a58046062400e80a512f63fbc78240a592f60d6c0b1801d0ee20ea44bd8f6900e21da41eb89db142226f405285e5141102964bd835b02ca00743b8897b1ed20f5c0a083b5141e3fbc4c88567074e26f4092818901f212ac052817b0b8a1e8a052c01d0ee2112429f8f6907ae0e0c0409206807f3e7c05e86d708220434083803e8147031427d8ee703f612f200cc7a9012609ac00c40a185ba0c5c7cf81b10031026644187a51112059c2b087fd05d205ea04bc765068501f625d85ed0b6e14f430b404f81322c74027807b0fb2292a027c07b009e16dc04b89ae809f2dac04c8b1d171201ec3a987650ee21dac5c98b731722162c23e839b11061e94439804f1586059c8288567149626bc00d85fb23622dfc5c284c7070e119403e404f8ea601ec3b28b930ee22dcc5258fef009e008a04cc099158602840ce8b72814301ec18a89ae813301ec2b78b890b1a05a471f8b930e26292c0018fef00460c545b980990ea61dac01a8b9101b20d5409a8b85098e157c095887110fe1ffc3be845916b609345bf409980f62e2400185b7012f12ec5bc4095862a2dca046c0f9027502262b3847d005a220c35687a50c720bfa03fc5c7223901f63bf817a80cf0a9c15989bc80bf017c11a8067040e00140444067846a007202fc235003a0eb403e805f00ce061429d910d01b620a203ec07d011a3e2408d80c107da01fa046c07d011a025c0be807e81130d94205407f9d12016a03ec3d9075a05fc0c2853b221a065c05e81c9020e1902033c235075a1ad402f817f030a14ec88680bd035a0014072405f875a025c04686b105c50176007804d004f06740104023804e01745f3856d00461a54596405d94d6272c0138023165a166402f8bdf00ba0d0a02fc02700462cb42cc806715be017c11640678abe019c5ea839b004e008c59687d9179e0d145ca83c90e22059c0ba801b082240345f480b50bf6163c3ab868717ba1df422c88830dfe1e9443987e108d6052c72d4067862a009a011c02315be06745ea8067004d0006000915e800b000400240178002005a03cc001225101de000895680df000463b406d80022aaa031c00118c5015e0008c1280a70004627402380022f942b7802317c216542d9877100ad008e0008be500460c5c5f4402394d6000c02f806f071629ac001805f00de04d40368bd500c62d8c0b48be700461d5c0798b9480472f9c3ab871300062f7c2af835500a60934011406f800201b45ea8be500c62d8c5e7806f07762f9c3ab806917ba125c5ec406f8da604a43898a6b000616340b4818320ea2f7c5ee855d098e11643f080770f5e20c4874863480db00045f28a6b00063e3c1d684a317d201c403c8b9480cf0c544e5406380022f9453d89ca80af015c535405f80022f9402f8b2d0ee2015a02fc00117ca15bc2f68bd880bb272c02e87a920de015c596405d80022f942b4805d165a17b418d831500362f5202ec00117ca1dc456f819d17a9015e0008be50eca2fa43b58be70ea615bc4e5825f00ba2d8c09a80390a6e2f3c02b8be080bb00045f2876b17ce2f7c2af856f0e221d945f48bd502d21d4c12f8b6301e62e5402e85950b5a2f8402988710a9e45c404f81e880a721fc029847d17ba2f3c1aa824c80bb00045f285b109762f6202dc00106f901666288c1b0eae314a02ac56d0ed616ba01fc001003630da014c1290f5a1fb403e401b8002006400b8c7f000200642fe8001005200645898c7700022f9400090cd18260cf415c801b18c600fc2c48167098e184c3c284e0803700047c181330b3e0f9c87e800503f6006c627403f80ce31ba014c0010032005c63f8001073600a400c8017007e2c4c63b8be5099e320463785670d6600b417c8c128053000400c801718fe000400c8005005100fe00080190bf900a602680290ace14640878101230200fc09c86eb022901360008b12807f00041cc80170a32460407c8101021e1bac0be80df0102023c0bd87ab10fa3204000875722524142014c001061d006600c803f0eca16dc25d8029167900fe3b28e3f0a862a3416d8719068a0f9c7c1907f0166429409986a90cb60e4401f83bc8053067400c87650051006600c804d0ada1dac2ee85b70b6612e425d85450afe018c57f80590b6e12e4389819d16922d045a281991659) (ReplayFast.packedGroup 6 0x1240378031003a015c032807b01120f64034c5e5001d019600e805700620124037847d110e1f5444188730f4a0004008858b079a1c4c10883a500d200ac744804d02ce159c8288e5b0f2a1a8433186610d5a0adc15e82bb00460ea417e80f9022205ec01e8083046202142638065070e09bc25082708003004400b8031009201bc2c5801d00ae1b4c1e687130042133c1cd8df71106221c44587d5101a023c00f809300f603ac108829700d2076c011802b1f7e01340b3879500024572049c08f002e133c3b98021055e034c00083ef1c2d023e018804900de005c26780210126023c273805c811f005c2678031009201bc2c5801d00ae1b4c0108df7110621cc0088093009a414403c819d001e126c04781390266028a049c58b003a015c3698df7110621cc008831300f602940348023002a00aa024c01d00ae00c41e687130126007c0018017002207d400781690b2601240108773099e0e6c04b815d0626008c002807b05720cf470380a510e221dc43f806b0fce37dc8a08220814b0044298812b005614dc01e409783ea0172024c0310126007c00181f5001e164c00e8057079a39f403380f11e623b8c04c837b012e21c43d6887f0e861a0424a80b50091025e008804d0ace008c00b88171cb604ac03c86ad007a17fc07480b08127024c05a900d0176003a049c25d01260a5400180990002025a04cc0170ea6219c26740978126000c00b825d0062034c3be88890f6a02640079091012d02660188049809218d204bc0210ee60fba049c093012e4244007800301321d4c1a040998062164c12e801d00ae3d7c3bd8887111201ec3ea87b5055e09cc31a80d30616380a04bc09304ba00c401080970ee6133c00180d30b1e046470b82af00f5025e00b800281270974000401d80da025c00e87530006005c0088093004600142018021099e02941f983f50dc613c409a8157007a097c35982e51c0a00b404c80ce8127000c04b86d502e60c1c02e401d803a000c04b8173060e003c02e80930daa06a433e8767003e0a5403d882d0061007601180030022001438880a7026a00f42af812b10e202ac17780a908e2003c00e806f02d20e22055c011026a00f409588710f9e21fc3d685e300420e84388809700f602ac1f090cd001e05a41e281cd003e0a5c10880bb06a20b4403540ab8bc6008400b809700621dcc3be801f049a01e433d802c814f008c001801107421c440028097009a059c2b380a50cfa1694049807b0062007c069800107a21df444187a510e645bc8288e5b05b20b4c0bd82311c050296010801b029a017204cc24d00f1025e1aa806c80fb01f401d80e28127024c1a591e481270d2c0f0809305561bd41054093869e0f74798837903c20cc2047c5ff018a126c106817c81130abc740407d89760392022c045187d01c644f815080c72ea459c8c31187e17945f9406186a22b4a02fc0c9031900e629f8644806f15ac89789f0806b0044388801700563124084873f010201e403d82110a620e9411e402d89ba134a015c05b003b018c01a80231fde00ac001812f05ba007463381b11f3d0076031803500463fbc00e803918ca00ac612875700be2c142b38003025e0d145d98c03073206e462f802d006e1ab414a829706ba075c5bf816302fa023c361405f80c600d40118fef003a00e463287110056000c09782dd18062c14612839907e646c40dc91810a32316462f80ed01f2043425584c70dd6092472f8c670706162c04c847c8073018c01a83b5004500d6001805f006a2d0401c80630fb2300c19e82b90126041403e8c59160a0c042ee853d18ca051c89d40398006018c62f803516821f64601805f072a0fac167801b068a29ec122831717662dfc3a980eb18cd00d602f83eb00c606240b483c5025e000c53d8b7f0072317c2c6831718ce1c4c0308c650eae00d40798c03176604d41ee835518b2157c09588710f5a21fc0778df70e86128436681a5047246541bc8201024d0186031876b0b6e12ec621403980be0fac0c4812f00c615bc2ca85b300721dac632403980c6017c1f58189025e15bc2ca85b30ea6000c0308c03067a00e462c877f02750186031805f00060fac0c4812f0ade3d6c25d84fe80bf018c6128051862a000a015c003062a018a00ec2cf00c61f645a0812f014a1da473e83a9035201c405f8c6717660a543a9882d16fd004e7f7801500b5004600b80508007000c507801d0ed600740018a0f0ada004484789a28007007400989e900061d5c50891eb003a000c3a985b7003a00444d1801313d2000c3ab8a110ea60c5c4c8816713fa145c50485990686280c2638f9f016a0f9c3a786810962162422c838703bd000e00e801113461664015897b0fb2017c1b4800314221d941f38e3f1f3e1d343a785b70ad61b7c14284bf0c9e1fec87e8eaa8007004c4f48003132225ec1b4802b1412017c50184c7003a00444d187d913b6159c0b3839b0e3e162c016847d0d66220c0118873070e414403089fd08da11940e2808880c3007400889a30b3217544fa405f92f60da40b1801313d225ec00e801113461f644ed802b1412166404b8a1108fa22143f8812522ae46c4011400380562824001897a8057017c015899080bf017c011801d0022268c28b8a11002627a44bd8361201607d48068381137a02d42c7877d0232))) (q (q (ReplayFast.packedGroup 5 0x27c00084b901c90136542819d146a012e02d80498bf60002020cab1000247ac02d403f86d2016a01ec2a301c500ee000856f0b32037406d82f2806f193c01340358b2e27c2019c071097200da00dc3eb003500c61b490f0805b47340c84029876a0002004c0090819009e25d816302ca006422a8fb109bd00962db8000804715ac00040218976004200fc03b01c9007622a80108033114c008c01100a2014a008c0111835005e18a8000802b15ac3a9908e80232a3c3c689f500020fac0088c530a2e0282008c78d13ea00041f5859913e20064623802b0aba1774628839b05ba07645d8873900221df444188730a621cac0958b790a32197c01182af01fe0ec4230401187d60162007c5b1000100362ca8000800f0d140004005897601f2000c06d06d2001c00180010552007a000c01d00ae003401083c10006004400382af00f60e943888005002e0a540008077042200a40078169004e013408483b3002a312401a80790cf6020406b83f31b96022c6de8da1057602e405b8024805300fc28c4027804e00360038003000a0e1400040078006001c0118001003a00341f384f50b3e3e0c7cf90af017a072c020400d8062017400382f10045001e018802100220e6c388801d00ae0f0400082b9067a00cc02680070ea600b403d80a510e221dc43e87e7101a04dc0ed801f07ca13d4007816900d6083c11080290d5a1acc0378f570079001e0188033009a008400e8057067a00040038e07005a01ec14b801f001a13d4007400d8062008400e8057067a00cc0268007005a01ec6a58e07001a0002016c011003a015c04e91a5076e05fc046803c801b007402b833d057200441cd871107820a5c052801f10e20f947fc806b00de083c0144007806200841fa801d00ae0004018802100660134024800f002e001c7fc806f02520c4c03d833d059e00446e9800d009600b439080791c0a027c7fe8daa809700c4019804d0042007402b833d059e004400b867b0b9614dc01e917f0d663812003c00100620084019804d0092003c00f8169003a015c19e82b9059e00441e080bb00ca001c037804b02860fd41348e0280cb007c0088017003a015c1e0868100ca01ec04e91a5076e085c06786df0e0901961cd8711052e4412024c01705de13d435180b3059201e426e403380420b3c00081750036104402e40318b4a00060018031009201bc00e8057000200cc3a9809900ce00141938068806700040088017009201bc00e805700620f34389847d11061e944398065003e39f40788ee3004614e4026807b057204ac0b3856720a2396c01e879500f200cc114800f02f60b7c20a40658002) (ReplayFast.packedGroup 4 0xabc005402f800215ac25c8f5b000e0abc017800b837e0384018800b0066193c014845300fe20da018c001097203842ff80c3022500be00084b90b6e1d4c4f8857f006a020401782af0082001c1548e290246095407c8ab516a24424013402f800e005c59c402b9c520d744fb84aa80372fc461a8b3716e20c445d34009800200442b584b9055e00e400d8f5b0012053c32780191bd600c200dc001097200d42b58f5b000e005c017801b00560aa41018163024a00dc12d8062806f005c0008035008a12e42db875313e215fc00382af052a038405a803700be1ed44448f5f187d00de5908b1b0ef62cea015c0010ad612e47ad801900e64602013c17b033a15845a24011807e016c00080370021001e02480070002005c157802b0aca009c00a85dd0a320da474c91b901f2013c043817b0f461eac43f887d004216dc44087530a6231e403a8c82804300840004027800201243ec805a800f0abc0038ac3007600042b78f5b009d001e00880010976166400380170c9e16dc2fd8f4f00aa1d4c0158ad315ea2c5408f833b004e2892020c399072e2b0a00ac04100b6012c0268a850826005451a819d0086000a026c01712f50056000805b002a012e0018001062a016c0268a250152292c0258a3500a22a1407982a914b9014602d804d144a)) (q (ReplayFast.packedGroup 3 0x1c007800d007900060028000802315a4000400b800e038a004c0e5000f005400080110012004c00084b913e2001c348800b0122026c8d8802b0032193c2184007800212e401a85b72362002c855801d0bee0abc37d81ff0cbe035c040802f0ea615ac7ad801706c200a40b191bd21863a340fc812504b60a4c0038883111221cc3da8061033a414461e4007802e058c0928007055e009c3d68351207a006a013c017005a059407c8163024a001c15787a30f92009c05d83510fae000400b82af052a00c4561819d0129009e00d8041004e2b4a00dd1a7008e006a018cf511fe60112005c001097246c42b58f5b000e) (q (ReplayFast.packedGroup 1 0x84004800d000a006401280070e02007c00a400d8022008c216400b8042009400a800d0042001c0058701003d0036010801c8017008400540058042) (ReplayFast.packedGroup 0 0x600541b480070002008400380e30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28923 : (runProg 6 (evenMask 217) (s28923,get4 s28923 0) p28923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h36 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),(R Z4875 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1656 u80 80),Z5674,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2554 113),Z7638,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1187,(R Z5006 u12 12),Z1187,Z1187⟩,⟨Z1962,(R (R Z5865 u56 56) u120 120),Z1962,Z1962⟩,Z2787⟩,⟨⟨Z489,(R (R Z4407 u56 56) u120 120),Z489,Z489⟩,⟨Z1359,Z5158,Z1359,Z1359⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z719 u80 80),(R Z4751 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3335⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z1096,(R Z4912 u12 12),Z1096,Z1096⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z7726,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,(R (R Z4011 u8 8) u36 36),Z289,Z289⟩,⟨(R u84 Z1228 84),(R Z5040 u12 12),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1993 39),(R Z6016 u68 68),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z510,(R Z4515 u36 36),Z510,Z510⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z6440,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3169⟩,⟨⟨(R u16 Z787 16),(R Z4779 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1507 29),Z5531,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z6834 u68 68),Z2435,Z2435⟩,Z3430⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3739,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1128,(R Z4955 u12 12),Z1128,Z1128⟩,⟨Z1815,Z5752,Z1815,Z1815⟩,(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨⟨Z331,(R Z4086 u12 12),Z331,Z331⟩,⟨(R u93 Z1281 93),Z5097,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6148,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z2985 124)⟩,⟨⟨Z547,Z4595,Z547,Z547⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5281 u56 56) u120 120),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6516,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨(R Z906 u20 20),(R Z4825 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),Z5575,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),Z7165,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,(R Z4978 u12 12),Z1153,Z1153⟩,⟨(R Z1920 u103 103),Z5806,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2743⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4219,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1327,Z5126,Z1327,Z1327⟩,⟨(R u44 Z2147 44),Z6252,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4715 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5437,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),Z6588,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3293⟩,⟨⟨(R u84 Z967 84),(R (R Z4849 u8 8) u36 36),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z7501,Z2522,Z2522⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5691,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z7652,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1195,(R (R Z5012 u12 12) u36 36),Z1195,Z1195⟩,⟨Z1969,(R Z5960 u68 68),Z1969,Z1969⟩,Z2828⟩,⟨⟨Z497,(R Z4430 u36 36),Z497,Z497⟩,⟨Z1365,Z5164,Z1365,Z1365⟩,⟨(R u44 Z2197 44),Z6392,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z724,(R Z4757 u8 8),Z724,Z724⟩,⟨(R u93 Z1495 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6685,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z4920 u12 12),Z1105,Z1105⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7761,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,(R Z4027 u8 8),Z293,Z293⟩,⟨(R u84 Z1233 84),(R Z5046 u12 12),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 Z1999 39),Z6036,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨Z1402,Z5234,Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z6456,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3181⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4801 u8 8),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6951,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R Z4960 u12 12),Z1135,Z1135⟩,⟨Z1850,(R (R (R Z5775 u36 36) u56 56) u120 120),Z1850,Z1850⟩,(R u84 Z2664 84)⟩,⟨⟨Z343,(R (R (R Z4107 u12 12) u56 56) u120 120),Z343,Z343⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),Z6184,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2991⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨(R u124 Z1443 124),(R (R Z5299 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3258⟩,⟨⟨(R u84 Z922 84),(R Z4831 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z7233,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3527⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3857,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1161,(R Z4985 u12 12),Z1161,Z1161⟩,⟨Z1937,(R (R Z5839 u56 56) u120 120),Z1937,Z1937⟩,Z2769⟩,⟨⟨(R u1 Z426 1),(R (R Z4239 u56 56) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1336,(R (R Z5134 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2156,Z6276,Z2156,Z2156⟩,(R u124 Z3035 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4734 u8 8) u12 12),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5448,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2356 109),Z6600,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1604,(R (R Z5649 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z7531,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7678,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z277,(R (R Z3975 u8 8) u12 12),Z277,Z277⟩,⟨Z1199,(R (R Z5019 u12 12) u36 36),Z1199,Z1199⟩,⟨Z1974,(R Z5980 u68 68),Z1974,Z1974⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z501,(R (R Z4455 u56 56) u120 120),Z501,Z501⟩,⟨Z1374,Z5182,Z1374,Z1374⟩,⟨Z2205,Z6408,Z2205,Z2205⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z768,(R (R (R Z4764 u8 8) u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1499 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6700,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z4927 u12 12) u36 36),Z1111,Z1111⟩,⟨Z1762,(R (R Z5739 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z7810,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,(R Z4054 u12 12),Z298,Z298⟩,⟨Z1241,(R (R (R Z5053 u12 12) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,Z2956⟩,⟨⟨(R Z537 u12 12),Z4551,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6476,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3206⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),(R (R (R Z5547 u36 36) u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7029,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R Z4966 u12 12),Z1142,Z1142⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z5784 u36 36) u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z350 u103 103),Z4142,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1309,Z5109,Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z6204,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3017⟩,⟨⟨Z560,(R (R Z4678 u56 56) u120 120),Z560,Z560⟩,⟨(R u84 Z1447 84),(R (R Z5309 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨Z934,(R Z4838 u8 8),Z934,Z934⟩,⟨(R u29 Z1568 29),Z5601,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z7323,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,(R Z4993 u12 12),Z1170,Z1170⟩,⟨Z1946,(R (R Z5848 u56 56) u120 120),Z1946,Z1946⟩,Z2779⟩,⟨⟨(R u65 Z441 65),Z4343,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨Z2179,Z6292,Z2179,Z2179⟩,(R u124 Z3080 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4739 u8 8) u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4861 u8 8) u36 36),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1624,Z5657,Z1624,Z1624⟩,⟨(R u49 Z2530 49),Z7543,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z4907 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1733 u36 36),(R Z5712 u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2587 49),Z7701,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,(R Z3999 u8 8),Z285,Z285⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5027 u12 12),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1984 39),(R Z5996 u68 68),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2893⟩,⟨⟨Z506,(R Z4476 u36 36),Z506,Z506⟩,⟨Z1381,Z5192,Z1381,Z1381⟩,⟨Z2232,Z6428,Z2232,Z2232⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z774 u80 80),(R Z4772 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),Z5525,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),(R Z6766 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1117,(R Z4936 u12 12),Z1117,Z1117⟩,⟨Z1800,Z5745,Z1800,Z1800⟩,⟨Z2628,Z7844,Z2628,Z2628⟩⟩,⟨⟨Z317,(R Z4067 u12 12),Z317,Z317⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,Z6116,Z2071,Z2071⟩,(R u124 Z2975 124)⟩,⟨⟨Z543,(R (R (R Z4574 u36 36) u56 56) u120 120),Z543,Z543⟩,⟨Z1412,(R (R Z5264 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6492,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7113,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R Z4972 u12 12),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5798 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z383,Z4187,Z383,Z383⟩,⟨Z1317,(R Z5117 u36 36),Z1317,Z1317⟩,⟨(R u44 Z2138 44),Z6228,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3026 124)⟩,⟨⟨Z564,(R (R Z4694 u56 56) u120 120),Z564,Z564⟩,⟨Z1451,Z5425,Z1451,Z1451⟩,⟨(R u45 Z2332 45),Z6564,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3274⟩,⟨⟨(R Z957 u20 20),(R Z4844 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1582 93),(R (R (R Z5613 u36 36) u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z7376,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R Z5001 u12 12),Z1174,Z1174⟩,⟨Z1950,(R (R Z5858 u56 56) u120 120),Z1950,Z1950⟩,(R Z2783 u120 120)⟩,⟨⟨Z459,Z4367,Z459,Z459⟩,⟨Z1354,Z5147,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6364,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u16 Z683 16),(R (R Z4744 u8 8) u12 12),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6668,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3320⟩,⟨⟨(R u84 Z1022 84),(R (R Z4867 u8 8) u36 36),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1650,(R Z5666 u36 36),Z1650,Z1650⟩,⟨(R u113 Z2550 113),Z7563,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1033 84),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1657 u80 80),(R (R Z5676 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2555 113),Z7639,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3882,Z255,Z255⟩,⟨Z1190,(R Z5007 u12 12),Z1190,Z1190⟩,⟨Z1963,(R (R Z5871 u56 56) u120 120),Z1963,Z1963⟩,(R u39 Z2801 39)⟩,⟨⟨Z491,(R (R Z4408 u56 56) u120 120),Z491,Z491⟩,⟨Z1360,Z5159,Z1360,Z1360⟩,⟨(R u44 Z2191 44),Z6380,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z720 u80 80),(R Z4753 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6682,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,(R Z4916 u12 12),Z1098,Z1098⟩,⟨Z1751,Z5719,Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z7728,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,(R (R Z4012 u8 8) u36 36),Z290,Z290⟩,⟨Z1229,(R Z5041 u12 12),Z1229,Z1229⟩,⟨(R u39 Z1994 39),(R Z6020 u68 68),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z511,(R Z4516 u36 36),Z511,Z511⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨(R Z2239 u108 108),Z6444,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3175⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z5533,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6876 u68 68),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1131,(R (R Z4956 u12 12) u36 36),Z1131,Z1131⟩,⟨(R Z1817 u103 103),(R (R (R Z5757 u36 36) u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,⟨⟨Z332,(R Z4095 u12 12),Z332,Z332⟩,⟨(R u93 Z1286 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6156,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z548,Z4599,Z548,Z548⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5283,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6517,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩,⟨⟨(R Z907 u20 20),(R Z4827 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),Z5576,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z7167,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3850,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1154,(R Z4980 u12 12),Z1154,Z1154⟩,⟨Z1924,(R (R Z5807 u56 56) u120 120),Z1924,Z1924⟩,Z2752⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4227,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1329,(R Z5128 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2150 44),Z6256,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4718 u56 56) u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1456 84),(R (R Z5439 u56 56) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2337 45),Z6592,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨(R u84 Z968 84),(R Z4850 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),Z5641,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7504,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R (R Z4894 u8 8) u56 56) u120 120),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z7662,Z2574,Z2574⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1196,(R (R Z5015 u12 12) u36 36),Z1196,Z1196⟩,⟨Z1971,(R Z5964 u68 68),Z1971,Z1971⟩,Z2831⟩,⟨⟨Z498,Z4447,Z498,Z498⟩,⟨Z1368,(R (R Z5174 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z6396,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u16 Z729 16),(R (R Z4758 u8 8) u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1496 93),Z5497,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6688,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z4924 u12 12),Z1106,Z1106⟩,⟨Z1756,(R (R Z5734 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z7775,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,(R (R (R Z4034 u8 8) u56 56) u120 120),Z294,Z294⟩,⟨Z1235,(R (R (R Z5047 u12 12) u56 56) u120 120),Z1235,Z1235⟩,⟨(R u39 Z2001 39),Z6052,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2942⟩,⟨⟨(R Z533 u12 12),(R (R Z4538 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1403,Z5238,Z1403,Z1403⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6460,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3182⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4802 u8 8),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1528 93),Z5540,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2455 16),Z6971,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,(R (R (R Z4962 u12 12) u56 56) u120 120),Z1137,Z1137⟩,⟨Z1856,(R Z5777 u36 36),Z1856,Z1856⟩,(R u124 Z2668 124)⟩,⟨⟨Z347,(R Z4118 u12 12),Z347,Z347⟩,⟨(R u93 Z1299 93),(R Z5105 u36 36),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z6192,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2997⟩,⟨⟨Z556,(R (R Z4658 u56 56) u120 120),Z556,Z556⟩,⟨(R u84 Z1444 84),Z5301,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z6529,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3259⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1565 29),Z5586,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7243,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3861,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1165,(R (R (R Z4987 u12 12) u56 56) u120 120),Z1165,Z1165⟩,⟨Z1940,Z5841,Z1940,Z1940⟩,Z2770⟩,⟨⟨Z429,Z4251,Z429,Z429⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨Z2161,Z6280,Z2161,Z2161⟩,Z3044⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4736 u8 8) u12 12),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6608,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z979,(R Z4857 u8 8),Z979,Z979⟩,⟨Z1606,(R Z5653 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z7540,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z4903 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5698 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7680,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,(R Z3978 u8 8),Z281,Z281⟩,⟨Z1200,(R Z5022 u12 12),Z1200,Z1200⟩,⟨Z1975,(R Z5984 u68 68),Z1975,Z1975⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z502,Z4467,Z502,Z502⟩,⟨Z1375,(R (R Z5183 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z771 u80 80),(R Z4766 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R (R Z5505 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z6704,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R Z4932 u12 12),Z1112,Z1112⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z7811,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z299,(R Z4055 u12 12),Z299,Z299⟩,⟨(R u84 Z1244 84),(R Z5056 u12 12),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2032 39),Z6092,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2965⟩,⟨⟨Z539,(R Z4554 u36 36),Z539,Z539⟩,⟨Z1409,(R (R Z5254 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6480,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3207⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4813 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7033,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1143,(R Z4967 u12 12),Z1143,Z1143⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5785 u36 36) u56 56) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z351 u103 103),Z4167,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1311,(R (R Z5111 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3018⟩,⟨⟨Z561,(R (R Z4679 u56 56) u120 120),Z561,Z561⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5312,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,Z3264⟩,⟨⟨Z936,(R (R Z4839 u8 8) u36 36),Z936,Z936⟩,⟨(R u29 Z1569 29),Z5602,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z7332,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3539⟩⟩,⟨⟨⟨Z218,Z3874,Z218,Z218⟩,⟨Z1171,(R Z4996 u12 12),Z1171,Z1171⟩,⟨Z1947,(R (R Z5849 u56 56) u120 120),Z1947,Z1947⟩,Z2780⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨Z2180,Z6352,Z2180,Z2180⟩,(R u124 Z3082 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4740 u8 8) u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6656,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u84 Z1017 84),(R (R Z4863 u8 8) u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1625 16),(R (R Z5659 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2531 49),Z7544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z4908 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1734 u36 36),(R (R (R Z5713 u36 36) u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2588 49),Z7708,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,(R Z4006 u8 8),Z286,Z286⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5028 u12 12),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1987 39),(R Z6000 u68 68),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z507,Z4479,Z507,Z507⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨Z2235,Z6429,Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z776,(R Z4773 u8 8),Z776,Z776⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),(R Z6770 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R Z4952 u12 12),Z1119,Z1119⟩,⟨(R Z1812 u103 103),Z5746,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7845,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4075 u12 12),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1266 29),Z5091,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2074,Z6120,Z2074,Z2074⟩,(R u124 Z2976 124)⟩,⟨⟨Z544,(R (R (R Z4575 u36 36) u56 56) u120 120),Z544,Z544⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3216⟩,⟨⟨Z883,(R Z4821 u8 8),Z883,Z883⟩,⟨(R u93 Z1536 93),Z5570,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z7114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,(R Z4973 u12 12),Z1147,Z1147⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5800,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z389,Z4195,Z389,Z389⟩,⟨Z1321,Z5118,Z1321,Z1321⟩,⟨(R u44 Z2139 44),Z6232,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3028 124)⟩,⟨⟨Z594,(R (R Z4695 u56 56) u120 120),Z594,Z594⟩,⟨(R u124 Z1452 124),(R (R Z5427 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),Z6568,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3280⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4845 u8 8) u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5616 u36 36),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z7390,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5002 u12 12) u36 36),Z1181,Z1181⟩,⟨Z1954,(R (R Z5859 u56 56) u120 120),Z1954,Z1954⟩,(R Z2784 u120 120)⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨Z1355,(R Z5151 u36 36),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6366,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z696,(R (R (R (R Z4747 u8 8) u12 12) u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1486 93),(R Z5471 u36 36),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6672,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3324⟩,⟨⟨(R u84 Z1024 84),(R Z4869 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1653 u80 80),(R Z5667 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2551 113),Z7570,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4887 u8 8),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1658 u80 80),Z5687,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2556 113),Z7640,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1192,(R (R (R Z5008 u12 12) u56 56) u120 120),Z1192,Z1192⟩,⟨Z1966,(R Z5874 u68 68),Z1966,Z1966⟩,(R u39 Z2803 39)⟩,⟨⟨Z492,Z4422,Z492,Z492⟩,⟨Z1362,(R (R Z5161 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2192 44),Z6384,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u124 Z3100 124)⟩,⟨⟨(R Z721 u80 80),(R Z4754 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6683,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,(R (R (R Z4917 u12 12) u56 56) u120 120),Z1099,Z1099⟩,⟨Z1752,(R (R Z5721 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2603 113),Z7729,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,(R Z4015 u8 8),Z291,Z291⟩,⟨Z1230,(R (R (R Z5043 u12 12) u56 56) u120 120),Z1230,Z1230⟩,⟨(R u39 Z1996 39),(R Z6024 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,Z4519,Z512,Z512⟩,⟨Z1396,(R (R Z5231 u56 56) u120 120),Z1396,Z1396⟩,⟨(R Z2240 u108 108),Z6448,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3176⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R Z4782 u8 8),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u29 Z1509 29),Z5535,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6880 u68 68),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R Z4957 u12 12),Z1133,Z1133⟩,⟨Z1845,(R Z5768 u36 36),Z1845,Z1845⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,⟨⟨Z334,(R Z4099 u12 12),Z334,Z334⟩,⟨(R u93 Z1287 93),Z5100,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,(R u124 Z2987 124)⟩,⟨⟨Z550,(R (R Z4606 u56 56) u120 120),Z550,Z550⟩,⟨Z1440,(R (R Z5294 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩,⟨⟨(R u84 Z920 84),(R (R Z4828 u8 8) u36 36),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1556 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z7169,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3854,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1155,(R Z4982 u12 12),Z1155,Z1155⟩,⟨Z1934,(R (R Z5812 u56 56) u120 120),Z1934,Z1934⟩,Z2754⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4231,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1330,Z5129,Z1330,Z1330⟩,⟨(R u44 Z2151 44),Z6260,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4719 u56 56) u120 120),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5441,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2338 45),Z6596,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u84 Z969 84),(R Z4852 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1594 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7514,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R Z4897 u8 8),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z7663,Z2575,Z2575⟩⟩,⟨⟨Z275,Z3892,Z275,Z275⟩,⟨Z1197,(R (R Z5016 u12 12) u36 36),Z1197,Z1197⟩,⟨Z1972,(R Z5968 u68 68),Z1972,Z1972⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z499,(R (R Z4453 u56 56) u120 120),Z499,Z499⟩,⟨Z1369,(R (R Z5179 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z6400,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z750,(R Z4759 u8 8),Z750,Z750⟩,⟨(R u93 Z1497 93),Z5498,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6696,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z4925 u12 12),Z1107,Z1107⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u113 Z2613 113),Z7789,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,(R (R (R Z4035 u8 8) u56 56) u120 120),Z296,Z296⟩,⟨(R u84 Z1238 84),(R Z5050 u12 12),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z2002 39),Z6060,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2946⟩,⟨⟨(R Z534 u12 12),(R (R Z4539 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1406,(R (R Z5243 u56 56) u120 120),Z1406,Z1406⟩,⟨(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),Z6464,(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60)⟩,Z3183⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4806 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5541,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,Z6988,Z2469,Z2469⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,(R Z4964 u12 12),Z1139,Z1139⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5778 u36 36),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R Z348 u103 103),(R Z4119 u12 12),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1304,Z5106,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6193,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨Z557,(R (R Z4659 u56 56) u120 120),Z557,Z557⟩,⟨Z1445,(R (R Z5303 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6532,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨(R u84 Z925 84),(R Z4836 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1566 29),(R Z5588 u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3866,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1167,(R Z4989 u12 12),Z1167,Z1167⟩,⟨Z1943,Z5842,Z1943,Z1943⟩,Z2777⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4737 u8 8) u12 12),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z5455,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6612,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z980,(R Z4858 u8 8),Z980,Z980⟩,⟨(R u16 Z1618 16),Z5654,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2528 49),Z7541,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z4904 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5703 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7681,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,(R Z3983 u8 8),Z282,Z282⟩,⟨Z1201,(R Z5023 u12 12),Z1201,Z1201⟩,⟨Z1976,(R Z5988 u68 68),Z1976,Z1976⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z503,Z4471,Z503,Z503⟩,⟨Z1377,(R (R Z5188 u56 56) u120 120),Z1377,Z1377⟩,⟨Z2215,Z6416,Z2215,Z2215⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z772 u80 80),(R Z4767 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6708,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R (R Z4933 u12 12) u56 56) u120 120),Z1114,Z1114⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z7835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R Z4062 u12 12),Z300,Z300⟩,⟨(R Z1251 u120 120),(R (R Z5069 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2067,Z6100,Z2067,Z2067⟩,(R Z2967 u60 60)⟩,⟨⟨Z541,(R Z4568 u36 36),Z541,Z541⟩,⟨Z1410,Z5257,Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6484,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3208⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4815 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5557,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),Z7087,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1144,(R Z4968 u12 12),Z1144,Z1144⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5788 u36 36),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4174 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,Z5113,Z1315,Z1315⟩,⟨Z2133,Z6220,Z2133,Z2133⟩,(R Z3020 u60 60)⟩,⟨⟨Z562,Z4691,Z562,Z562⟩,⟨(R u124 Z1449 124),Z5420,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z6548,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3267⟩,⟨⟨Z953,(R Z4840 u8 8),Z953,Z953⟩,⟨(R u93 Z1580 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z7335,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,(R (R (R Z4998 u12 12) u56 56) u120 120),Z1172,Z1172⟩,⟨Z1948,Z5852,Z1948,Z1948⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z4354 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R (R Z5144 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2182,Z6356,Z2182,Z2182⟩,(R u124 Z3083 124)⟩,⟨⟨Z671,(R (R (R Z4741 u8 8) u12 12) u36 36),Z671,Z671⟩,⟨(R u29 Z1483 29),Z5462,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6660,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3318⟩,⟨⟨(R u84 Z1019 84),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1626 16),Z5661,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2532 49),Z7545,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R Z4910 u12 12),Z1091,Z1091⟩,⟨(R Z1735 u36 36),(R Z5715 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2589 49),Z7718,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,(R Z4007 u8 8),Z287,Z287⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5036 u12 12),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1989 39),(R Z6008 u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u49 Z2902 49)⟩,⟨⟨Z508,(R (R Z4498 u56 56) u120 120),Z508,Z508⟩,⟨Z1383,(R (R Z5218 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6432,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z780 16),(R Z4775 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z6798 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,(R Z4953 u12 12),Z1120,Z1120⟩,⟨(R Z1813 u103 103),(R (R Z5748 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7846,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z328,(R Z4079 u12 12),Z328,Z328⟩,⟨(R u29 Z1267 29),Z5093,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6124,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z2983 124)⟩,⟨⟨Z545,(R (R (R Z4576 u36 36) u56 56) u120 120),Z545,Z545⟩,⟨Z1414,(R (R (R Z5273 u36 36) u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3232⟩,⟨⟨Z901,(R (R (R Z4822 u8 8) u56 56) u120 120),Z901,Z901⟩,⟨Z1552,Z5571,Z1552,Z1552⟩,⟨(R u49 Z2492 49),Z7123,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z4975 u12 12) u56 56) u120 120),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5801,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2731⟩,⟨⟨Z395,Z4203,Z395,Z395⟩,⟨Z1322,Z5121,Z1322,Z1322⟩,⟨Z2145,Z6240,Z2145,Z2145⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4696 u56 56) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u84 Z1453 84),(R Z5433 u36 36),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3287 u60 60)⟩,⟨⟨(R Z959 u20 20),(R Z4847 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z7391,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1183,(R Z5003 u12 12),Z1183,Z1183⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,Z2785⟩,⟨⟨Z486,Z4379,Z486,Z486⟩,⟨Z1356,(R Z5152 u36 36),Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6368,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨Z714,(R (R Z4749 u8 8) u12 12),Z714,Z714⟩,⟨(R u93 Z1487 93),Z5474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2381,Z6676,Z2381,Z2381⟩,Z3325⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1654,(R (R (R Z5668 u36 36) u56 56) u120 120),Z1654,Z1654⟩,⟨(R u113 Z2552 113),Z7625,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R Z4888 u8 8),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5689 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z7642,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z1193,(R Z5010 u12 12),Z1193,Z1193⟩,⟨Z1968,(R Z5956 u68 68),Z1968,Z1968⟩,(R u39 Z2807 39)⟩,⟨⟨Z496,Z4427,Z496,Z496⟩,⟨Z1363,Z5163,Z1363,Z1363⟩,⟨(R u44 Z2194 44),Z6388,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z722,(R Z4755 u8 8),Z722,Z722⟩,⟨(R u93 Z1493 93),Z5493,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6684,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R Z4919 u12 12),Z1101,Z1101⟩,⟨Z1753,Z5724,Z1753,Z1753⟩,⟨(R u113 Z2604 113),Z7740,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,(R Z4023 u8 8),Z292,Z292⟩,⟨(R u84 Z1232 84),(R Z5045 u12 12),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1998 39),(R Z6028 u68 68),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z528,Z4527,Z528,Z528⟩,⟨Z1400,Z5233,Z1400,Z1400⟩,⟨Z2241,Z6452,Z2241,Z2241⟩,Z3180⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z4800 u8 8),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u29 Z1510 29),Z5536,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6909,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R Z4959 u12 12),Z1134,Z1134⟩,⟨Z1847,(R (R (R Z5770 u36 36) u56 56) u120 120),Z1847,Z1847⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z340,(R (R (R Z4106 u12 12) u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1292 93),Z5101,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6180,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z551,(R (R Z4607 u56 56) u120 120),Z551,Z551⟩,⟨Z1442,Z5296,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3246⟩,⟨⟨(R u84 Z921 84),(R Z4829 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1557 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z7207,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3855,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1160,(R Z4984 u12 12),Z1160,Z1160⟩,⟨Z1936,(R (R Z5813 u56 56) u120 120),Z1936,Z1936⟩,Z2768⟩,⟨⟨(R u1 Z408 1),(R (R Z4238 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1332,Z5132,Z1332,Z1332⟩,⟨(R u44 Z2152 44),Z6272,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4733 u8 8) u12 12),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1458 124),Z5447,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),Z6599,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u84 Z971 84),(R Z4854 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1595 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7523,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z7665,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z3974 u8 8) u12 12),Z276,Z276⟩,⟨Z1198,(R (R (R (R Z5017 u12 12) u36 36) u56 56) u120 120),Z1198,Z1198⟩,⟨Z1973,(R Z5976 u68 68),Z1973,Z1973⟩,(R Z2835 u120 120)⟩,⟨⟨Z500,(R (R Z4454 u56 56) u120 120),Z500,Z500⟩,⟨Z1370,Z5181,Z1370,Z1370⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,Z3105⟩,⟨⟨Z767,(R Z4761 u8 8),Z767,Z767⟩,⟨(R u93 Z1498 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6697,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z4926 u12 12),Z1108,Z1108⟩,⟨Z1761,Z5737,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z7793,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z297,(R Z4047 u8 8),Z297,Z297⟩,⟨(R u84 Z1239 84),(R (R (R Z5052 u12 12) u56 56) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u39 Z2003 39),Z6080,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2953⟩,⟨⟨(R Z536 u12 12),Z4550,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),Z6472,(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60)⟩,Z3205⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5545 u36 36),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),Z7011,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R Z4965 u12 12),Z1140,Z1140⟩,⟨(R Z1867 u68 68),(R (R (R Z5779 u36 36) u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨(R Z349 u103 103),Z4138,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1307,Z5108,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6200,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3012⟩,⟨⟨Z559,Z4671,Z559,Z559⟩,⟨(R u124 Z1446 124),(R (R Z5308 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),Z6533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨Z926,(R Z4837 u8 8),Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7312,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1169,(R Z4990 u12 12),Z1169,Z1169⟩,⟨Z1945,(R (R Z5843 u56 56) u120 120),Z1945,Z1945⟩,Z2778⟩,⟨⟨(R u65 Z440 65),Z4334,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R Z5138 u36 36),Z1345,Z1345⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4738 u8 8) u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6620,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3306⟩,⟨⟨Z988,(R (R Z4859 u8 8) u36 36),Z988,Z988⟩,⟨(R u16 Z1623 16),Z5656,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2529 49),Z7542,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z4906 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,(R (R Z5704 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z7684,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,(R Z3991 u8 8),Z284,Z284⟩,⟨Z1203,(R (R (R Z5025 u12 12) u56 56) u120 120),Z1203,Z1203⟩,⟨(R u39 Z1983 39),(R Z5992 u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z504,(R Z4474 u36 36),Z504,Z504⟩,⟨Z1380,(R (R Z5189 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2229,Z6420,Z2229,Z2229⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z773 u80 80),(R Z4771 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z5521,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6712,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R Z4935 u12 12),Z1116,Z1116⟩,⟨(R Z1789 u36 36),(R (R Z5743 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,Z7838,Z2626,Z2626⟩⟩,⟨⟨Z314,(R Z4066 u12 12),Z314,Z314⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨Z2069,Z6104,Z2069,Z2069⟩,(R u124 Z2973 124)⟩,⟨⟨Z542,(R (R (R Z4573 u36 36) u56 56) u120 120),Z542,Z542⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z6488,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4817 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5566,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7110,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,(R Z4970 u12 12),Z1145,Z1145⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,(R u113 Z2714 113)⟩,⟨⟨Z382,(R (R Z4175 u56 56) u120 120),Z382,Z382⟩,⟨Z1316,Z5114,Z1316,Z1316⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,(R Z3023 u60 60)⟩,⟨⟨Z563,(R (R Z4693 u56 56) u120 120),Z563,Z563⟩,⟨(R u84 Z1450 84),Z5424,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),Z6552,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3268⟩,⟨⟨Z954,(R Z4842 u8 8),Z954,Z954⟩,⟨(R u93 Z1581 93),(R Z5611 u36 36),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z7338,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1173,(R Z5000 u12 12),Z1173,Z1173⟩,⟨Z1949,(R (R Z5853 u56 56) u120 120),Z1949,Z1949⟩,(R Z2782 u120 120)⟩,⟨⟨Z455,(R (R Z4355 u56 56) u120 120),Z455,Z455⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6360,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 Z682 16),(R (R Z4742 u8 8) u12 12),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1484 93),(R Z5464 u36 36),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6664,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3319⟩,⟨⟨(R u84 Z1020 84),(R (R Z4866 u8 8) u36 36),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1628,Z5662,Z1628,Z1628⟩,⟨(R u113 Z2549 113),Z7559,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z4911 u12 12) u36 36),Z1095,Z1095⟩,⟨(R Z1736 u36 36),(R Z5716 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2590 49),Z7725,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z288,(R (R Z4010 u8 8) u36 36),Z288,Z288⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z5038 u12 12) u56 56) u120 120),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1990 39),(R Z6012 u68 68),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2916⟩,⟨⟨Z509,(R (R Z4500 u56 56) u120 120),Z509,Z509⟩,⟨Z1386,Z5223,Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z6436,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3158⟩,⟨⟨(R u16 Z781 16),(R Z4777 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1506 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),(R Z6809 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R Z4954 u12 12),Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R (R Z5749 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7848,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z329,(R (R Z4083 u12 12) u36 36),Z329,Z329⟩,⟨Z1278,Z5096,Z1278,Z1278⟩,⟨(R (R Z2079 u103 103) u120 120),Z6136,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z2984 124)⟩,⟨⟨Z546,(R Z4588 u36 36),Z546,Z546⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5278,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3233⟩,⟨⟨(R Z904 u20 20),(R Z4824 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,(R (R Z5573 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z7124,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1149,(R Z4977 u12 12),Z1149,Z1149⟩,⟨(R u109 Z1906 109),(R (R Z5803 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2734⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4211,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1323,(R (R Z5123 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2146,Z6244,Z2146,Z2146⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4714 u56 56) u120 120),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5436,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z960 u20 20),(R Z4848 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z7493,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3550⟩⟩,⟨⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1184,(R Z5005 u12 12),Z1184,Z1184⟩,⟨Z1960,(R (R Z5864 u56 56) u120 120),Z1960,Z1960⟩,(R Z2786 u120 120)⟩,⟨⟨Z488,(R (R Z4406 u56 56) u120 120),Z488,Z488⟩,⟨Z1357,(R (R (R Z5153 u36 36) u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6370,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z4750 u8 8) u12 12),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,Z3328⟩,⟨⟨(R u84 Z1028 84),(R Z4874 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1655 u80 80),Z5673,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z7629,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28923 ok28923)
