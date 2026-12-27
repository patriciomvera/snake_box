import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s30344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8781388847497343172622) (lf 57349)) (node (lf 12416393353) (lf 954875284275494988) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495992472) (lf 116558836432926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 1130504670667014152) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205143286557491204) (lf 3375437) (lf 8707745990788493377558) (lf 9740205143286557491204)) (node (lf 1368227) (lf 7527046280379342618640) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 738675561106538518) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 878288798419763216) (lf 8560118009296671146032) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 105563317338136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 9371954890327439704108) (lf 114912724082885) (lf 114912724082885)) (node (lf 909417) (lf 1130534360165761072) (lf 909417) (lf 909417))) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1144014369366540342) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800687) (lf 8781325793804024987656) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1597579) (lf 3211559) (lf 7674521155976508391444) (lf 1597579)) (node (lf 103914386137229) (lf 139651063988348) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 810734799177547806) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 698140415009931276) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3391835) (lf 1107976775717404704) (lf 11476787339)) (node (lf 10846928735012479320070) (lf 819734305340571664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 14227767368) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1130538756467507222) (lf 7986798631) (lf 7986798631))) (node (node (lf 44532435656719) (lf 878287699444989976) (lf 8781713125362212110384) (lf 44532435656719)) (node (lf 131403519221927) (lf 783709902878392344) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7822194192156302082076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054807) (lf 7896161332227578953792) (lf 6376054807) (lf 6376054807)) (node (lf 794689) (lf 7231952413996934955016) (lf 794689) (lf 794689)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 8707655917696434176020) (lf 10000343173)) (node (lf 855771350710796430) (lf 5829873768000938803216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 954849988058873886) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 137998239006734) (lf 942181) (lf 942181))) (node (node (lf 86321394720907) (lf 3260777) (lf 1044949469739221024) (lf 86321394720907)) (node (lf 15772000427) (lf 8265096187314162008080) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 7527055302971760164908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 138005219033120) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 1144003925751349272) (lf 9076734940747651481668) (lf 97316510998665)) (node (lf 4362477615) (lf 9371765728147973521432) (lf 4362477615) (lf 4362477615)) (node (lf 663629) (lf 963865986091106350) (lf 663629) (lf 663629)) (node (lf 13798732086116386390102) (lf 1099005862830047336) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532435) (lf 94568939749420) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 819740902410338332) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843353) (lf 123153624596552) (lf 1843353) (lf 1843353)) (node (lf 3293449) (lf 8781713103371979554824) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3350935) (lf 9076861015148939018260) (lf 122887)) (node (lf 35736342732825) (lf 7084261372214724771856) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228309039) (lf 112161729380396) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1130534357884059662) (lf 1990819) (lf 1990819))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 8707655926492527198244) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 9371648634557661675544) (lf 97318390292621) (lf 97318390292621)) (node (lf 630859) (lf 864785694777147436) (lf 630859) (lf 630859)) (node (lf 909419) (lf 1044926383417786406) (lf 909419) (lf 909419))) (node (node (lf 12013723795) (lf 1144021518205829148) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 9371864807339775852568) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027423888) (lf 7822338320538517733428) (lf 14027423888) (lf 14027423888)) (node (lf 2023609) (lf 5534689829625983565832) (lf 2023609) (lf 2023609))) (node (node (lf 31337759301641) (lf 954870336271843392) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 114359612170320) (lf 2056403) (lf 2056403)) (node (lf 3391763) (lf 8781442889593360089100) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490079) (lf 8781478919489890746382) (lf 9518673074317735018500)) (node (lf 253979) (lf 1144026468625399884) (lf 253979) (lf 253979)) (node (lf 499739) (lf 139648580960286) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997))) (node (node (lf 84122371432581) (lf 3539277) (lf 8781587010278994346006) (lf 84122371432581)) (node (lf 10773132750418740527108) (lf 7527055287578597376016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543137) (lf 116560447045686) (lf 4362543137) (lf 4362543137)) (node (lf 15906676901) (lf 828747553654112278) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908618) (lf 864780748316999696) (lf 8560172052492199690288) (lf 783713206245908618)) (node (lf 26941189316623) (lf 123155503644696) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 7822230230848925761582) (lf 130305886871693) (lf 130305886871693)) (node (lf 909361) (lf 1130511270958104632) (lf 909361) (lf 909361))) (node (node (lf 99516339658901) (lf 12214255651) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 963870384137617462) (lf 14295916693) (lf 14295916693)) (node (lf 1148555360443547838) (lf 936823494652723208) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3326247) (lf 792714901499150356) (lf 1089541)) (node (lf 990895282651873428) (lf 6346364587667236257808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056383) (lf 819741998432305182) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 792718755963994124) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3539291) (lf 1062946276330831904) (lf 1155085)) (node (lf 100617059360903) (lf 864770301614358544) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 17046683720) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 107762541953056) (lf 15638257831) (lf 15638257831))) (node (node (lf 26940249612301) (lf 13087473688) (lf 8707746009480191049784) (lf 26940249612301)) (node (lf 131404458746023) (lf 9371729699350954491928) (lf 131404458746023) (lf 131404458746023)) (node (lf 778321) (lf 954858784151896110) (lf 778321) (lf 778321)) (node (lf 16309182643) (lf 1130538759554515012) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447000599) (lf 17046986878) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 9371909865326282195008) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 8781478916191355863048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 6641530507245635469328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 1144001175227007006) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 792718756098211854) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720901) (lf 3482023) (lf 1062977062656868384) (lf 86321394720901)) (node (lf 1417261) (lf 5829873772398985314328) (lf 1417261) (lf 1417261)) (node (lf 1468229559387750406) (lf 9371729710346070769708) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 8389500973) (lf 936838887815544859) (lf 8389500973) (lf 8389500973))) (node (node (lf 792713258540826760) (lf 10940022812) (lf 8781713136357328388164) (lf 792713258540826760)) (node (lf 3288702993) (lf 7896071238244798824472) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 1144009971320455214) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 1130534364192292972) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 1144021519413788718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 7822284264148849655836) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 963882478765523020) (lf 778315) (lf 778315)) (node (lf 3490059) (lf 738667307118886924) (lf 3490059) (lf 3490059)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1071939182068498454) (lf 9597689991)) (node (lf 53330676293661) (lf 711647914283483152) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 98967723868206) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 85222083526676) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3441021) (lf 8560226089090658467876) (lf 1171471)) (node (lf 97318390243469) (lf 6715326495137909162008) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 1008900880974020652) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 1130534359494672422) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 878297595452440606) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 8265105198911463276568) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 954862085371232308) (lf 1728595) (lf 1728595)) (node (lf 1908921) (lf 7231790284410349322248) (lf 1908921) (lf 1908921))) (node (node (lf 31338296188937) (lf 105564056027200) (lf 31338296188937) (lf 31338296188937)) (node (lf 1405158271937331252) (lf 954848891231698972) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956932425629850) (lf 698136016694919176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 8781713105571002810380) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 8781587005880947834894) (lf 1335429)) (node (lf 1269907) (lf 117658683932758) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 7527046288075924013086) (lf 417835) (lf 417835)) (node (lf 794719) (lf 1130533257969762312) (lf 794719) (lf 794719))) (node (node (lf 83572078723204) (lf 3391829) (lf 9076843001849941131286) (lf 83572078723204)) (node (lf 99517413499013) (lf 7527082309176361648144) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 12885491776) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 1044920335768289302) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 8560226095687728234544) (lf 9346855575561)) (node (lf 34637770711055) (lf 774702703623634968) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 9371756733043346669614) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726385) (lf 1071957876786708536) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 116558702215196) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295802005) (lf 963875879145504832) (lf 14295802005) (lf 14295802005)) (node (lf 8523849825) (lf 1107960283042938888) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 1062930883167911956) (lf 4630585349)) (node (lf 18144022421519) (lf 7084234350616960499728) (lf 18144022421519) (lf 18144022421519)) (node (lf 1400987) (lf 9371765731446508404766) (lf 1400987) (lf 1400987)) (node (lf 53332555735073) (lf 1130531059214909452) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 24740957921293) (lf 3473761) (lf 1062950674377408544) (lf 24740957921293)) (node (lf 1035923583015338118) (lf 963849490866438160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940565910847266820) (lf 14228095060) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 138004279394336) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072136) (lf 864780748853870616) (lf 8781587028970692018232) (lf 82209907429036952849072136)) (node (lf 8781505959783715651750) (lf 7527082313574408159256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 614415) (lf 1144009971320029230) (lf 614415) (lf 614415)) (node (lf 13724904574675183108148) (lf 1071971070926241872) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84022336846697872777953286) (lf 819749701120606252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 7895990175650529263644) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761493) (lf 1008918473160097864) (lf 1761493) (lf 1761493)) (node (lf 3449251) (lf 9076680864566774104072) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 8560226080294565445652) (lf 13221798021)) (node (lf 53328528793629) (lf 7526974222785304559632) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953559197) (lf 8265105202209998159902) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 882790748645785614) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3309941) (lf 1108015258624950304) (lf 112710479126669)) (node (lf 59926672416805) (lf 6715317487938654404632) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 810742499248603180) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 1044925283906158628) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248256136) (lf 864780749122306076) (lf 9076843033735778336848) (lf 936845489248256136)) (node (lf 97318524526737) (lf 954846689523990552) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448841) (lf 7822284277342989189172) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 1108015258960576620) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 98966986260532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 963886876812034132) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1062926485121400844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 7674638250666331865110) (lf 11208351879)) (node (lf 53330676293649) (lf 105562780467216) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575583) (lf 117659421818926) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 882790749048438804) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154239499) (lf 3383707) (lf 9076734923155465437220) (lf 3154239499)) (node (lf 103915460010125) (lf 7822131139562495524888) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 882802294390292528) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 107212987498526) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1008905280899776564) (lf 14430134419) (lf 14430134419)) (node (lf 1007731) (lf 8781316786604770230280) (lf 1007731) (lf 1007731))) (node (node (lf 101715094462613) (lf 112155286896675) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 1008892086760243228) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1130485978969063432) (lf 8389402717) (lf 8389402717)) (node (lf 3408153) (lf 792711602964267022) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 8781713106670514438158) (lf 1335431)) (node (lf 85837127537679366701088780) (lf 123158389555296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1130538755527983112) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3359063) (lf 1062939679260966944) (lf 1006739467)) (node (lf 1026915284114751620) (lf 819734301850910736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624304816) (lf 123158187999296) (lf 106115624304816) (lf 106115624304816)) (node (lf 7986864231) (lf 1071941933532561430) (lf 7986864231) (lf 7986864231))) (node (node (lf 18143082831881) (lf 107212048400400) (lf 8707908134668730171440) (lf 18143082831881)) (node (lf 97318524510351) (lf 774702707113295896) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 7896026214343152943150) (lf 130305886822541) (lf 130305886822541)) (node (lf 860241) (lf 1044942876092203076) (lf 860241) (lf 860241))) (node (node (lf 7822230220957885309074) (lf 14228414548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 6641602571436743295004) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 7896125303430559924288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523620417) (lf 7674638242969750470664) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 86441664369572614550798350) (lf 7895891089861657165840) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 8265006123018195828766) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 698139315632504846) (lf 15101321425) (lf 15101321425))) (node (node (lf 80999653353768227677749252) (lf 3260771) (lf 1044942872669356064) (lf 80999653353768227677749252)) (node (lf 3154485291) (lf 7822338300747308433424) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276964839618) (lf 15033401440) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 138004682096672) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 9076861034940148318264) (lf 114908697059469)) (node (lf 35737416622125) (lf 7084369463003828371480) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879407054862) (lf 9371864819434403758126) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1103514964915290292) (lf 1062977065811017832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985504407) (lf 107213927022636) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 810733699665920028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761433) (lf 116556554731592) (lf 1761433) (lf 1761433)) (node (lf 3178761) (lf 9076734907762302648328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 35736342749201) (lf 9371648630159615164432) (lf 35736342749201) (lf 35736342749201)) (node (lf 1564735) (lf 1144001175227432990) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1044920335231418382) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3277175) (lf 6789194542823244169252) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 7822122132363240767512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 864785691287486508) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833036972) (lf 1130504672680280102) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 82814444134824463330082835) (lf 954870333855924252) (lf 8781713156148537688168) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 1143997876692123672) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750363153) (lf 954862082686779444) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 8707493781512778776584) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 105557948629027) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 1008892084880998428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1144037459111149664) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 7674584201973245181964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 8707691947592964833302) (lf 40133852274697)) (node (lf 87046201075363972785569808) (lf 9664692240) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 17114325175) (lf 100067638165556) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1062934734143586324) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 734170311808974864) (lf 8707745999584586399782) (lf 87420906365063)) (node (lf 8707709976289488486564) (lf 94568200896536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 954857687324721196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976937) (lf 1130531061630828592) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840616371656237074) (lf 1144021518340046878) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 7084261378811794538524) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 7896071254737473241142) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 7231799291609604079624) (lf 2056427) (lf 2056427))) (node (node (lf 12416393367) (lf 8322088995) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 95668115193886) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820701) (lf 747682759421771784) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1107963581577822222) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 7231916388498450808846) (lf 155653)) (node (lf 828746454143238280) (lf 963882483530252364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 117658348077086) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143287027277830) (lf 3391821) (lf 8781532967083465801750) (lf 9740205143287027277830)) (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 35738221944865) (lf 12080611380) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638241445) (lf 747682760361295894) (lf 15638241445) (lf 15638241445))) (node (node (lf 6420178585566483398790) (lf 10939924496) (lf 8707691961886615994416) (lf 6420178585566483398790)) (node (lf 1433647) (lf 10201137176) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1144008871808827436) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944145) (lf 1098975076504469552) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525670547) (lf 12080021539) (lf 117108525670547) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 711654511353249820) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200348022960848916) (lf 7896125297933001785398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 115457101795695841518534718) (lf 9076473698983914684424) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3227943) (lf 8707538824106122330132) (lf 1335443)) (node (lf 121506572181645) (lf 5756068777307456864272) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 8264952079822667284510) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 85221546655756) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3440987) (lf 828759092217905184) (lf 13624270987)) (node (lf 10847144907794593103878) (lf 864770298124697616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 14362001480) (lf 1728707) (lf 1728707)) (node (lf 843815) (lf 90170355646496) (lf 843815) (lf 843815))) (node (node (lf 18143082815497) (lf 734173610880778264) (lf 9076861030542101807152) (lf 18143082815497)) (node (lf 105015240155279) (lf 7895990173451506008088) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 864786794288775214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 7895981168451274506268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 954868682440998976) (lf 7986667543) (lf 7986667543)) (node (lf 3162371) (lf 7674674271766769500168) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 8781442893991406600212) (lf 11074084997)) (node (lf 999886538786652302) (lf 85771570872336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 963857187447832606) (lf 4094074909) (lf 4094074909)) (node (lf 827427) (lf 738675560569667598) (lf 827427) (lf 827427))) (node (node (lf 95117487743115) (lf 3309929) (lf 1062963868517138464) (lf 95117487743115)) (node (lf 11745452171) (lf 1008885489690476560) (lf 11745452171) (lf 11745452171)) (node (lf 712777) (lf 7822203208151649861676) (lf 712777) (lf 712777)) (node (lf 15772246187) (lf 747687708499165220) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 1144021517937393688) (lf 8707908145663846449220) (lf 114908697043081)) (node (lf 3288719377) (lf 864774696171208728) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9371909855430677545006) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086116386390070) (lf 1108013062084804712) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615985488007) (lf 107213927448620) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 9371765730346996776988) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 1144037459110920264) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 9076861008551869251592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 828744798566613014) (lf 2617434119)) (node (lf 53328528777241) (lf 711647910793822224) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309023) (lf 117659287601196) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1107970730014720014) (lf 1597603) (lf 1597603))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7674674287159932289060) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 86871619387416) (lf 130304007577771) (lf 130304007577771)) (node (lf 614411) (lf 9371810775139363586092) (lf 614411) (lf 614411)) (node (lf 1040495) (lf 1130531060959739942) (lf 1040495) (lf 1040495))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 7896161310237346398232) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 7896125296833490157620) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007273) (lf 666607513789169672) (lf 2007273) (lf 2007273))) (node (node (lf 18143619751945) (lf 963875884313002048) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 918820094212669468) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 130852286586990) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 8707745985290935238668) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 8560172033800502018062) (lf 1106053)) (node (lf 221203) (lf 116559172304980) (lf 221203) (lf 221203)) (node (lf 1007677) (lf 6420241643651337650206) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1044920334828765192) (lf 14832738461) (lf 14832738461))) (node (node (lf 684626317392527492) (lf 3408207) (lf 9076734915458884042774) (lf 684626317392527492)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362477601) (lf 117659958689846) (lf 4362477601) (lf 4362477601)) (node (lf 16443547845) (lf 882790749182656534) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 878307490117713936) (lf 8707746005082144538672) (lf 783713206245908614)) (node (lf 61026184060967) (lf 10201563160) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 7896017207143898185774) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 1044936279022436408) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525703317) (lf 12215148598) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 9371909859828724056118) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555359906676926) (lf 1044909887320227848) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3375405) (lf 828743699054985236) (lf 872488965)) (node (lf 990895282651873420) (lf 6420151563962208682000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 7896026205547059920926) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 882790748511567884) (lf 17114587295) (lf 17114587295))) (node (node (lf 24740152582155) (lf 3318163) (lf 1071953475719790624) (lf 24740152582155)) (node (lf 127005875364007) (lf 9371810759746200797200) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 117661435084876) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 138001863180320) (lf 16577847527) (lf 16577847527))) (node (node (lf 26940249612297) (lf 774708756306296856) (lf 8781532985775163473976) (lf 26940249612297)) (node (lf 131403384938639) (lf 6715425574329711493144) (lf 131403384938639) (lf 131403384938639)) (node (lf 909393) (lf 963865983540854830) (lf 909393) (lf 909393)) (node (lf 9224480056519836713138) (lf 1044949473161969744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 17047249022) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638441930791) (lf 6641611578635998052380) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 1008911877969543232) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 7674728314962298044424) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8560172037099036901396) (lf 13221601413)) (node (lf 18144022470681) (lf 6715317483540607893520) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389107741) (lf 7896125284738862252062) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 1130500273023090702) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3178869) (lf 1071984262045827104) (lf 95117487743109)) (node (lf 26941055131685) (lf 85772107743256) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416069) (lf 7527082324569524437036) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 936838892849070116) (lf 7315497005) (lf 7315497005))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 9076861041537218084932) (lf 936828446616682632)) (node (lf 4362477585) (lf 8265006119719660945432) (lf 4362477585) (lf 4362477585)) (node (lf 794705) (lf 8264961099116549947444) (lf 794705) (lf 794705)) (node (lf 17114783975) (lf 1099008061853302892) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 819754099167117364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 7896071240443822080028) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 9371909871923351961676) (lf 680011) (lf 680011)) (node (lf 3522827) (lf 792710503452639244) (lf 3522827) (lf 3522827)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1107967979624333334) (lf 10134560903)) (node (lf 35736342700049) (lf 94567664025616) (lf 35736342700049) (lf 35736342700049)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 137998641659924) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3473789) (lf 8707800041680603316260) (lf 25840603766799)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 94566322077740) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1107976778201088038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29138736029715) (lf 810737553727979550) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 963853891463200792) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 135256306679992) (lf 7674512142180183867400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10330428900450345598996) (lf 107215269625920) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1405154423445291032) (lf 8265105201110486532124) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810525) (lf 698139315229851656) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 9076861010750892507148) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 8707908115977032499214) (lf 1597573)) (node (lf 1269899) (lf 117660831416406) (lf 1269899) (lf 1269899)) (node (lf 417819) (lf 774706005648179230) (lf 417819) (lf 417819)) (node (lf 6510338079) (lf 1071941932593037320) (lf 6510338079) (lf 6510338079))) (node (node (lf 83572548509830) (lf 3424597) (lf 9076861016248450646038) (lf 83572548509830)) (node (lf 125906229502117) (lf 7822230214356251344912) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 112163071557696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1130531059885998102) (lf 1892455) (lf 1892455))) (node (node (lf 18143082831885) (lf 963877532305375248) (lf 8707800048277673082928) (lf 18143082831885)) (node (lf 61026049777679) (lf 7527046284777389129752) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 7084369475098456277038) (lf 130306155323533) (lf 130306155323533)) (node (lf 893009) (lf 1130534360702631992) (lf 893009) (lf 893009))) (node (node (lf 117110136283269) (lf 1335368) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 117658213859356) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 1008911876090298432) (lf 16443416725) (lf 16443416725)) (node (lf 8523849793) (lf 6493992579054663139336) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 1071938082556870676) (lf 1409392645)) (node (lf 86440483642843358226989070) (lf 684626313029550096) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2056363) (lf 864777994706092062) (lf 2056363) (lf 2056363)) (node (lf 6510321697) (lf 1062934733606715404) (lf 6510321697) (lf 6510321697))) (node (node (lf 42333143965709) (lf 3514795) (lf 1071957873766367264) (lf 42333143965709)) (node (lf 1035927981061849222) (lf 1008885487811231760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565911115702276) (lf 123159664394326) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621353597059760200) (lf 129752774836256) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 82209907429036952849055752) (lf 878307490654584856) (lf 9076734934150581715000) (lf 82209907429036952849055752)) (node (lf 8781505959783715651726) (lf 7896017195049270280216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 909407) (lf 7822338317239982850094) (lf 909407) (lf 909407)) (node (lf 16443662517) (lf 1130534362313244752) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 783712105391308828) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150809) (lf 112158508154952) (lf 14430150809) (lf 14430150809)) (node (lf 3482023) (lf 8560226073697495678984) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3178809) (lf 8707800032884510294036) (lf 1105927)) (node (lf 18144022437905) (lf 7822122127965194256400) (lf 18144022437905) (lf 18144022437905)) (node (lf 12685058221) (lf 963857189998084126) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1130511268139532302) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3162487) (lf 1108016358136594464) (lf 112711552868493)) (node (lf 59926672416781) (lf 7084252369413516525592) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416009) (lf 819749695013699628) (lf 5436416009) (lf 5436416009)) (node (lf 130307833233612) (lf 1062939682415673380) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936845489248239752) (lf 878307490923020316) (lf 8781713142954398154832) (lf 936845489248239752)) (node (lf 106114751783057) (lf 963853888912949272) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223437) (lf 7896071253637961613364) (lf 6510223437) (lf 6510223437)) (node (lf 16577650871) (lf 1130538762238869612) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1144013272338382900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 918820090991411228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 9371909876321398472788) (lf 1810635) (lf 1810635)) (node (lf 3260685) (lf 1071933684510359564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8560081966206000955414) (lf 11208417415)) (node (lf 87045020344130017658339344) (lf 9664266256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 17114341567) (lf 123156980039726) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3441023) (lf 8707908128071660404772) (lf 3154370575)) (node (lf 130303739076749) (lf 8264852997332330070040) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 918828890305691692) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 1130511270421233712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 918841536971112478) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1143997876692549656) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 9371954894725486215220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007723) (lf 9002677715489687502856) (lf 1007723) (lf 1007723))) (node (node (lf 10268893333) (lf 112163272884296) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 9371954881531346681884) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 85221278220296) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 882783596853854222) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 9076861011850404134926) (lf 1597575)) (node (lf 85837127663781805736280084) (lf 1144037461594194016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 7895990176750040891422) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 698136016963354636) (lf 1040479) (lf 1040479))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 1071946878649925664) (lf 80396297311661228071944203)) (node (lf 1026919682161262724) (lf 7527091316375616405520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624272048) (lf 12885917760) (lf 106115624272048) (lf 106115624272048)) (node (lf 909415) (lf 1130534358420930582) (lf 909415) (lf 909415))) (node (node (lf 26939175854089) (lf 1144003925214478352) (lf 8781695110963702595632) (lf 26939175854089)) (node (lf 131403519221931) (lf 9371720692151699734552) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 819750798014988334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860209) (lf 1130531062973005892) (lf 860209) (lf 860209))) (node (node (lf 7822230218758660702340) (lf 14228676692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 8265060184905422045248) (lf 1761367) (lf 1761367)) (node (lf 1024097) (lf 8560081958509419560968) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 8264825971336519286800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 864777998195752990) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 698140415144149006) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 1062957271447273504) (lf 81000833945388945089052676)) (node (lf 3154468875) (lf 8265060158517142978576) (lf 3154468875) (lf 3154468875)) (node (lf 954875284410613892) (lf 139653010145376) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960235) (lf 135247849324571) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 963877532842246168) (lf 8560226106682844512324) (lf 97316511015049)) (node (lf 26941189365777) (lf 819738699897421848) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 7896161322331974303790) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 918828892922937388) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 7896017197248293535772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 1144030862041055304) (lf 1843413) (lf 1843413)) (node (lf 3211529) (lf 8707908112678497615880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3391803) (lf 8781695095570539806740) (lf 73735)) (node (lf 53328528793617) (lf 86871082516496) (lf 53328528793617) (lf 53328528793617)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1130531059349127182) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3309943) (lf 7231916400593078714404) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 7895909108658213191704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 7527136367765052981292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 882796796832153638) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 9076861061328427384936) (lf 10134659219)) (node (lf 97318457409680) (lf 7822338305145354944536) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436416017) (lf 963869282075738164) (lf 5436416017) (lf 5436416017)) (node (lf 16577896633) (lf 6493893499862860808200) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301653) (lf 107215269199936) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 85770229055516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 85221547401228) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 8707601870102859120652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 8781478923887937257494) (lf 9739988966106397196292)) (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 105565196386356) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1130538756333289492) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 878285499884830736) (lf 8707908129171172032550) (lf 96216999387271)) (node (lf 8707655931444491223180) (lf 95667712540696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 963864886579478572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 1062946279485440048) (lf 909421) (lf 909421))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 711654507863588892) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 8265006136212335362102) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566573) (lf 7674521149379438624776) (lf 8389566573) (lf 8389566573))) (node (node (lf 101715094446217) (lf 10939760712) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 792718755695558664) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 7674584203072756809742) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 8560081961807954444302) (lf 90119)) (node (lf 1269787) (lf 112161125793868) (lf 1269787) (lf 1269787)) (node (lf 499763) (lf 123155906297886) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 1130511267736879112) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277828) (lf 3457357) (lf 8560226081394077073430) (lf 9740205143287027277828)) (node (lf 1466531) (lf 774698309066784784) (lf 1466531) (lf 1466531)) (node (lf 35737953509409) (lf 105565330604086) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 792718756635082774) (lf 16443613413) (lf 16443613413))) (node (node (lf 711647915559436422) (lf 878297594512916496) (lf 8781478938181588418608) (lf 711647915559436422)) (node (lf 26941189349415) (lf 112160387203096) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 810743595270570030) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 1107982275759226928) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 7896161326730020814902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1148555360443678942) (lf 828737101985218568) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3260711) (lf 9002686729286012026900) (lf 1597587)) (node (lf 846763051944411276) (lf 5829855753602429288464) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 810734802667208734) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 738675560435449868) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3473755) (lf 936845484885409824) (lf 13624500363)) (node (lf 10847144912192639614982) (lf 7527136352371890192400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 15033172040) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 91269867290656) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 878288798956634136) (lf 7674728341350577111096) (lf 26939175837705)) (node (lf 131403519221903) (lf 8264925054926368129048) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 9371810776238875213870) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 1098986071620747332) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 1335420) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 8264916049926136627228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 8265105220901695832128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7674674278363839266836) (lf 13221568645)) (node (lf 999903581552459926) (lf 6346382602065745772560) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 1008893184392626206) (lf 8389107765) (lf 8389107765)) (node (lf 13060808272824844976162) (lf 747682759824424974) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 95118293049483) (lf 3342697) (lf 1071971067906097184) (lf 95118293049483)) (node (lf 15772016811) (lf 9371954874934276915216) (lf 15772016811) (lf 15772016811)) (node (lf 843863) (lf 7895990184446622285868) (lf 843863) (lf 843863)) (node (lf 1941613) (lf 792723704772952100) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 734173611149213724) (lf 8781695121958818873412) (lf 114910844559501)) (node (lf 35737416605713) (lf 7527136356769936703512) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 1008901982364893230) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 1130538761970434152) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 864776895194464284) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 139646433460296) (lf 761939) (lf 761939)) (node (lf 3391755) (lf 666609712812425228) (lf 3391755) (lf 3391755)))) (node (node (node (lf 188423) (lf 3408193) (lf 936831191234117654) (lf 188423)) (node (lf 35736342732817) (lf 7526983229984559317008) (lf 35736342732817) (lf 35736342732817)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 1130538755930636302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7674728330355460833316) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 6346391613663047041048) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 918828887084433452) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 1062940781927301158) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161436819) (lf 13087522846) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 954846692208443416) (lf 3691421747) (lf 3691421747)) (node (lf 15034097808) (lf 918833288352202804) (lf 15034097808) (lf 15034097808)) (node (lf 16443580601) (lf 6051198663690790535176) (lf 16443580601) (lf 16443580601))) (node (node (lf 31338296188949) (lf 963877535526600768) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953558553) (lf 9371864809538799108124) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 135250333098102) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 8707800028486463782924) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 8707745986390446866446) (lf 1138821)) (node (lf 1286299) (lf 1144030864524427348) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 7084324430306089467934) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911))) (node (node (lf 684626317392527492) (lf 3457359) (lf 8707908120375079010326) (lf 684626317392527492)) (node (lf 10773348927598900822020) (lf 783705508321542160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96716463925156082222497824) (lf 123157516910646) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547813) (lf 1130511268676403222) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 89619861930000) (lf 8781532981377116962864) (lf 783713206178758790)) (node (lf 61026184060943) (lf 139648178307096) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 1130531062167699512) (lf 893033) (lf 893033))) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 105563585773596) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832803989) (lf 918839882200711232) (lf 14832803989) (lf 14832803989)) (node (lf 9408965512754617893054) (lf 1062924286098145288) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 882786895388737556) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 6641512492847125954576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 936833944040112140) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888523) (lf 3375457) (lf 1107982273275625504) (lf 24740957888523)) (node (lf 819750800901554310) (lf 918813493921644560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953868503918762827780) (lf 123158993305676) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16040911015) (lf 114359611818016) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 810737553325326360) (lf 8560226100085774745656) (lf 44533509398537)) (node (lf 131404458745999) (lf 7084360455804573614104) (lf 131404458745999) (lf 131404458745999)) (node (lf 663567) (lf 1008901980485648430) (lf 663567) (lf 663567)) (node (lf 68727329169461) (lf 1130531063778312272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 9371954901322555981888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 8707745983091911983112) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 8707745989688981749780) (lf 11074183301)) (node (lf 18144022470673) (lf 7084252365015470014480) (lf 18144022470673) (lf 18144022470673)) (node (lf 12953559221) (lf 918821193724297246) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 828747553117241358) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3195253) (lf 1108013059601661984) (lf 112709673787525)) (node (lf 33538393350181) (lf 6346382606463792283672) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 7822230229749414133804) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 936838890701586468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638247921714299016) (lf 774708756574732316) (lf 8707908152260916215888) (lf 7674638247921714299016)) (node (lf 11215908654132681342992) (lf 864774699660869656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223377) (lf 819754096549871668) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 1108015258624950299) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900690) (lf 864790095440904244) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 8265006121918684200988) (lf 135801968418967) (lf 135801968418967)) (node (lf 679963) (lf 1008918475039309900) (lf 679963) (lf 679963)) (node (lf 3178765) (lf 882782497342226444) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 6493992586751244533782) (lf 11208302727)) (node (lf 53328528744465) (lf 95667175669776) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 738675560972320788) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080514063) (lf 3506557) (lf 8781587017975575740452) (lf 2080514063)) (node (lf 103915728511117) (lf 711652308840333336) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1144008871808401452) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 1130538757541249062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 864780749256523806) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 9371909843336049639448) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 963869284625989684) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 8559955857719852957704) (lf 1024123) (lf 1024123))) (node (node (lf 10330428900450345582600) (lf 1144019869408149568) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1405158271937331224) (lf 963856090486456348) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321749) (lf 1130484879457419272) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 675618011578810382) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8781695092272004923406) (lf 1138823)) (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 1007667) (lf 7084333437505344225310) (lf 1007667) (lf 1007667)) (node (lf 778327) (lf 1130534357481406472) (lf 778327) (lf 778327))) (node (node (lf 83572548509828) (lf 3490133) (lf 792723697592205344) (lf 83572548509828)) (node (lf 810742502000967812) (lf 8264952072126085890064) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869299194305118384) (lf 116561118134336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 860263) (lf 1062934734277804054) (lf 860263) (lf 860263))) (node (node (lf 26939175854093) (lf 1008895936393117712) (lf 8781587024572645507120) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 7895981166252251250712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 819750794525327406) (lf 130306960629957) (lf 130306960629957)) (node (lf 892977) (lf 936856485035114564) (lf 892977) (lf 892977))) (node (node (lf 6641530511650192507012) (lf 1597512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 123155772080156) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 105561438355520) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040481) (lf 7674584199774221926408) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 1098959680723746836) (lf 2483134469)) (node (lf 86441664234464075638292494) (lf 7526956208386795044880) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2056347) (lf 7527136360068471586846) (lf 2056347) (lf 2056347)) (node (lf 6510223393) (lf 1071941932861472780) (lf 6510223393) (lf 6510223393))) (node (node (lf 42334217707533) (lf 3162467) (lf 1107986671322202144) (lf 42334217707533)) (node (lf 8486322024707295297670) (lf 79173159288848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 14362312790) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249700) (lf 138004547862560) (lf 15638249700) (lf 15638249700))) (node (node (lf 79724190736521) (lf 107212584845336) (lf 8707908139066776682552) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 810731504132325400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778255) (lf 7896125293534955274286) (lf 778255) (lf 778255)) (node (lf 16443547829) (lf 1098992668690514000) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301523) (lf 878307491996762156) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 9371729701549977747484) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843415) (lf 1144026463994478664) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 8707800026287440527368) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 8781587009179482718228) (lf 1006706695)) (node (lf 35736342749209) (lf 8264843985735028801552) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 936833944174329870) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3211639) (lf 1108019656671526944) (lf 95118293049477)) (node (lf 59926403915789) (lf 702645109585575960) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 7896026213243641315372) (lf 7047028745) (lf 7047028745)) (node (lf 130307833233580) (lf 1071946881670430756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 107212853280796) (lf 9003074071839315427408) (lf 1204243)) (node (lf 106114751766673) (lf 1008889885857742872) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 864790092823658548) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310192311) (lf 1108016360619688046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 864791194952532022) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 954848888547246108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1144030862041382996) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 1107962482066194444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 747680011046158471) (lf 3342661) (lf 8781442895090918227990) (lf 747680011046158471)) (node (lf 87046201075363972919820304) (lf 117657408552976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 11677958190) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1044920335634071572) (lf 7315693605) (lf 7315693605))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 8781695104366632828964) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 711652312329994264) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 9371864818334892130348) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017663150) (lf 936845489918836784) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 89620801880094) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 86871887822876) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1144013269855338548) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 675614713043927048) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 116561319460936) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1144000075715805212) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 137997836353544) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 936826793187606542) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 675621310113693716) (lf 1204363)) (node (lf 85837127663781805736280076) (lf 1144037463741677664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 9371729702649489375262) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 698139315498287116) (lf 778271) (lf 778271))) (node (node (lf 9597722763) (lf 3490135) (lf 1107975676205760544) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 7896026197850478526480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115490054320) (lf 139650862661696) (lf 106115490054320) (lf 106115490054320)) (node (lf 7449927719) (lf 1098963531296833558) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 1144021517400522768) (lf 9003056039848619868208) (lf 44531361898505)) (node (lf 105015240155303) (lf 6715398552731947221016) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 864786790799114286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 1062957274601717828) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822230220957683957892) (lf 14362632278) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986667603) (lf 918839885421969472) (lf 7986667603) (lf 7986667603)) (node (lf 1024065) (lf 8707655911099364409352) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4630814725) (lf 3522863) (lf 7674638249566820237332) (lf 4630814725)) (node (lf 105014031999119) (lf 684626316519211024) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 9371810767442782191646) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 1130485979371716622) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 1071964470836232224) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 918813497142902800) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 17046683772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 135250333057056) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 89620399226904) (lf 8707800059272789360708) (lf 114908697059465)) (node (lf 3288719405) (lf 8264961083723387158552) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 954858786836348974) (lf 5436448841) (lf 5436448841)) (node (lf 65428660084791) (lf 1071984265065775208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782161559) (lf 918841537910636588) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 810733703155580956) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101239449) (lf 117656066375752) (lf 15101239449) (lf 15101239449)) (node (lf 3227913) (lf 8781695088973470040072) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 9076843000750429503508) (lf 1543626759)) (node (lf 53330676293663) (lf 6420178585559972954128) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1062934733740933134) (lf 1925283) (lf 1925283))) (node (node (lf 6346382602072256233604) (lf 3342711) (lf 7674638258362913259556) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 8264843990133075312664) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 7896071249239915102252) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307430383788) (lf 1130511269750145062) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013707411) (lf 89620667662364) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 864788446912544912) (lf 7896125281440327368728) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223377) (lf 98964368588852) (lf 6510223377) (lf 6510223377)) (node (lf 2023657) (lf 8559928836122088685576) (lf 2023657) (lf 2023657))) (node (node (lf 18143619768329) (lf 918841539252813888) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 1144000075715379228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 90170356359204) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 8560081960708442816524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 7674728322658879438870) (lf 79791760533807327459983364)) (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 12080185396) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 85222217744406) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 734172510832263184) (lf 9076861025044543668262) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 98966247473176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 9371909854331165917228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 1130533260654116912) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840616371656237060) (lf 13087637548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 7526983236581629083676) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 864791192335286326) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 8559964864919107715080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268876937) (lf 13087244360) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 105563719991326) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1130500272620437512) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 8560027918612425900046) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155659) (lf 3473695) (lf 8707655914397899292686) (lf 155659)) (node (lf 237595) (lf 112163273277516) (lf 237595) (lf 237595)) (node (lf 499755) (lf 10604216350) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 936833943771676680) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3490125) (lf 8707800033984021921814) (lf 84122371432583)) (node (lf 1351717) (lf 783705504831881232) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 12214403126) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 1130500273559961622) (lf 15906676933) (lf 15906676933))) (node (node (lf 783705509597364358) (lf 810737552788455440) (lf 7674728336952530599984) (lf 783705509597364358)) (node (lf 34637904994343) (lf 117657945423896) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 7527082325669036064814) (lf 112713566560397) (lf 112713566560397)) (node (lf 909393) (lf 882806692436803640) (lf 909393) (lf 909393))) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 94568469331996) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 8265105215404137693238) (lf 14295916741) (lf 14295916741)) (node (lf 1148555360443678910) (lf 882780298318970888) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 738671705165398036) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 83572547584016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 7084369466302363254814) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 747682759690207244) (lf 17114587351) (lf 17114587351))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1044931877552914464) (lf 7453250302387237781643)) (node (lf 88859811120685952352403462) (lf 8265006115321614434320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1015880) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 96767425511456) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 10939990040) (lf 8560172056890246201400) (lf 44531361882121)) (node (lf 131403384971407) (lf 783709906368053272) (lf 131403384971407) (lf 131403384971407)) (node (lf 663627) (lf 918829986596061230) (lf 663627) (lf 663627)) (node (lf 16577880243) (lf 1107993270875504708) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 1597564) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 774704906136551452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 963875881695756352) (lf 16577650899) (lf 16577650899)) (node (lf 3195139) (lf 8707691939896383438856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 8707691946493453205524) (lf 10000375941)) (node (lf 999903581552459918) (lf 6420169578360718196752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 86869740683294) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 1130494775464869902) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3285391) (lf 1107999865461932064) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 1143993478646038544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 712711) (lf 783720901484331052) (lf 712711) (lf 712711)) (node (lf 8389501005) (lf 882795697320525860) (lf 8389501005) (lf 8389501005))) (node (node (lf 114910844559497) (lf 878288799225069596) (lf 9076843027138708570180) (lf 114910844559497)) (node (lf 4362477613) (lf 7822284261949826400280) (lf 4362477613) (lf 4362477613)) (node (lf 663625) (lf 9371954891426951331886) (lf 663625) (lf 663625)) (node (lf 17114783987) (lf 1071986464089030764) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782210711) (lf 107214061240366) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 7896161338824648720460) (lf 761931) (lf 761931)) (node (lf 3457291) (lf 7674512144379207122956) (lf 3457291) (lf 3457291)))) (node (node (node (lf 319495) (lf 3440961) (lf 1062931982679539734) (lf 319495)) (node (lf 53328528777233) (lf 8264852992934283558928) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228243487) (lf 11543740460) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 698140415546802196) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 8707745998485074772004) (lf 7527046286980976582788)) (node (lf 103915728511141) (lf 6641539518842936737816) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 963864884029227052) (lf 13758980235) (lf 13758980235)) (node (lf 909359) (lf 1071947981182058534) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 9371900836136794882072) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734800) (lf 7896161325630509187124) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007225) (lf 6789068426640514777096) (lf 2007225) (lf 2007225))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 7896161312436369653788) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 698134917183275016) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 8707908114877520871436) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 8707800029585975410702) (lf 1204357)) (node (lf 1302683) (lf 1144030866671910996) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 774706002158518302) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 1062934733338279944) (lf 6510338135) (lf 6510338135))) (node (node (lf 79174032212100) (lf 3539279) (lf 8781695096670051434518) (lf 79174032212100)) (node (lf 88255274414894044026257412) (lf 810727102596153360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691389105) (lf 12214829110) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 936833944711200790) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 107212047974416) (lf 9076680886557006659632) (lf 1187857)) (node (lf 25841409253391) (lf 7084324427007554584600) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 810743598760230958) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 1062950677531951160) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670533) (lf 12886237248) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 10469572636) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 954868679756546112) (lf 16443416773) (lf 16443416773)) (node (lf 1040509) (lf 1071931485487104008) (lf 1040509) (lf 1040509)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 936830091722489876) (lf 2483101701)) (node (lf 1302559) (lf 6715299469142098378768) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 819742001921966110) (lf 2056371) (lf 2056371)) (node (lf 6510321745) (lf 1044920335097200652) (lf 6510321745) (lf 6510321745))) (node (node (lf 42333143932939) (lf 3408225) (lf 936849882931986464) (lf 42333143932939)) (node (lf 1035927981531652258) (lf 954842291477479440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940561512800755716) (lf 13691224140) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781927) (lf 127553751547936) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072140) (lf 819744752580083736) (lf 8707800052675719594040) (lf 82209907429036952849072140)) (node (lf 7010555477762724118670) (lf 810731500642664472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 909387) (lf 95665833705518) (lf 909387) (lf 909387)) (node (lf 13724936101522781798484) (lf 1062963871671484496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 7822203199355556839452) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255893) (lf 1144019866925105216) (lf 15101255893) (lf 15101255893)) (node (lf 3350935) (lf 8781532959386884407304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 8781532965983954173972) (lf 13221666949)) (node (lf 35736342749213) (lf 702640711539064848) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559213) (lf 9371864810638310735902) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 1130504671069667342) (lf 1876131) (lf 1876131))) (node (node (lf 95118293082253) (lf 3277173) (lf 1071986461069115424) (lf 95118293082253)) (node (lf 26941055082509) (lf 6420169582758764707864) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 8264952087519248678956) (lf 4899512329) (lf 4899512329)) (node (lf 130307900154029) (lf 1130517866685792292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936845489248256140) (lf 810737553593761820) (lf 8781695128555888640080) (lf 936845489248256140)) (node (lf 106114751783085) (lf 9371810764144247308312) (lf 106114751783085) (lf 106114751783085)) (node (lf 663569) (lf 864790089333997620) (lf 663569) (lf 663569)) (node (lf 17114783927) (lf 1108015261108060268) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 98966985834548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 864776898684125212) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 1144026463994871884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 936825693675978764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 7674584207470803320854) (lf 10134610055)) (node (lf 53330676293657) (lf 100065222246416) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 11677532206) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 792718756500865044) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154255887) (lf 3539325) (lf 9002947946860493013028) (lf 3154255887)) (node (lf 130304007577741) (lf 7526983234382605828120) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663206) (lf 828759098861748272) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004497941) (lf 878307491057238046) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 1008889887736987672) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 9371909858729212428340) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 8707529810309797806088) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 9371909845535072895004) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321741) (lf 698140414741495816) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 8781325797102559870990) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 9076842997451894620174) (lf 1204359)) (node (lf 18143888187405) (lf 123156242071648) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558540946620442) (lf 783713201413275678) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1107970729612066824) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3539285) (lf 936838887815544864) (lf 1138699)) (node (lf 1026919682631049378) (lf 7084369458605781860368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304824) (lf 117660629778496) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1130533258909286422) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 89619862355984) (lf 9076734929752535203888) (lf 44531361898509)) (node (lf 97318524510375) (lf 8264916047727113371672) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 7822239238048180518958) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315529777) (lf 1130517868833275972) (lf 7315529777) (lf 7315529777))) (node (node (lf 7822122132367603810436) (lf 13691805772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 10469998620) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1144019866924679232) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040449) (lf 7231916385199915925512) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 1107966880112705556) (lf 4630618117)) (node (lf 86441664369572614550798358) (lf 7822104113566684741648) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150015983770) (lf 7896071241543333707806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600452128) (lf 1107970729880502284) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 42334217805837) (lf 3195235) (lf 936856480001851424) (lf 42334217805837)) (node (lf 1400875) (lf 1143993478645612560) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 139652339056726) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 130852286480416) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 918841536568459288) (lf 8781713129760258621496) (lf 97316511015053)) (node (lf 1450033) (lf 9371756720948718764056) (lf 1450033) (lf 1450033)) (node (lf 909327) (lf 918829989817319470) (lf 909327) (lf 909327)) (node (lf 16443416757) (lf 1107999867945271376) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301511) (lf 94568939323436) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255833) (lf 963886874261880904) (lf 15101255833) (lf 15101255833)) (node (lf 3547567) (lf 8781587002582412951560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 9076734914359372414996) (lf 1543577607)) (node (lf 53328528793625) (lf 702640715028725776) (lf 53328528793625) (lf 53328528793625)) (node (lf 12684992669) (lf 9371954882630858309662) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1130517865209397262) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3252619) (lf 7674593222366639472676) (lf 112710479093893)) (node (lf 90673421238059478307651620) (lf 7526974227183351070744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 819749698503360556) (lf 57729796874309) (lf 57729796874309)) (node (lf 1067481769849749676) (lf 792724804284579878) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 9076861048134287851600) (lf 1543675923)) (node (lf 864788446912544912) (lf 83571205799960) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448785) (lf 918833285130944564) (lf 5436448785) (lf 5436448785)) (node (lf 9372058511608756486326) (lf 1130538762373087342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18143619768341) (lf 100066497888310) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 963856087936204828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1144031961553010774) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3162439) (lf 7674674279463350894614) (lf 1122313)) (node (lf 87046201075363972919787536) (lf 123154966773776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292319) (lf 139649654702126) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130531059751780372) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3506559) (lf 9076861023945032040484) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 9371657641756916432920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 7896161321232462676012) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017630382) (lf 1044931880975925296) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83417800140907063963435012) (lf 107212987924510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 6346391615862070296604) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 864791188845625398) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056435) (lf 6789077433839769534472) (lf 2056435) (lf 2056435))) (node (node (lf 10268893321) (lf 117660831105096) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 94568603549726) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 738675560167014408) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 1071934784021987342) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 6789077440436839301140) (lf 1335435)) (node (lf 85837127663780156267462668) (lf 139648916504700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 1130484879725854732) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3359067) (lf 1071947978161569824) (lf 13624254603)) (node (lf 1368103) (lf 8264961079325340647440) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 13690830920) (lf 1614019) (lf 1614019)) (node (lf 974951) (lf 1107970730551590934) (lf 974951) (lf 974951))) (node (node (lf 26940249612303) (lf 734172511369134104) (lf 9076843016143592292400) (lf 26940249612303)) (node (lf 97318524477583) (lf 7084333434206809341976) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 7527136368864564609070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 663601) (lf 1130533261996294212) (lf 663601) (lf 663601))) (node (node (lf 7822230220957885309060) (lf 14362894422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151127) (lf 9371864829330008408128) (lf 5839151127) (lf 5839151127)) (node (lf 8389402689) (lf 8781442887394336833544) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 8560081965106489327636) (lf 9463472261)) (node (lf 122608365592727) (lf 9371630615761105649680) (lf 122608365592727) (lf 122608365592727)) (node (lf 8389140541) (lf 918821190503039006) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 85221680873486) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3211625) (lf 1107993268392067104) (lf 81000834017453136398098436)) (node (lf 11611234443) (lf 9371864802941729341456) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276495052932) (lf 783720897994670124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 135248185573408) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 107212585271320) (lf 8781587035567761784900) (lf 114910844559503)) (node (lf 35737416622097) (lf 819738703387082776) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223437) (lf 9371900848231422787630) (lf 6510223437) (lf 6510223437)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 7896026204447548293148) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745049) (lf 1144031961552699464) (lf 1745049) (lf 1745049)) (node (lf 3260681) (lf 9076842994153359736840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 9003074038853966594068) (lf 2617368583)) (node (lf 18143888220177) (lf 6715326490739862650896) (lf 18143888220177) (lf 18143888220177)) (node (lf 4362592287) (lf 11543314476) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 1071941932995690510) (lf 1990851) (lf 1990851))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 8560081973902582349860) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 702645113075236888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 107212853706780) (lf 9076897092324469669996) (lf 14161191059)) (node (lf 105564995960976) (lf 918817895189413912) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 1144013269854912564) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577798329) (lf 8781289765007005958152) (lf 16577798329) (lf 16577798329))) (node (node (lf 31338296188951) (lf 954868685058244672) (lf 31338296188951) (lf 31338296188951)) (node (lf 1515577) (lf 7822338307344378200092) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 96767426125872) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 8707655913298387664908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 8560172038198548529174) (lf 9740205138888510980100)) (node (lf 1351843) (lf 774698305577123856) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 137998775877654) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 878287698908119056) (lf 7674674293757002055728) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 100065759117336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1008900882853265452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 1071953478740197424) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 963870381587365942) (lf 64327672045589) (lf 64327672045589)) (node (lf 2089087) (lf 8707538817509052563464) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 139651063988296) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 10603790366) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 828747552714588168) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 8707601871202370748430) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p30344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f434b8644a55749647fd47238e461a2c332529fa53a4a7c0d952a983be425a953c68b0b1e48b245ac49f11694a9602b81b300060202951c1dd212d4a86017802b1fb14a7e3a0887aa53b1a7c2d184c8a5374a1402d88c32533020494bc8ab0f814a560fb83db80d602421ecc3d908460f6a90cc27b24314a2e13e928aa5270c0c085529184fa0c243ecc2a301ea208c46b87d8a51f002c0e5528d84fa0a8c91f8080a5171a5c03182a491ab06cc4128741918e1fb21d3c74d0e9e07321d1c3a708360e8a24ec6450e8222dc47188d483a312743cf8799197907360e8801703991f9e3a787e6a51309fc0248294a50f056c0ca46dd803a031c8be46d98dba192436c482f919220ba419c86910654a1634a86b2a5070ae418a429d8d1e0a722c5c58b0bd14a0604e80dca4ff107c20c8625048d0ad623b847b056949f693e893104b2248a93ec25304d625b293dc15b039549de2a79276a4f3207c07782a2a4ef03bc3739010a4eb11c424b428b84f600d416a828aa4e7056c0cd5271813a041a937c09d020549b604e80e0a22b468421b872706e11be688991150df244428cbc20f232e17a2932c18324c949ae35782b4857f041c15f809d05fd499e3cd8b4c9bb337649335269877223cc427c8df109d499e9338add049a2bca933c25304be2e02932c60922c5498e931926504e2096c5755265a4c62bcc12c8b4aa4c7094c136826b1871498627485e884570834115419f833e09c4136826715a5497e92f826b04b20994564525fa4be2b4c1268aeaa4bf094c12f8b78a4bb027406f525b8426083406f5259813a041292bc283057e009a92ac3af0549494e2378492a4a30c0c379524f86421bca926c0670991492e1b38436a49307dc9015247883e10c417b5245809e065a921c2810d5a1992920c2a5247f1bd43dc523d82c616a42b9523b8d5a01b4158523980fe205640a923791c61eea420c8d7108148d637a88bca467005c00e8104a4630af4197522f91d2224e46f8892a45b127c02284bea457002440988e10f4548a613d91b5051d489e4708876a44b09ec1455223978a2dec12a8ad49487085c521501f83c607740f4901ea44328941278a30947308c452d4a2f947228bc0d78a24a43f3abc73a81e303ae382c0358e909ccf399c6f781d71bd5399e0f181dd1ccd487633684d7095d486e3e88816a4330dec33780390519485e1f5881f11c2214a90ac15b032d484e23f847b0215039e315847f0f15038e071800d01cd48462aa825b025d06e623b81b88eab1dd431387550f11483e1048463034a08da906c20908ce03cc11c520b88e648263ba87470f110916107824489ff188c90344fb89f6171c27f52078eea11cc3c552058b4a1ec44024dd984da099c12d8ac89b5b12746d6878f1b5512763cb879d1bb1126e5b7879d1695067e0cf8add04ca2d2a0cfc25f04d62f320ccc199001e067a04ac49d0832126a049c0950016024a901c06b01251ea602784ba8f4f00243d487a6a4031afc27451ff813e141407051fd8eea1d1c3c485d90e55469e1a791a68fe7237c3f951fb8d0212e28fcc6830d6947de337828aa3eb0a0415851f385020f1415947e788f21e1a3d6c81b02ee1eb43f351f185021aa415851ef86ce0f528f6c04f033521568e98854a3d700740e551e991c222f28f3c15b039d1e363ba878c90af231c42b51e585020ab28f1c49f04fe014401351e1871a0e6421b45158d0e145425c51df8a1a15828ecd1d90d651f8e47187e2a3bb1eb446851db9cc2397c2f451d9a3a622fa8ebc68f00a212f28eac8ab10e5474e4718814a3a30f8457e51c582ba10da40ec04d0736066a3d7c7af10390c7601380a78426029a18bc31d062e10da400d1c51001473e3d98806a39b1aec37751cb85020ad28e4c15b039145a63029168a38f115c11451c591e222b20c7c18f0306009a114c6090451470e305822aa37308348dc51c188a212628dfc56d0b311f4646b87d0a37b0ffc58651b7841a46da438c17b10e21f9646387e49093180c28e47b78f6e21228ddc8e310d922664788898911b1fdc45747b38f662232416c8e710592276459889c8f631ec444d51b98c1646de228822aa36b21cc455881aa2d7182c8b551b3908a237c3fc47878eea1e1a8d8c20f042604128d7c34b06822a1a8d6c6bb0da946ae42288df11d146a632986590ddd23b632386490ddd1ed63da88eca34f113c24951a587f245b28d1c0d7045546861418285086d467e15e82fca2f7207c470886a88b7116c8bd519d8f661f7c097519b90ca1fde47387f6a3330404123519782c609128cac4a1094617a2486c90f121a009a8c9c56b0b09464622485ff22cd463e2b585a4a31b036414882fea3171b2416d518986ce461e15e8453086d461610385ff0435460e5bd8aed1842460622a818922c545fe0798a62a2fb08ac1138455033545ee1b283b88373083c0dc8244916b1a2c25f46f790261bd6470881e82171bd432886f68213042400a810a907b1edc41e47a58f4a22d432248f5862a23d441cc8c9107120d64788834a2f3056c0135177841e091a472c8e711c945d6431917391e220028b8c8f7101322cc404516f88360f528b6c44d092545ae10680db22d3115c11547b58f6a1ff28b3c207016208748b2c12f0fee239c3ee4229841a062c1145163841a08a28b0c4e50a35) (ReplayFast.packedGroup 6 0x232e0fd9300917348fc03d48538b1217a213ad0e904ea4b6a1e1c6a50d6909d613a83c31f2a01a47fd90e910a609d41e18f9500da435c035906f075a1a8c13e80691ff6014c874875d0ec643c487785a30e421d1446c88c7104a0a9c29b830321da4bd435a43c384ea014c005801b078643a426790e50ed21d743b18681259a12fc87190f121de40ec1d185bf0b62079c1bf88b91666435c2d1807320dd22e60f3837f262109d6874876904e9214e352926e8ce312141f64275a1c643a43ae876321e243bc34f8721261e3e5413a90dd261a40ec1bf931521ca1cc446588e111a6214c35486a521ae43b41d7867090a71d8c877837f0eba43c434f92d121ae019c1d7827d0eba43c43b190ef0e4219dc39888cf1196231c47088b9104a234c32282a70ce21d0c35b830321da1dfc3784275a1d21d8c877875d21e209d486b86a9262509d624387210d3e019c1d78085104220a440f88e310c2238446688dd101a214c3a1874507d20fb42cd85a306e60dfc0ea906f2076056c02092ff258a49ec943819b021e08bc10a8575212e1cbc3c88274a62743a43ae90f10ec643bc390828105664c341d4903b06fe4c4c39890e5262b0114340922d0b7e0242398c6770b021cc2989d0e90ec643bc1e1875d21e21c8434f88cb11c2234c2618744a61f43bc87890e3078643a402d84cf21ca1a04966903b03ce0dfc98890d70d524c3a988c3af242e0212987c6b521d11f5e47087d691ab016c0ec8157076e168c46a92caa61b07f498052cd8d024b3239ec0670e794c2e311863ca5bf001c0d852cd8b224b3242cc8f110b2105a96bc3b725bd4b16333867716774b5c91690e4878743a41e187691675479e36086f29ab709f49624b3ba3ce01ac0368d5b21ae438c83783ad0eba2cea6adc06b1ab5479e7ca91e721c6014c837875d0ec643c4877869f0b460ec494e872125bd4c160f09304a3cf01cc03790d71ff6425c08c91e6a6131964379529f8b460ec494f53078b0231fa982c081247e4c0e1d692caa5ff07f4020808ca3bb07bc0484b3b87b24aa459d43c387863e54874876925fe07dc871875d0ec643c48778721012200a4022804121ca40ec33b837f0b0212c48ee8730a5ff41bc87192ff03aa076c81d93018082024297fcd5b012201043b192fda076438c87783a306fe2cba6add06f21c61d743b185b903fa43c487783a32076168c1bf8d5aa5f7127c25f52f9a076079484b473da59602141d4873d21e14bde3048226a5eb192437947e984622ffa321c8e10fd10f0e87483c30c854bce1d682a4a5e314642604517893e145a977c6410c7e168c94e83b125bf21f496f8744a5af16442c992d721c91ae61c88389086d19c63ae876321e243bc3c087210e850f0e1e192da810b09f404243c380b61d74878867121ae0ebc965881f11c21ee435c43bd877a0f0c95a52ed8246425a975c31f23e14ba632a8657004d4b9e1818106a5cb0edc94e92cb25674acc43e46718ce247c418f8ffb0232425a28bc04b0a3212f2283c5170a0e17a239ec5ab039d1ae639e92c7010119c686e812b212d190e87486b90c8618fc3ae90f10ce2435c96d8059075e0a9440f88e10f721cf403f52e3890e0fb296bc67721dd19c602d86a905021d74878867121d6190431f873d00fe4b5c3e146718ce21d8c87752e190c2237296fc8ab11b547768ee8872a4ab40ec0f190968d43027409b8106810b1a8492a40838d761b5a000c083000202121e3c3c705654b7601884b08d7343a435c91e721ad4b6635d86f2a3cf016c39e875d0ed201fc87890e30f820ebc4558827259507c60f891e68d731ae496c90e8a5b71da487152d1a5a247c296cc6a90502016c39e875d0ec601fc87890ef0f861a7c39092d790c2237496b874307520aca96bc77f0f02473487652cd893e4b3296ac7f710054b4e1628436a46f48dc43646b9a1d61ae487452d1a57e0c7c967d0ed0a6e3fea966c04f097d4b2e13e86a305494b0635491f28d73016c39e807f0f86218446e86b921ae1d74878869f25960ea43b190ef0e421d0c3c090ed257e4b02965c6b921ae1aa445bc28105651ae602d873d00fe1d7435c473d805200c401692ca8d7343c4351827d0f761f0c3e088e310c222ac45b887f104e132415282a30e7a0c0c32286b70d7243b435286f2a59740ec87285912593127c34084bea48309f40f083ad2482020a963c1e9212d4b1618482a2a5870c0c08652c18e2a437295fc32123e14af61008092a57711fc3158244a4f309f493c52b991861aca945c3ad06fe485c94552b78016006c345858f097d4ad617682e1086d4ace4558826a5631c3487552618bb6146a3ecc2ef01c213ac28c90e5006212ba334c00b002a19a43ec435785de0d5a3ecd0eb0cda0bbc87283578a320382123c6690d6508fe0ad859103360e2490a8221044601cc86b86a300de3fec00c8015093e3b3c765822f048e034406784c10c96192491e823f086e0b1c18187d8847f00547678ecb047e4982123c15b0b22066c90a822300de005424f8ecf1d96091c247823f08f60d5c06d84c10c96192491e9260a4df14dc87642479d96091c312862b07f607445384323a12e043c016903b02b600c4872849f254200a47678ecb0256046486e8ffb013a009c1428283256210dc11e832324dd4ac6176822125014abe18582a2a55b)) (q (ReplayFast.packedGroup 6 0x145a04bc2b10cd21cf413e81b303aa09d434a86a11d9e3b2c159903b097e41bc03588cd21ba1d0c872803b0ec21d9c87890ef0e5e160439083a9096221cc43588ab11c222ec46887a310ee4ab439884c90d6e1b84386837302d6166c87690eb080200240e7848f0922025c0118161086e0b8c18d82c6897f0ac42be873c877711d48c442b1836609d487182b1099a439497c86a1008a127c87181d50b2212fc25d864f0d0e0eec3f642b18e7a438c0d982b125f11ff63fe84170fdf22cc42f47eda55241ba3a2c37303351cf686b82810d4209d438d870121ba43b4190923a8cd31a8413a866b0cda43bc95390e489cf09f440f8877054a13241d4859b039d06ce0d982750566133487285910d4219a491643bb808201ac046815b242a009c068860b09ce1482191c3bb086d0ace35080410566435c15890e30afa4a5483742b185621a840fe82750d2a1acc45e88e1103e08fc837806b02b61cf2159c6a100da07f402088cd21ba022c09d8f9485631a8413a86670cda2cea0d9c6a104ea0acc26690e5254e43bc15881b321ae40ec34a874320de055c19187210b460edc3a247d982760412159c2b10366435c159906f0afb09d434a87610ece43c487787210b464b5c94e42b3a0760ac435082750d2a0acc877866b0e86439401d8581096221ac470887709921a843a190e504ea1d842be90f107521cba3a1c04525291cbe390866b0d2a00ec2c084b110e622ac46888db0e5e1e3c3a1457d8b361a841e3c06b0402073c007929485671d9c15842ad839e007408341b38d420ac40368275040206cc2668091008a43920d9c2b120761a8403683c721e20a0413a82ad20de055c2d1929d10f6231c3f681b307524b6c159431f8d561aec33242b1a1c640ec13a86950d420c7c26690e5254e43bc1d1837f0afa07dc83781570fde43c4158928b21ad0ac63508045050201b4357808f056220a409d87d89053425c87190dd090a025463d47ef8e420ec42d1874583661d1497087ee8afb40ec87186a104ea133487292a721de0dfc1d18afc8af301b4048431fa1c640ec13a86950d423b34764882920de07dc44890e50cda0c7c86b9235250a00ec45f88bd11c623844368877095e12c4264857d0af21854270889b8b9e226c2d25235810a234e91a86b2863f1a84414906f03ee01ac469831f1f2b3e547fd431f8d4201ac09d831f0116466e006810691a7425c87190dd090a234a7cac281259e14dc15886ad21d9224635092a725f920a6871903b0d42055c94f90f11052435c03688910d5e0a0498b48dd812a3242462c281056a0902448c8cd21b920a613a92e525164b1487847c185020acc15883bb062d1b7630586dc878f0a041e346a19f2a09d426a80f08cd31a1c958464191ce22422cad19b0919162e2ca858a87a3160425843238ec243c2123c27d054908fe13e869725e503c67ca82750d2a016c078859b099221f443b88ab11c2230c3dc92850cd619b487790e50b1e1f0411f40f1848e3e5402d82750c8241bc33490d70d4203c41d492cb0ece20a48778861118a233a11fcfd925424bb403f40f1848e07e40e6832304fa3e5402d82750d2a233486e83d11ff64c0446e88bd11c2207c93c82a300fe03c40148031005a439481d823f03e1237613a88cf250a43bc33690e50b1e1f0602592d08d43091c13a87c310c22314467876721dd19a6123864120de0ab646690dd05020f1403992cf0559190632090f1048e3e5402d929d0b4621dc47087b925460204583802d03fe40ea320c761048d0f4603781f124a90c8e13e8f9500b609d434a88cd21ba00040408029006200b495090e52076164496888bf117a238c470886d103e49e433482a31ff60c0c350424787a2435c8718f9500b60c8c3e08247115643c441380848647438c7ca92c721c60f4486b864120de3e5402d82750d2a0c8c00088dd00de21ac7fd88e124f123767ca805b06460004040800b0cd24a82123c27d04ea1a543e187c110c222ac462882705460c0c12390eb0dce43b435592d88c833e5402d82750d2a07849829241075a4c0c01480032542043c410882511c6231c43687ed0cd206c411780ed25550f468718f9500b609d434a83d10b36132443e88771156238446187b90c8243c494292ef261d190613a86951f2a016c1e8859b099221ec46387ed10ee23843dc887911c621b414090e30b561abc83781e1254a000404083a900524a8433482b287a3438c7ca88cd21ba4c4c837807307a243c4988828104ea1a5446288dd259e4a1415882ad0c821ab41d4926b0e854c4e8718f9503c24c4c87885a319454c4e1408f9500b6233486e86af262621843e18001010200a4018802d2542439481d859125a222fc471886d0cd24c5e96782b0a6271abc14082750d2a231496782b100e23fec29b90ed048e4b64875530fa0de01cc987531190c21f0c987d2c706454c067ec92a125e3044403f432380b60c8a1e8d2cf07a14b6e356870121d949ae37190ec87a301cc14083d124d54b3e18f87d986424b3a334c10f119a43747ca8275002a19a43ec92b0a5a3127c13a8695250a091c33392f121d54b163ac90ee864700041918080a55f09f4957526f8b9e226e44d88df114543a634b8d5a91b3027c2f448d3812a2c02467c66b25090f1e35783c68f8b14e404d888b11ce1f12466c71b04e9) (ReplayFast.packedGroup 6 0x434484983d904620eb46148a99048211ec0778d14847f486433791d8824304848ab8147012609e487b823f229619ec0909157028e4af489c92b120c200ec1bd828d1026190c950901b00be07dc868909304620eb491a4279a562418411f914b007604848ab8147257a44e4950901b00be09f40219295212643440ab83ad0462133491a915b0fd61a0c3d3829901320ba47f5423f8242455c0a392bd22720a7c95890612542406c11f90f704ea1a3c2878743245a3fac84983d9105243441d68113042e292a11fd2b120c204848ab8147257a44e4953915f06fe0114950901b00be00e433c828d10261bd411f915b0d021eb404b8fea847f49e411f806b2125048614f92a1203613448ad8279257a024c89c81f721a2424c1ec8121091208c41d68a9721ca297a13cd2b120c24a8480d810f028243447f586350ed244e40f2848904f213ac27890ed22954ac6950901b256207f404952b38a5a406a958c147255b14b48ab52aba3a60a32954c4eb0ac149e6022808d03aa4a9c97f81f724f14a8609d806925424a6c8a552a182764a840148043008200fc87b90611fd619ec3d652a58e32455a3d6c093257a07540fb913921a2424c1bd821702ae1eb414652a38fca2062950c13b253f01a4047529b808a023a948c3df07b20eb4645528d8b26066a93cd09320c24a2c8af526b831211543059162a4ab0c940834745807a12c414685750e89149642683b88a3f147c2e98524a3171bd491e881f003a462a91ec6a300ce48ee37a92e705450c060ad830124f5231e19588c690a722fc8dd8543243916362c68852a46b055c0ed81b0a41b13ac36951ed82b647b2901d1bb095d480632886d2a3f711c424c51f78d4a4b628d4d1a90ead47ce20e822aa3d3018c11f51d788de125a8e1c47f0c5645da8d3c66d0d65468e301851aa33322f4942518b8752073a81dc18502cd3ffe33586b291e300dc4784ffda0763ff403288d1078619f43898ffea31319dc258517da2fa310c0d28d7ea2fb06a40d38c28a2d306a42644ffda0763ff48b3c71900c943d62c892faa1e32c0c65181a717fd43be1378c44a1db011434084bca1d7176c31e50e988a2458a872c4710481438e1b48166a1bb01b404750d78c16089a464c06d1191425e1d68c86a0df16fc97d503b8a5a019218ec2430bb20c72800c625048522d60ab803301321e9a2cbc59711693fee35486b4863b09041218423084a176c0b3831c9fb318ac1244f9589e212ba767c67d0d693b3602f90e89d971a5c1514ec98e3a1c2c87a4b3ba566207a51cd16f092923c6278921c91cf1a1c25e48e38182009a470c477102318948bb42798132085c01980bb04f220443e948df8c0a115411548db80d607dc04648d78c0a089a468c52d0a564002466c6230c0618f2464c321118f1ab48fa48c58cda4a1245dcb4b15e6093c56e48b380be4a42455c059251922a626a929a914f08348be48a5888e459a451c20f11892286224918a812f127c04b44e780e2139a045c0690115227e02a90e8912b01646ad4723893e1c8a448c06725c9221e0339302910b09ec8fb421b840e086a119c209046508e610482389107182c8d1477d8eda1df2147c27b051d0a2613d8288851b09ec146421d840e087210fc207043d0866103821888b70f8422d423b841208ea11bc209046d08d61048234854f09f415342a184fa0a82151c27d054521a623d91988f071dbc3c1409b90d2026a405c86910151ffe43487fe8f8f22cc3e3487d91662252430c8b3110d1f0e43087c28f5722ac3d5487b915621f23eac8ab0fa91e8e46487a290ef232444247df91921f7a422c8df10891f8647387e08f93239c3e4415991ce0562439c8e71105216e478885a909723c44254811918e2042407c8d7101d1f3e47187ce801323840044645917619122e7c8a90b9d217e45185ce90bb22942e7485b913e173a3f0c8a10b9d105e42f84168f97217420b47c990b6105a0acc7e102b1026e3e5809a8f8f1f2404d47a38f8e026a004c7a300111eae3d5800890db196436a4829841a4bda40fc06725950ad614082b4853b09fc14e428b8cea0a2a3f7c4a324791fb625092008f531874906478b893e1ea23c4c46f234d145624f85148f0b127c8fd475580e647ca39ec6a923f11cc6106916882cf08440b3472b8eee1caa163c283058d1cbe3ba87848d6f1dd43c446a18eea1e2a157c281055d13a625084e8844b08341124227841a089a116c20d04590a6e13f829a852f09fc14b429984fe0a6225dc49f0975130624f84c086e30a141b84573894615ca14ac27f0529090e10782428493083c1244241841e090225ec49f097912e624f84b88cd301cc960457d80e24baa28bc4790ea9039e3ba80e684eb127c8eb40978a1e12f2032c517012e01847fd86a100ca01ac76582752406024409a80450082425c7ec90e52076085c2668b8f16064bdc1128ca108aa05cc63e45178d4207dc03241b5836a009a273c13b011d0c0607b8026854b1a5c13e88d305490bee17d841d0601019604b806520dd022e09d808a897f173c20b87ef114d0e4609d92bc8637047c51c42e3803a0372158c6bb0da506ce34a84e723d24a1204bc1b303aa1a8413a8ecb0562025c26690e5093e011446690dd257a1d0c048814120de005c84b81d7207616448f684bb032e0e448e142b38d0e))) (q (q (ReplayFast.packedGroup 6 0x190c03f802b1fd521560d8914b22ba20641768f531e9e01c498b931310a94c5e0288a42a6271a043218feb224643dc17d82cf18bd4abe02785968c87012c04b41b1a2ba1a6c0908fc300b6206417691231e9a3d44018807f0a5e14cc29587bb0f721efc8dd91d30dea489c32188570d3a132487e81b121ee19ec97790f1896212bc2fa856b0ce313f4101c87710b906c603886a902423f0c02d84c90b363d4c7a78a43009a22dc83083a90ce2424c0ec8157036208bc8788769040519c63548071116e0ea47a98f4f1486013483081211f8619a489c81e70ce2434234ec69d255d206640c901aa6231a0c1c9829a87d30df41f452df82423f0c03f807b03ce41849668f95899e452a40cc53722b91c1e33d84ae87d319e414642ed8e0e43dc0908fc305da3fac01593110ed21d8c89c915f06fa19e414688191036215c94b8f95259a452c97e83e89f2b44e487b915f06fa04847e190610746079c57e83ef0b821e8464047e98cf63e52383c1211f860bb47f5870725be1fa2987d15f0eca44e23f4d15d0d3604847e182ed1fd600ac988807f0f7214dc37a901b0afa43f437382a28e0f1c1c173868302423f0c3b491390fd2452c02892cd05364bec830858f03ce0e8421187870b7e4c3a3f4c121099e3f0a383d15d0e0e1fa487e530386ce0f5a383c6830532013402892cf22ba1a74830914b05da3fac98881211f86079c1f487b90dea0a8c181831320361c1c42ac52b22ad1c1e09f835a87d304847e1802b099e0202176c1211f860bb4014802f07d243da176d303262204847e1885521fa0bb43dc8d1501010bb68ae869d0ed244e4383814526221bd497082a321260c0c189835b20360ba4176806f057d21563f4915c87d721541f5531182423f0c02c805521fa15f480d52a3a54605ea987cb0b0f1e2c32982c69d05454c0e98092ce9a2b04847e18d15099e012c8a5530182423f0c97ec1e921a14be614f91392126425e1ec90968e0f455c383915ca5ef1a048a552f380fe48fc15152ed83c6434296fc12321a11fa62be87e887a30f448af47c182423f0c0f081d922720e4c8304317871e1f04323829b05320e1c16f8317086e0efc8f2438f85ce0e3c14a52cf8ed244e2946c2df086d4a2608c90d09a2b04847e184d3099e345291dc1211f86205e0ee90d087d30ba496242f185e20ba414c92890c8e19241c387c1062e005415782c7077e10da178c38f05e1048609083e922724b3c95e4121902e424c7f583e92272080409091232476455c049810f027a406c868809904624a3403690fd25b71a8c45952b38ed2456a946d23b22ae0fa489c82010126434409e901b021e205c8498feb0242448c465809120c2010c02e90f6a4770fa489c8201251a02447f5812122460114021914b21ee0bec167923aa51b01a495948179fd61d0c8a5803700d60fa489c82010242448c4658093252a4184087804321ee0bec167867b25de205c3e8923b22ae04f480d90d10132085c05c523b8a7613c428f8c60918301a409a809d24790fa646090fd0d464b6c8ad923b21ee1a0c1f4523ba5be4b6c8ad928d0cfe1a048af914b06fa00f4146881310361bd48ea923b22ae132c2a084aea51b4b7c090912325da455c91d882123a64bbc7f5803f0286025c8a5803d25ce0a34830837306fa07f497f915f002e4a32977c035059e489291dd2df0242448c46090fd25c2424c0338d5b203604f491d52ed82421c7c89152df8cce0fa487b86790cf64b7a1f4c1212246230487e804325ca0a6c8498373075a4b841f48824a5d71d8c8af52e780760dec14652e580864a5291dc06700d607dc0909123011a00340148043007e43dc7f582cf244a48ec40952e180c60eb412352dfa2964a9c8af52db82424b5e38d912290bf1614449885e91834b5c8ad88c100da4c3483092e118fa4b6c96f80910c8e16fc91684cd22954b861bf837b22be43dc021868d05354b7e03688b723ea11d4090912325ae456c46083df25b64a541eb90d1083612142498c7aa5b70114021914b258243da96bc06d0242448c7a98f4f258e1aa4986931521ee1d8c45b9061229619ec01e915f07520e04146881907d3215c24383e891834b5c4608a978ec6456a460d2d7254e452c1b9806d0cda4b0487b8043099a4a1446088570122048489181d5152e0fba960c66d25814b5e03683df25ae4c341d152c1807a1334960828ca5574aac45f52d7a2be0dcc036812122463d4c7a78043258e456c3358695012207542df90d1090a0fbc42b88c10d6613348a5868f24594b46229919ea59f04d40a192ad20354b2e1848c6e83eb01ac0fa8090a58f010c0368a42a58b1a0c14c52c1a3a622fc942405d81320b3c01a805d04f6055c10b80b900121f32958c05d0fae190c96f80f4a54321d43d7828c85e30bc414a52798a1e455a68ad15722961a0404b4a97890a4342521c6a90d0622dc8fa829b07760a624cac68f0535264e5588a33034e298a3f5c23114c9048609090fd1192457495087e98a6e406a3d6c68f05310c76174829884f33fac83090d1044a044c521412182424ac48308279028e05048ab90d11fd60c7489c82011606075c84987432296147c31ac4f1193d0c7613c90d1256241840f2814102424a8480d89951606264c043808903ee0c743f4909284f3048414f92a120364af489c809303ee) (ReplayFast.packedGroup 6 0xa748a58031239201fc3dc86f504e643f413c83a9103d09e615083ed04f220ac8bb882b062204847e1901b00aa0a748a58031239201fc3dc86f504e643f40d8862b0d464a4c15143eda2720c440908fc32036015414e914b0062472403f87b90dea09cc44f90fc854344e418881211f86406c02a829d229600c48e4807f0f721bd413990fd036209e486881e907da3e5484983ad04620a845748303152d3e561f682790362484c4154a9788fe042a1f6c1b108ea0fb213cd139062204847e1901b00aa0a748a58031239201fc3dc86f504e643f413c889f910e424a415c31102423f0c80d8055053a452c01891c900fe1ee4913827321fa07342cd86a3099109e60f982788653114424b431182423f0c7ca829d84f209cc87e81211f86406c02a8f4d1ea20a747f592cd0b22456c54b90f7005e0c3c194807f09ba49e43c5430f8cde00bc34b80550f761ee48e986f5110a0a3444f8ecb048e0d94220830f0622216441582da952f09e42cbc04f0d1e43d214ec29d22b609e4027859722be19ac13990fd0d2e04847e1901b0222026402a81b10b224bec25d86470c921a3c27590f7152e208492882a2952f04847e1802b0f9e474c05d83e9051a085489c837303fe06621f7c65326110a76966827984e643f4351901b02423f0c02a827321fa41840168a972272079c13c810f00f61ee437a87bb0fc6356c891829d22b60fbc8a591cb25594a260248298a39704847e181e7005a05148688feb042e4bac2c0837f02f90fbe14e915b0d020f0c0d8429d82423f0c80d9061152e44e413990fd04f2015401681e7021e01ec3dc86f5048e356c89187bb23a6486487b83ef22964a94347805102423f0c016805503ce043c03d87bf10ae1eec3f187cf028a43447f58217013202e405d82c909d60a7426083e1261d0fbe0908fc3152e44e4830802d203601540f38279021e01ec94b88c3239509e60908fc320364a24830827925ae12040908fc3152e44e40f3802d2036015403d87bf10ae4c8c87b83ef06e60dfc8af868d052d472e26d91a6853b01448e5829ca6471efc42b81211f86079c1bd83eea61f15d40be51cb86e60fba13cd2d720c204847e18a972272079c016901b00aa0b2422791cb22460ca403d87bb23a60a2487b82e904f10a261bd8288a5af4b5c33381b1261e0f0c8ad530f8cce19b4337866b229643dc987915ea5af4b5c8ad906102423f0c54b91392643079c96fc02d11514b5e8e5912320c204847e18a97227200b480d92df0f721bd41af830325ad4b7e0908fc300aa4a2496f52d784e643f40908fc320360154967c6a30545472e83081211f862a5c89c81e704e643f4016901b00aa046c03d87b90dea1a8c6ad4a97952e41828e4c32920352a5e0908fc320364a243b4915b04e643f434b81211f8600b480d8055152e01fc94b88c3234e452c35986670cde19ac87b915f00a24c4a0d1c68f03452a5e09084d51f850ca609092891f850bc6026931084e74b5c8ad92cf152e4b5c8ad81211f86406c17891230236015499190f7005e4b7c3dd87bd23a6203c1f4915f0652424c0f0932106e60dec830859304e60662194c1211f864bf419447458cf61d12194d32321ee406c0d886ad05e2448c96b915b26420dec830815b00e604847e1802f00aa046c96f87bf10ae2a5c97183a9239647240e783290c5245da991d2d70e7a456a54bd2d722b62a5c8a5868103621ab435a4a9783aa4b5c8ad81211f86406c1789123023601540d88031152e457c33b932322724c9487b807b0f76474c146838103fe4182992c6ad0d060fdc1fe88b700160a6a991c1211f8600c496f87bb23a60fa439e90f684e708548688231090a09ca54bd2d7152d4c860908fc3005e046c02a931f80f61efc42b848707dd4ac611892b0930746ec0908fc300560f443e7829705360b2402880b9229619b4258817502da260c3d343d18cce1a3c34683d122950e6e026868d07360a6a98ec04b09754b5e17892d6a63319bc97752f78d1e014426052bf813e1fb268ac6c1058d0fb623c810a85e306c419086ad203634548ad92bf001601cc157924b05e21efc42b92f70de6042c3608479259e0ea484981211f860f7c0f083d707da106c1b3848105360d641af82ff028a4ab297bd2f50361492e0908fc3099e4bdc35a4d15a03604847e1924b09aa0bc60908fc300aa4bc47f582f121ee00bc68a42f183620c8435681211f863d4c7a782e9009247d414c82f100e61a3c89c9093229607840188080a49706c419086ad1ea63d3c98c90f723ea0abc005810b0de611e432486c105320a6c173924aa63319bc98c531b8bd2057c2b95319a52e230c0908fc3262f135494252f1805601549785313872a0a6a987c58f0347014497d40ab84f6015c01588bf117a230c8e99227252e2214264808100fe068c05587a6a5474a8c14652b9a52e4ae28aec12125da3f0a68ad28900fd215633690f085db16443c541b1a2ba06c4380915a836304847e182ed224606c409590d090331a0432141b190320bb4891915d02423f0c7a98f4f00b606c468a84cf1fd6452c01592cd20c221543dd87b923a61bd434e90fd00e24c5c87b82cf25de0a2433c837b261d2156966906102423f0c7f5802b25da01ea0d8d15d0d3604847e1805b05da448c0d8914b0d02215487e830b0a560a8c8ab8827252e)) (q (ReplayFast.packedGroup 6 0x45fc80850619ffe3fac2bf901b168630cc1298aa2a037406c12c82551465406e576826b14c53ffe22784571fd7488c7f58261049e2bb27f5cb43049630ca7e1c62503713e563638c3e9ea711b41fa84969ea311a42358c16907b11ec41e47e38fc614e27a6c16f04352ba68d58384952f11cc24c45c98b9213f24c1c19122c523c61fd809489f702dc27d48dd86a622ae2378498913f181487444fb894e22743e384fa840715ac10184f8913b11042fa80b7111f05d410f483d81fa204240ec4fd0f8e087a40bc0fd06651fc647683c28fc7473c11d47cb907a223a3e3c8770ff51f1602180908f47227447b463189d217a22bfc0cf045515ee3fb87f08a4f196436944e388da0fc48b6448387ea025220bc605236d0fb6302822a87d702d4075833b047248441e8c7df100d0ed633d92ee873707bc93d439987d20df41f5439580aa046c03d4223808e067410682230bd10b3613d87bb0f72474c37a9227244a207c26482cd05960ed41d981ad0f961e9c27187a2871b056c0f981ce865b01bc8bc4311a5de049491c42e582ba0dc2139c5931039026e271809b0f8e223c2e784170a7218c42418276836319bc01787bb0f72474c37a8885051a3b2c22082b9036106ce017812524724c620d8c69700b23b2c123836508c20c5441c87ca82ef11fc31586b68243118415c87c9106e0cf418a40ab890e2372003c0ab22b606cc8ab81b10d4a09cc14e90fd02ee04847e1800721ee00bc02c86b50cce1a048a5854f00fe150490187ba836706c435282730d6a199c32488ed03661bcc087832d0aca05ee31186b6815705dc139800721ee19bc0bd806f21261c648ab81b3021e158494284eb000e43dc33781b104e60a7487e86a302ee04847e1802f117e02ac8dd8feb095e143c8a5417ba54a001c87b866f02423f0c0178273036206cc087817b10264894164834922460c941ad417b821e04847e181b104e60a7487e80590dea48f476580a102f506ce0bb81211f86001c87b802f036209cc14e90fd00b229cc03f813f02721eec8918feb23a64bba0bdc303000e06c4139829d21fa043c1a1923d224602741ad835f089e0bfa0bbc1211f8613548ad81b10d4a492a003c1b102423f0c00384d522b6055635291f8800f055400392b282ab04847e181b320c200b4003915b0d0606c4139829d21fa1a8c0bd80591ea63d3c89c83ed03ce020445587bb06061f8c172801d001e05540b0810d05360a6411e837308a605da172c1b104e60a7487e86a302423f0c02c81b320c200b489c81e701021ee491384c90b361bd440f83a90f7646ec1f6800722b605ec0e782e522960aec97542e58d06014483742bb8b0246220d9c00722b61a0c0d886a502f604847e18273053a43f402c804d26220a6c89c83ed07160e5c0ad81b30f724c0415d80808367056c0d88273053a43f435181211f8601647a98f4f0dea489c40f82a309920ea4181859b03a608f48f38436800f04847e181b305ca001c830804d07360e4c8af829b0cd6149a003c2e5036606c4139829d21fa1a8c0908fc300b200b404087bb0f721bd491382a309920c0c003839522be19ac45440078c2a04847e1802d23760f440bd81b104e60a7487e805901d21b7c7a68f51053600340288049020e452c7f5810f0cda12c447889830ad6001c46342e5836606c4139829d21fa1a8c0bd81211f8601647a98f4f07da0c44830802d010222ac3dd87b9252e0c0c8dd87e30dea489c46183d1103e13241d4859b1ffe457c2bf866d2296014414d829906e60e341cc82e5003a15ec11e81d285cb04847e1802d04e63d4c7a7810d23c608f40aa8177a1a210dc0bb82e5042e3faa2bfc1211f8606cc1f6831125be41822bdc00d0142478414d431182f609cc0908fc30736056c8af866b11520aee018802b22963fac04e91e2836704847e181b325fa44e20d9c1211f8606cc1c992ed20c106ce0ea923b212606cc8ae9060836705ec0908fc3036209cc14e90fd00b201340ad829b0cce06ca0bdc1211f8609cc0379093102e09cc03781211f860c448ad84d507da06c414e90fd0d46424c02c87c522ae15fc1c99061005a02043dc86f50546055c40f846102423f0c26a80590726418401680810a521eec3f1839522be0dcc0bd857b057515fe0908fc30622456c005829b0cce149e347914b006222a215dc1211f861354351805904fa09cc07481b10dbe3d347a8837307260e54830915f005a02043dd87b90fc61e9c37a817b05461c742bf82bb0a4e0c5441e85ce8f8b04847e182730622456c26a81b1053a43f4351806f2126016444f8827103e1f1400087b9244e13240d78a7301f22ffa463d1bb00b209f4018866d0f4e12c425784e30bea14e4415c7b310b91f160d88273053a43f435181211f86016403790930622456c26a889f104e0a8c40f853b04fa03a436f8f4d105602043dd87b9244e13242d081ad0f4e434427182bb02461f12415c12110563f0a44fc1211f864a5c040882b806200ac8a58feb0f831a3c32143ed836209cc14e92f921f90c460d88273053a43f4037909300161a0c14d83730f821da489c82a1910e0eb490b429d80e2231a13cc6970d6509ce18881211f86406c02a829d229600c48e4807f252e230c1398279234e456a13cc76904f109ce13c827321fa1a5c9594279862204847e1901b00aa) (ReplayFast.packedGroup 6 0x4cae2668eaea6531a8c9805327895e48dc03f53258426083c195810c907f474c41f5323a6120522975c213041e4baa988c10d23b54b5e98892d71c654c4616782d31da54c3e987830d06123b9a987c5e70bbe175c2f18e450616476a984c213041e0432961c10d1c9126ee20f843105fa179c10885d704264b0c77d8e2926123b1416a89bb261e148a4ddcec505aa084410989bb09ee3bc4987c49f12f6009a984c41f08620bf497cc21104264be2980c213041e04348d88303021e4bca97ed23f00fd4be614c827f0c9a009a4ddc211042626ec4de8026a5db0844109897b12fa009a961c71525854b7e09e91b0a587107c21882fd0422084c71992c3004e09fc76982cf12f54b0e20f843105fa4b7c7728e330426083c24f8f1d006e1a8c03392ed1da60b3c33d92252586204a976c64d05314b0e37a8d5b05464b0c72e52eb827a040a96fc21104260a04013864d0e2a38cc96f82991da54b7e167897ca5af0b4471252b3834e08d25aac27116a944ee05b821c8f8f14fc2f780b7043a1f1c89d52ad8ef21afc2f452a58be63d32949c26904de288a0e2c1c1038a009a917c2c30665485e24f84a10a3544ee2f78480a0f311dc31481c704893fae2f982671f6506ee31481bb04890b7623b81c304810b6616e840705b13ece22380b10439305e526825114c12d56133825b16f12ab689d84cf1f6505765ff815d04aa2ab43ce8b5682bb305c5568feb17fe4a4c5aa86051686094c551815d1b1a157c06888d71aef18f42ed85bb0a421474027916c906717dc396877d245e464a0aecc1724962ffc60b8aad25262d5431184eb02ba33647f58605041a082431e853b0c3a1b2c6ca86d90eda11242fd883307da106422a86b71a9e2d0c3a7874d074e1d846bb917d07c641e2419c6cb09c21dd427580a909fa2204444885b106615a45bd85e91a3a4afc90b529384ae09745a14b559b2609545aa4aad982e2ffc2e0915704ba2ab232cc6590e7149ee23e92798e9a189c35b418b831620a20c4c455031149462b5885aa497365c3c78d94a4771e746e252238c46485e23e86a0a42718148c052118dd20c52901c0d1044d479e23991c691eb1ba447a8782a3c31abc15751cb8e5a0e128e4c45121f9308630f846b0e7e30828e3c44d07f2125a8dcc33d05721b2c05b82daa34f42341189012a07f3f7410b903ea30711cc24b4c17982e2ffc8c191a6a35311bc1a98492a34f0ffc8308473092e114465282510f362f6a0c4c189044941868308dc39b8a1e6c6e151898d120a628c1c5c1182d1f8e23386e70c3a138407987e2a2e303cc3e5c3150f9614e23d5c447113a1cb43ff88ef0f55448e19b8498a1df057c674c7250ae532fe2268496984306bc3c191710475305e6108bff02ba2c0c1298257197e29cc2288f5311ba321c6378ca508c6069415c833d0b6a328c30c80f30dce305a669c87d062932fe2288f5319a633a453f8463034a105c2da88dd01a2339c65f8ce50c3203cc37384e10a821f8a80dc46f1f2b0fec24b4c4580e6479260bcc17062930866108bfe98531d3c35b4c219606092c5c74c17847621f6404883a908f11447a9484381a246e22e6c3851086211c42c887d0b9a16125bdc2b9067a0b6a3d5c6cd0bf61df2240c4e109f90ef6310863c82bb0ef40ae848116f63fac80d8aed21ea43ba322c7ab0c892dee0ae83bd0b8231143cf8c4682bb0ef40ae8c4694c7157c318415d877a05743c78c4882bb0ef40ae8b7b1866113c2398a9706aa125c531825f07fe2bb22aac355093105761de8c3318420ef42aa8aed089e15fc531826d188a057462488ab1ea2305c227855515da1b947a985bb0b6a30a4620917d1886185c2b5873f0f061e8c2d2455583aa08542aa83732306308630288e9988a1e6c6234555a38e31046108c470e5a469c8918a63184245ac61f91c7188217d42278445231223a40b491630c0a31142aa83ff012a0ba41778f950ace01941bd912e91d317d447451a7984245ac61f91c7188217d42278225188e05a4222872d11d246267ca877c91d323a444985850ad616e46215123889e0d5406791230449030e06580c3004d45fe2ed8520a2f314748b6c68725f5457e1c289938f6e225a1dec99304ba0ef4556c79d1b81264e5568993168617048ab515d8b76363a8adc4e109f1455e6c9879b1b29452e35682aea1eb115c87a51398ade059a87bc7ff112d43d6302857e955b43d487b8aac956318745585123830e113c24c842505fa0bdc344829aa1ef0d541c4415d889e2a5c10684170c0a05748b150f5955a43d42e090f708e6113c87ec3ff092d43de6e1825b156d43d61de90618f2a4182455c44f069e22aa868c4e10a71149e3258526877b1704556438987fe02520aec44f0eea11cc31192b50d6e125c393815d07120ef41b84fff96aa1e6c5ab4aad93262c0a527c0690219264e0ea82550496095c7ff8993155a293c83090f50afe434287ac60521a31e3c5ed50618f1e3702558c0f304752ab67f590610c0a364a527c355149e2a5c6e14a4f86aa2a5c5ee80cf082d264e129824b149e095c55981d51ffe18148b582551546264c2b0863c950f473c29c49938c4618844c98a8720de07345588ab715321cfc55685610dc61504845908921271aac8d4506f88da0fd42494a87956e2ab41a7810b0ac21b8c0848a870a82)))) (q (q (q (ReplayFast.packedGroup 6 0x147431a84d1136f132c78c4635841e057431a8ea8935f08441098045004e26bc4db4f41859e4bb24dbc20f02ba26dc1678ea2935f107c21684d122da3b442c78591059e3d0473a83a5070226ba737c0610d76107c2188d5705ee39ba984c431084e4c225e9c71d1c5e2f4c4f853018e3a38ba781c41f0862355c17b80610bce175c24f864d0cb63c0a783c52d1ca1381e2968e1a9aaf05ac109821123c6179c2eb851d015a074c030820f1aae38ac265815d1c45355e109821104fe010c01391e30d12355c021820d1d52381c14d83931ce2085c4a54e079d52107c21384931e0e264624289909aaf13c44cb416b815a0184108820d084e084c1078ead02d609fc3448043004e0a6c4a589650496093c49491a5132105ae71680ad03a610c420f82f700ca0b3c0b592ec929b08341078967129a092c495416b841a01047398217170d02b621884270426083c0b58d571c0e3cc40568331021a14dc72a40ad83a605ac77580ad0d52381c218842723ea4d341994e07a622018435d81d31dd605ac05686a50de6355c703805b260210c42139351065e4ca476f535180c2074c775816b015a10c420f8bd30e7a0bda988c16b1aae381c0e98eeb015a01842188211083e084c2678bd31e2a478c17b53018422084c99291e3264d355e38f81d297a719f48d649f18a5638d2256c5e70862177c21385d70bc6084c1078331262105b62958f20815b179c108820d0bae084c7178e0b1e5600ac9a884d300b615046ab82cf1da209fc8f1851d1e322f4c4f889f3015a009c0268e7502da1eec03f416da3761e9c0b684ac9aaf38bc7058f2b26a2150402d84d30056179c108820d0bae084c9808ed104fe478c28e8f1917a633944f98027009a0a4473a8d5702de05d403e923709594c062a0805b09a600ac109820f0a5601fc1888f3d0f7618fc3e7932d1cb24c04086832b1dc14d960ae8ea88e5719f421685e30d7619943b2875f0e554d8e03f923f0d3922e602c88b90d394c8e0a48a6c82d73bac99181d302d61c2479e53619dce4d7e29b8e44a6130cc4984534f8cfa480435a5327805600c4715532383a64c9c9a7816b00c219f4218842726463fec198535d899e3aa2991c16b03a64c8c9848a6d23e24c3a993c16b1c261c240e9521ba43602f246ac7091c2505ae03086bb02d639bc46a5325805e00ac7124f0b98521bba46ac06102d64d1477581d31c5e382c78c802b11aa3b441da867b10364a5c267831125e2016472c93251dc12356344935d0d3f083c349416b80c23bac0e98431083e0b2417b868926ba4d7c9b0816b1c5d1a4e0ae8eae82d7049401582130422478c78c868900b61a7c3498d610d561ab40268f431dc239d446a807f1d221ee40b592270b364d0a34fc12500561aec9938f430d3e016c108820f00fe1ee43de922710821bcc94e934306063a442cd834d039607e475784851e154c9e02d812500561aec3ac8f410cee1b4c2759326a6c31d7403086bb0bbe109c35b86a50ddd4d7e7758061083e10c417b8e0b0d4a1a2435a535d842608448f1935d0786382a9aec4cf07863c629adc4cd1c054cbe9978e72a6b314dc72853579c564d163439344a6ab163c25c53538e3a1c147985351825a0494716534f82560494711534d82a646c29a5c15d1be54d26709852b1c0d4d1e35b86eea68b14340414eeb8e36074a357c6af0d5a1aac77546af9eaa1abc773534380b613229a0c6bb24854ba6778933b1de9074e0e98ef725d202e49a084d51bf54d0602284cd1de14cfe336866f1de2014476252e9a5d2074c77b806126764cf677884cd01714cee34393318a1a12f2974cef503a61c6477b52c39d9e0182781c51d0dad39be33e86d49ac3084410992e897bf392429b8efe937714dc72442978a563bd20e9c06103a63b3a144cef50a5a39220e9c431084e084c10786a50d523bfc1988537258505ae1088427085a083c0e581d303f20f5205cc20f02ba3a9a030c41f08620bf44dd80611df638a405c8ef100a201140b58ef71bf6135476282d518bd05ae0288e29009e107c21882fd1d8a3bec16a8e6f083e10b43b18f03074a0e043bd8cd0817301847148efb1376107c21882fd0bce175c252867309ee148c0b582d51d8a013473780431bf61294014820d0bae178c14484cf095e21bc43a87d10f860a5c3468f030b3216046b08bdf016205bc05c4289808637ec026841f085a0a2426d8ef70ed21f363b183a08513013473780431bf600a4257886f10ea1f443e182890172048c75340b980fa001405c80ba8513013473780431bf6078c753416b8bae179c252852300c238a477d841f08620bf427b8c608173085c75340619376107c21882fd0bce175c38a8e330512148c78e93311c1e010c96b80611cba4b7c797808989e2132c672406180863b4c33d827b008239e4014820d013204540308eb3042e291405c80890f9a1f545668009103605ac14753398252017299bc20f266b057475953318e2a26ec1448f1d005238cc9988ed3009a4cd438d8f38a66b3c742678f1d1cf24cd43dd91bb05761d8c7a55335824a4cce02d807ea66304941da881b252e016c267807e851338cc0148051008a013c96b8ed31c1e39e409282890052016c03d81e31d654cbe02b81d900f50a2671987bb23a6489498c82890cf23ce478787651e954cb604c81150179) (ReplayFast.packedGroup 6 0x3c743ec8f2f041a109c216820f1cea024c7198eb30462290410b8e7903f63c3c1e983ad14bd164e02e8f1d0fb23cbc0878e751c66044c75944a580ba3c743ec8f2f094a043c0888e751c6512960308053041e3acc0ee823100f61ef44078c070f361e7413b431ba66e017478e806100da383c26a8f390d023fea05dc6f505450176107933500ba133c707405d894a018400587d91e5e179c218841f0bae01a4036806b1cba3a542668f3900ba4b1405d852305fa051c2b040bb8fb23cbc759820f0286381c18d8efa80bb3a543ec8f2f1d6608c47728427085a083c02e8e3302864af478783d3075a2fea02eced31d66084420f820d085a017473c81fd032e06542c98769073d017608982310fb23cbc106820f00ba085c77d8147148101860308f1d1cde3ce4266933680c3243470780610176023a486c061121a46c472e490d8426084405d80611ca238cc7378f390222135448640bb9ca238cc109821123c63b4c01a8061008a013c7078e7914fa13ac8d88e5d0132044402a8eb303c6085c03d80bb0fa21ef240ac815243129f60278e79008a383c2188e51083e084c10891e305fe3b4c0308e33041a10b48d88e5d02223bac3458f4b074a0e045248a7d016e2a42775c2130422478c76980451c1e013c73c8e511c66018420f820d085a4d547a583a507023acc09182171491018672880611cde3ce43ec8f2f041e051c7078eb309aa0572728ce6f1e721f6479784310422107c1068213041e3bac0a181451c1e3acc0ae84db1e3a478c025850f1ca13bae7378f39041e3bac99a4e75809639d2775c7d91e5e13542668e0f1e3a00fc73ac50f24b539be3ec8f2f1cde383c109820f1dd6018473a8f1d0d021ad43528f470a6e397409f81049dd71f647978e6f1c1e206478e8e75841e39d2764ced31cf23c3c0f3807b0f761ee48e986f507d202147a587591e9d39d626793349cdf179c2eb8e6900c2051c94d85230ac139a60a1803f011d1f663ec852d1cb9394617c80e49bff01546f7c67b007a48e491247d99bfe3bec3ec8e33026e083c6f78e35864a04226ffcdff0fb238cc29d8431083e0cdc17c8e35026a383c759820f09a6057271ac5e7041a175c10980e301ba012c28d4e078092083410982e9028203726ffd3370fb238cc0248dff1c0e383c26e84d91e723c7496692b70d06385e20f842d0ed20e8414d4e079bfe1f647198049083e10b426884cb1e723c7434192c521da4b3495b829b01a64af41d04dff8422084c8f184cb1e3937be2958f468fb34cdc3ec84d31c1d1f662968e5d0152084c10780690fb201821e2c073078a47926f5c61f04713586005810c9aaf1eb47694a6794ce092c52a4ce59dea3cc434e8ede985706bc39f8e9e94bb077445c4a4b89aa3bda523c1d3099a394246acc6f01e62ffa420c52d0e57179c2ef85d70bc6395429591da823f0224005811f1bd201c452e841f08621cac17e8e0f1bce37e40378def258a37dc14588130dea221c40f8dff076e1d7c70b472b9bf6235452e8089023e37a408a872b0d761a9433e8dfb0de646b4164806f1bde01c46fc8dff110e208c42083ad085a109c1e9820d041e0c0c07d834d1496291c52f472b8032006c352872a970f19f41e14a5d9bf61c6c7054a47849e37ca515c3d3075a31aa08fc089023e01cc6f780e91bf6083c0a4831b1be5047e0748dfb011210c42138df9065e01d41848de7022a083410781491be6291c52e8217049637ac0f98a2a822b047c08a4129985603ac68c411f8112047c7148123022637ec0348e48823f04ac094811f1bce01a470d411581123a9c7118115024a38fc0348df293e3083410788ff1202093c485416b807a19ec0b583b4935f38ac2668e2e935b193432780268c6b3b5429b8e4283a71a1c022933081133bac04441bda6563aa2044c0890c6a38bc0e98431083e09fc00882f71e823b42044c089135902b60fe8090811318d471780ad01124b7c72c8061086208442138213041e3abc4d782171cea01046b0802725b225941978231049622dc7488929037a0e6a4d7c6351c5e02b40e984310422107c10682131296009c02182f71da20b3c5c349ad935e10c42138333135926be04492df015926b631a8f3d011202b497585371cb118d604480ad03a60184218841f0bbe109c33e86b50d4a1aa43538d6106621e3402192eb05ee4c3c63b8c5b0dc638d41678ed482d746d4257408982d6022435680610d76177c2138f0b116d05b63828e34811326b40e980891e621c147954089815a05ac140863500c2084410980890d12010c14d8d61004e22dc27189af02da13c44f849af8bce175c28e820d041e255c4b989dd049e26ba044c1d3015a05ac4d68ce5050218d4218841f05ee179c2eb851d13e202240b64ce58592381c6ab8ce49c0f010c97c4d57a6020b3c7644ce59c5a0b3c0324bd38d523b3a4d7cead0a563ada4d6c16b0d524b0a419c173106523460b88e688c6b0844109849f008a009a0b5c16b0c6a381c21384310c6a0cbc2f38f03083e355c17b816b015a074c2eb88d1135e147478384f1135a0b3c67249af884e10c41978211042601146b080270cba25fc379930e935b14b472148d18422084c2658f07008a3584013865d0de64c3c4d682cf11a118d6781841f0862355c17b816b015a074c03085e70bae2f4c9848e6f135e)) (q (ReplayFast.packedGroup 6 0x174102820d0426016c34a807f0f761ee48dd91d3244e13243828de303f206cc79080610a32221416480e483671854336871d036612ba0fccde30c2a02a4102804b00923c8476a866d0e0e1c740d9c4e121e106ae28985191e29025e02e8029006200bc3828061841a084c79080971da9002600480011dfe01845ef416d805205b2030c071052e04e48d84009800210c4213833100123bfc29b80611c9105b6018802f1de23b1404bc519010b0bcc0724061841e0a5c09c81088013002402c8001015208143828de300c2002c014804900fe3b5418784ac80c31c146f1805901520174102820d04264d4c2898e3301ca04e41798e5f1daa00bc187807e80133b4c76b400181120024038800100c23b9476b406181120024038800100ba3bac0308085005605b471440858112014c08a807f0f721bd476586e70112014c34b811500fe1ee437a8247244e1eec218842700e20cc403780e9001601dc02e8205041e3a646f184c90c2a167c0d6810902a614ec99d88c71e4101860448053022a3bdc7178ee11e7a00ac9b1400180ba3bac08a808900a60024038806f00ba1aec00080610016021438d8e28810b017435d80e9005601fc3dd87b9252e1bd491388c3012e3a0c7658303121a3a7c46780851d3a1d9c74440978d2a132430a853b00ba1aec36f8205253a167c04b8ecb103e0c0c0d6890d1bca231c99d8f26812f1c6c76b40619c5e3b84748802b0d46224403f8f430f72025c486400180ba1aec044800900de01c40d5800100c23b847488891121a3d0a030c0090356000402e86bb121a0224004806f00e2014c08a8061005601fc3dc922703661c7476f8e8f11223cda0d9ce85253a3c12000c08900de01c4181808900a604540008e2f1dc200ac35192f280030224029811503660004765871d1dad00060448053022a209c94b807f000200ac73a41b39c5a3b7c01592fd1d9506ae26984d51e5501867178e211c4e38dc26a88908013002404480530016045403084d5035601cc0d9802b00fe1ee494b9227118614d472481f90e0a397a0fcc0731c76392436f871d03f114d604480730a5a14dc0fc871b1d0907e6029805d0d12006494e88c503f20a7c357805d1e2a3cc479b86bb0e46233c79a41f9853e1abc005801b00ba4cec7908f270d761bbc3a3924283671a5426a805d040a376c70d8ec90f761ee48dd9227099214c429a852d1c5a4cec99388551c5506ae044800b00ba06ac993802b1c3614b499d8e2c8357109c218832f00ee022403a869509aa014c08a805d0bce177c2eb85e3041e01fc3dc86f5244e13242cd81ab1c92391434e881f23b60ea435d81cd0366243473141b380fe1ee437a808503f239320d5c4d50d2a0224029811500fe1ee491384c90b361bd42138431065e01dc03a805d041e14dc0d58eff1dae1aec40f83a9121a0734782808503f23bba0d5c05d0bbe109c76693610d76042c48686b681eb19b425740838d462252030ce591c5e022408a800900ba002c52585371e7a014c344806105920a62030c05d0d76026401587cf00fd00260448053022a01742188427041e491c9928eeb00fe1eec3dc922701060c0c19782a9066601cc0048ef71da238bc72c8e9104f60c4416780990f4e18fc5fb81ab0991002608a808900a64c9403f87b90fae489c9238695099201847218e251d02026407a81ab035e26240044061822a0224029807f0f72489c34a84c90fae1eec13d80611c9238a474280990f4e06ac07a40618cde1a5402e820503661c746ed8e1b00c24d5c7164eeb8112002c26a8a4b9496134c79540838112002c03b805d1df6020c525c4d5099e4cec78c4083822a020c03b93230c6a04540448053264a01fc3dd91d317be1b9c19e88851e79020e03b8efb264a491c0448053022a017435d93451dd6292c77b8ef100fe19b43dd91bb095e1bcc275864701053bae03b81152646491c08a807702923baa77dc115041e053452d8a6d01e6392472c871d1ca93bae19e8a6a9dcb3b84769c7051dcd3b2600092f11ce91f3e3dd87cf241a02f2759c3f307fa0732737c0491cdd3a5602885929bcf379c0898df29cf304340a54e759c46077471041198232048c70d49b7936e3caa737c68905e60a6272ec72b0a5a14dc7984e51841a083c728896f04ca251a728c24d04b2254a719c51324b5385e8d8813502760222707c0430b25381e92f92211445355e0cb83a4935b084410989ac98170844109865b0cba009a53ec52d1cb1243635586f28fb3194436a459385d6462205dc68d2625025e18180ba80c3016c018807f0f761ee429a85312376489c878934280bb1f6479780610016017478e9337012e3974034806f1c1e3a5426a8f3910321a0496692b71c664bec73c8f4b0b2600ac2ba815703b23b4c18dc67907024a8a04bc31b1dca4cdc02e8f1d00c2014c00587d91e5e025c74a806b1c1e135479c8819259a4adc719802b0222164c3b48ec88b274b343408e16894b1da41d0409780ba3c74030800b0fb23cbc25285931c1e00bc0158ed31c661a3c04b4593894a017478e806100161f647978431083e164c0a181471c660bf401a8d568b27164c48644a581d20c6c772805d1e3a018400587d91e5e10c420f8427041e12947078593121a050c0a38efb065e0bf475983090f5a08c496b8c0a921b068418d8ee500ba) (ReplayFast.packedGroup 6 0xa605c80d900520174218842703a603340d5808900da01a4197814d01e24cf20a6c069041e291c095c15d1c7d03c6035806d01e206f49658ea481e31a54107815d099a26bc76d80f11d150366014800100ba3bdc70580b901b203340d58eaf011238bc036806900d63b8472c8e91022b1a8c078c099046222ca06cc0290002382c02e8f2b01b2083c04482b3136e1a4a06cc06914f902e6005803f0111021601e80d880c30aec1c092a08053017433e8ffb00ba177c21380290d761a943ae93468053017400084310bbe109c21685e306620214014800b00a602e4034806b261e3b3c35387690f1a0f542d68060819b050c71940b9800201741068213023e384c6fc82b30d3a380c9a488210a26474c07282c905e637dc04dc03d0cf64892014c00100ba0224014803f02da4d22014c05d011219f40008c0b0da6144c01440859bf63bfc0668eff00d226ea030c20f17f231dc6388c2b18d500a69848bdf261210c4213833101124d24987803f0422084c4bf8981004d000602e800117a60174000867d07860174014806101e210c42138331000201dc042812b05664b34044811500a6026c0a6806f035a209c94b80b9005600b470e41ad89a6339205cc4d3265e3a3a04dc20f021214dc395408580ba00a403080f101724cec04281ab099e026a0d5c10f1c66045204dd359261201bc04d40f1899e134c790933b1e61026e76d8ea91e422974745406180020184015802d01364c9c9668e1c81370174030802f0062026c1598ec6813739bc02e4085805e00c4106821326764c9c76385130109018602d802900ba0834109853500c2026c99d85131c6604e4072810f05920bcc31a8def0a5d026e0308535017200a4000809b1cba0174737828101520844109820f00e24964013810d021e127c078805b00fe1ee491387bb237608147988de11e2a019434d87070cf61324270853321e103c602d810f00fe1ee4913821304220a04013852b1d6e107c3ae8f55253a3a643348f112352264204dc0a900b610c41028427041e0cc431f80f101d24c24084806f021e01fc3dd87b90f7a1bd4913880f0bce3394264852b0a52378c7738e9904fa4b3c40f81dd0b3e0c1c18283b3035a06bc04d87a681e31cac42081f91dbd018629a80b900ba000433e86bb0d4a1b4c36a851305920bcc078805d0a32144c35286bb00b61bcc18181ab065601846f78f071e29018609680608357017428c851309d6016c34f812d1dbe06ac967917b0e0d1a7e02d807f1bde1ee476d86f5259d03c602d807701e204b403f87b90dea14b43798e4306060cac9678ec28c7f1a6c3518ee68a6b017400080890a6a083c0ae805b022a01fc3dc86f5017219f431f8ffb26c24c3c967463f80b6045403f87b90dea022403885e79d6e1a7475245358032006c33e86bb0d4a199437785df084e482205cc0b900b9036625791b5244902e601480b9099e134c97440298016022402580291de2133c01480b8819b4c244dd402980160004218842700521aa406c80cd066647d2297d3591e4112b604b81e72532206a066c00b011246c406580cd0db20172187c26904ba2b2214bc25115a50366000800b0112017433e80d8805300a4005808900ba000433e80d900163b9c984935e8367109c35040298016022402e80010cfa06cc0b6802901b31aec06c4029853e00a400593090e5607e602c829f023601fc3dc86f50a5a33920b6c00b02da02220d9c00b0112012c095816d8a264d3a095c4cf09a63c5206cc6d301b21b5204bc67b25cd00260048a2d02e22922004c17502e6288a000c00909aa0024000805d0566133c78c400980121a7a030c11b1ca90026000805d041e00240308097005200c4017802d025614649b2412b841a084c07282f31d8e39b434385910981025e03b805d041a084c095871d02da043c06f8e3301ba06cc16482f310ea025c078416d8e3a04ac02e805b00fe1eec8dd816d036713ac07a81aa82db016c03f87bb23a646ec02e80a9041a084c07282c905e622140b6806526763b1a095c05d0d76002c023812b036613ac06681f9237603d438e81aa82570124023804b001602a416480cb03f246ec8e988851d8e05b40958ea283f3016c108820f0f7621e403f80810236075434a84c90b3646c40e58e3903b238ea0d9c049008e012c054820d01c6043c0d987bb266506ce02e91d3036639c4763866f051a1b5c1c086851e4906ce8dd816d8cda081402d869500fe1ee491384c903661dc43b98ddd04f61e92030c05d041a084c02d806102da01fc3dd92972376474c46181f9052e039499f9284852f13ac28985191dea487477841f980ba0b2417988851d8905b6106821302d9018602d805d041a084c0878061005200c406f85191de10186087805d041a084c03080df1c66037427585191dea0b241798ef1243a3b1443a80978f5e2212030c10f0d2a377c0548205041a012c024933f1de23b1403080e305922214409881b244e475426484af09c218542a1885480c30174289854f1de90026000805d0012043c0308eff00b607e4014809683f33bfc7198296812f1a546ef80a900ba0814106804b00923bc4762852b1dea144c07182c9110a204c40d922723aa1324299852f10a90186087805d0bce177c2eb85e3023604b438291db1e6238cc00591b08013000400480970152))) (q (q (ReplayFast.packedGroup 6 0x137c2914ecb8d0a1b52764c39d1c6e0a62763c6890da91e0e39f87829d8b1de49694ec381da153c6f18ea88387070c0df80269d5f3a7c039832e9d53118c46249898eee2622752c34918c93a7e74f83329d474a0406e8015058648bc74fc32f0d5a22da525ca4b1c9134560508d1494970fec5254e9d900a3a663f981ea93e31d1c22a820d0c1649ac39586dd13e22152748ce3725120e72525ccb3149530a623c8c289c6f0e7434683a0949738dc64c43d588ee0f52306c2b90c19260e0758982948f17ec363877c9307291c4c148f5873e1a24525461b8c3623d2747c79d17993a2e03781c89d13172c2d24e8588d203bc9084e8388d24842714c47122ed22962ad813290bb153c452460d8dce217218ac46722e620d411c83150c1a38a271bc10f0a6a0d6c04a4d459c6e3512740c46708d2315a3fec2070ff90b663fd882f05b139f631591948af7150c2bd4e758ad614ce30c85328af703bc09741ed8af607b2738c5f91ce139ce2fc843d1ce305c410d4e6f80d201b41974e6d8caa196c3774e63802600940cb4e5f8166086272ec44b076514d665985351caa11cc64c4e598896461272ace2f1971393639f81a91f052f7e2318bdf118939266598c9897bf201c3ef8bde8a6b32cc29a8c9897bf03b45ef453587f61e246598c9907f614d2722c24500de45da721c453031a035411245d98bb20912716c06b039114d66598e2d0a6938ee01f808c8a6b114c2498c988727114c1c382e9072614d23a8c6090ea138b67168cb307f6326271cc06924e138de3c78d469c5b38b422984969c67212c3fa42bfa5b20afa717c78f197538b6087835e9c570d9c3a783d49c531b7c3504e2780d6073a712c333065e1ab4711c06d116d1bb623e86ec9c431d3c0bb430583420c1270ec1a50771064630481909bef187c90742ab86ce37dc1dd87770555386e58483e51919334e1b4839e948f1b9466942ab86ce0eec23a87790555218652387fa8ddb1bb437588609c2f1a943324cb38f3a32e20beccb318e505e621282fe800705f400181789c27117c4624e0b850a2922701c5d122fd37ee2f591809bf31de416084369bef114c1498735073d260e30f8982836b06dc0da422d81b608b26f2c73b02ed378e8ce8806996730144488cb29bc3119c11c4ddf81da38fa6eec21106d2461a53ec10114f9224607584671121376e41787fa9b0f45dc04e89809ab701cc8fa4cf18c5606e2672c181031a009a635c61d241d30b63fd80b3148d22a62fd86cd115130ae8b987a897ef191c97a48d582ee1d3c46a4bdf8a9e04c2579cb69035e2bca53ec0ff004d29761229197039d295659e8d87034e30b2525c39f0742013414c47338d9233c21b5c36b0e6647f2524c369004d22560768c0490c3114c8c391a106d6199242ec7a908ce334a418c33b057211242fd86cd016a217441888611129291e43b8894845b182c11649f18302009a4ddc34518c90cc619889af066526468b18991045526de02492c4935f01c445b4991808e03824c4c36b086d260e0758238930309148bb806f020d25fe8ba848c870f114c1c3928c91ab18ac23f8177048a45dc3a6806f0559233e00e81ce918f1e7464c47258e4a1992462c0ed0c3a08e245ac177121a039a3c6c62b08fe1e320c8c191045922ce37686648d27182434948a9816a22562a1848090bb1b3442e48918c3208e2441c80b0a310c76024831c8e8f11543a34869835e186411b475188a6064406d822c8e9317fc7d942ab8cca1d2415583d48e931d243a8866490bb02d416d485588aa458a1f5c46707d51f1e22387c69083016492046dd801a1b72419c4710aa904ae129812a823f19e408f480f888a20ca3f4c26325491f5e13892928f9f186495947bd88863d323d7c13f24a90d5e01a87e88417012c1ab405f80be356a0acc20b02b11eb60ed928a8f4f111c34d421d88960872383c03d0e0d1e9603392ce857700ec15d439b80d60e6a2bfc4570afd1d1e30489828e8b11c4408472b841a220a391c20f10d108a622882288d5f01443d6431f88e6481c18f86b68d3f11c40dd469b8bfa44ea349d163045602740c7463f8bee05c4225821a8c6b188c23c86b6887710ec1a2848c8bcf17e47d943b38bfa0eca0c4c0cf0311062e068818a8a6b17541164533a40a08da297c619034e08da294c3491149146627085f50b9d132623890fc882b45dc0ae421d8bfe0872183c47308fe30cc23e8d1d02ba042455180eb060e0d7c7f844138aae04ba205c04f0b1645b2204c60b04550ece059821c8657187435b872f08b21b7c5438238860f0c1c1a0834315450c1e8d78d1c860b11fc7ec4289882a104c42e42058816102442e41f9805e19bc45441bd80b23b2a0d6d1bb23a61d120d5c06d262905b601e867b09610536035815b03de073a095c24b04ae295208cc1191c46044471f411f87020a32078c3ad05490366037810c819b08c45fc40858cf6021205cce5113e1018633d803d00c100a60d28e7c8003000402e820f01b200a408f82b326b64d2a014c0d900ba083c01480b901120acc066815d1d5a14b470b8e3e819b13442668f14817303640148069041e02e472a84d1025502e606c80290172109c036843100d20cbc0358053041e235402e84cd09a23c5476f8e8f0d0e48b4159827d1d9a16447168821116a39ca05cc0690511) (ReplayFast.packedGroup 6 0x2de2187c26f061d0a5e12b829695e71a1c25c4a71884610641d24a6d86d20e92535c043011d1f5e4008236833f18b43eb819f149a098c5184a1796aa305c134825d14810d161a28a1694b711541068a49a342292421b4a1798da29ac62e4345868a285a19fca5b17fa0cfc5fc440981a21022535c33b14e12986316926314d6095c1378a6094d7289412e8a30942f285c5364345868a0cfc62d48cf802a233a50bc33914d5225630c81af0475196620c86b6882302dc36584108aab11cc227855486330d548e042cb8596337a15fc6850cb21b4a0bece4902fa395422884731f2a3954239817d08a212640878e5502fa083415f845108e6314418c8af307fe49e40e68a1719fe22547f643198eea042471a8319246644543c34c5187ea2bca52ac6c9101d285e50b8a548f93118c3e444ad806212b2579ce5502fa11448c14393872610da081c1031d15285e6288af2857f05f415f8cdf1c911c9e3ce8a16857f395408782bf1a290f3623f8e2124f2073a1e4c6c7101d0e4e1e68726857f39540bb80e70d5611fc315817d041a043c22892752386391434d82cb1b5a0e4c15f42cb82ee114493a847f0c5609141e48e452386039c10687750e4e10dc18292b5044a49e40f8417d82fa37ac0be82cb1caa11cc227849707fe33c242cc47310b1040e00e801702051c968ca87250bd1345634d835e91530dc421b472782c21c9a165cd15059635c40be42cb9a2a0b2c6d58e551b4a3454165847f03763a3c13288a89bd732641328b949b572fc41328daa8e4f1c9c1b84dcd8d360e2268ac17d1a2a39546d2810f071236b634d835a9b4b33c40be4d938e1a1dec88e488f888617e44474d73840e08245c042278c16061c1134d719ae2099412c8b809ae32f341268c389a2b2e541268c0499ff2c241298c0499e32c2412f8b94845b115c116478388ca1e0a659ccb31ae121361b2884c844f035c1134ae995d21df25bdc17323251f26402884f16f5110615c84410f91337e22891fa96f70d941f18e1c8efb11143be4a3987c60e121bbc00d003a066a16bc82d0f920ddc16b47338e6637343658cfe8e671b1c399417d82fa39224ddc4e51219219638090a6909b110c432886885b3007c00c810282fb0b64455817c88770f8c1dc417d909a2e5465c85ff05b2113c72a843b190211cc93c849702fa0ffc40189bb1611260e2278f52909b31cc4c18c8d08c210ec6408c8d1caa2e5465c85ff05b2113c239862b048a06841b281770e76125c1ef83ff07722c2442689bb8fee1ef24c1ce211ca90d2e1a5848c91df110c43491b31329231e23287830e7e06a493448c5803a003c06f44138686104a288c3430a211e0e30b878291431b8c3738d4690cb05d466f485d8c8e1bc242cc44f093120be07687ce8d37039c19291c28a23119c4c1444988360f5a208cb7b1bb61a6a1c1c46d0e9e28e21b0ce990ff10c9e192835c860b0c9c68a42d988762e5465c8c65190217fc2218fb30fee219416c83df0596301418289bb1932117c246430585960b6465c8c65180a2e542ff8fb30fea45cc75483f519190b2e65c88c718ca11c416c8cb9172a17fc1fa8449060a0b2c8e180e91d4a2172165c43b190232341b283df172a17fc6328fb30fea02c43b68443040e043c65d846507fe2164584816f07060b2c7e58d7320510c1624885111c5d0b6665c8b950bfe31947d987f522e60b6460283051c263262182c2d9180a32e46328095066e2e542ff8fb30ff620bc3fa91730162231216cccb90876320408782d9137632641b090a30f260f841f38cbb191a33c458442d999722e542ff8c651f661ffc47787fb105e1fd442580b1087632042218095066e36946c9878f11421b246468cbb081a10443be82d906fa0c126d2cc6519722e542ff8fb30fea20d463984490572025419b8e211d0a32ea462c8a1081a23126cdc46b1189364e3c78e21197535ee341829a9ae7011c751430582ee039c39d8325060a0ee24cac175239521a622185f902ea086a422c46310d10e0e22283830e910b6605882d90e911ff60288994870705bc3fc88450705112621d8c8118ca31cc65c8c8d172a0d9415c84490e9211843b687fc99bf46cc1c24cb38f1e35ca5a5c1711ec522ce37588b295bb002c0cb4a4b802a002c07048f58042004c06e453588d637aa21dc43b1c9114468e1847b1966126221dc3fb19721e7456e88f50876292c23d8dad238603a4765853513760d9c0878b4b06c2144247ac10f0a6a3b2c4dd88f51c3532ce19280e696972f342a7919091eb292c21d847b037632cc454cda50986364a2b3cec900860e7221dccb908763922288cea7149614d422a8ec511ea1444854443b949610ec23a844d07e2125a288c6c918c910ee72483fb1d9610ec3ce8d7a88773b2c66f843b08aa2b7429a8ecb1376159c5258dad08fa49e40e68ea9100621cc3ce8b4b034a3b0c2a788a90d9202a48328d9b20ce1444115443b95ba3b2c2b3843b19bf1e7461c4add9d9614d43ce8cde8877118c754880322e61fdc431874915ba2f341f2843a8acf3b2c29a810f1966337c6bd8c391b2626ec364855b1daa2f3493586d90ace430a76ac0b11d8536b67658dac9c37386c1b090a29c37386c64c4ecb949611348eb48f59d9623d2769c6830cfe0e8a4ddc9bb193131460d481a518a10f461e882329da3)) (q (ReplayFast.packedGroup 6 0x16ec066412989aa133470240cd819a030c2b28128825737640958a67147504a626884d51c11033606184d10bba10a426a84cd1c0a382435787fd04ea068c153855f0ea204fc1aa8df522ee0a5a061c1290ffa010c6bd8429018601a42ee806b049201b40b381891e4a050c04982a1019a3a32150c42908660cbc2668ef91cb63b8c18482010689062609487fd008635ec0b3829b0d120a5421480c300d21774035824900da17942ea814705d2148c0c484cd1e76396c7498e3109ee1fac75841898bba10a42178edd1ca63a3495e81891e1104a6061806902520a8417e81670d060f0c18584cb1cae14dc799430b9ca614dc79142fd9d2a09d20b3cf1902cd0a86061812900d201b42148433065e1dd408582a11cae14ac73042a18eea042c29b852d1e6504a621480c300d21774035824900da10cc21081290126050c0a382a1099a0c2c06686af03a60bf2066c42908660cbc76e8e531de60334755430b9d1a0a9e76386ae8543030c034806d00d604a40498147085210cc197801b0ef21ddc2ee85e104fe0a847498e870d06199435386a50b5a1da418642a18ef21ddc13f82a11dc6391c34186650d4a14dc77442a1885210cc19787790eee177421785e104fe0a8472d8e4b0d06199435386a507ba16b4732830b1cc10a863bc877704fe0a9c11882a106120c4c77c8f010d06385a153c7790eee09fc75886830cca1a9429b8eb8854310a4219832f085217741248bf8819b0c24066418984920f7c1d683d314de03b45fd4129818607541b9806b00da04a426682a707be0cd41508421085e06247464335884210bc76e818983fa0622153c421085e08040fe8f0903134a9c1d041298186021c034806b00da014c0c483351cb63b8c749812906060a9c1fe8f0c854f1a8c1d682a7104a1d047588231246a07f473b41299d263b8c72d84290bba09243bc8775085e178419f86f106be1aac1fc83dd1e8a16b478685a3075e04a454e433f9cb614dc79f43358186021c036806908661084214868307860cd487e835e8313030c043842900d21774035806d086617841978189067e1a9c35285ad07fa0c3478085371c950c36214842f07ba0c3474d85371c790c361868e471c9e159c732430d94563b647768ee90b460ec41868d18945714dc7898f570acf168c745433f885210cc19785dd0492396c77c8ee31d260c241a283f91d6208c419f43459d263b8c214842f14563c320c4c4290866030c034806d065e021c00d87790eee09fc332868305263be48d283448187010c048808f0186193414c829b03120244214808f093e159c0a391a5027a39a4210842f252a4c341008f210ec638dc26685dd085245dc24f8e531d563bcc7848e8d046212144b74e378bba10a48bb8e771e1a3ac47498e311cb63be42438231042e2de22b3c421085e3c64790876302cf3c6c2658f2c8187010c0488421085e030c77287fc8187010c0478167003a0244210842f04fe4c34100856701863a4414a4567808602442f28433011e059c7938201261a1de421085d5085e029c28e813b1e4a159c71b8f298da60bf2793ce69027a029a0b3c043085e178413f8167004d3c962198421052a0a6c34482fc82cf4a5498681669dcb4a9c7904e958bca175474a8ee50a413c86986820107411fae08987ea9e3b16e45a64ec780a210cc21087c126760bf270fc9fd1c331e3c4ff4b3b96763b8261cc13724d900ae015802d1c3d2f36015812700fd2e0627b84ae876f1de41758ec686170edc2d1830a917738642678f2886170c2c68c4297852e22ec5c0825504962f325c0cc3904c22e0278cc4d1099a3c5a78acf1b099e383237bc6a300be1bdc04d4f1185a24892535c06d14d53c3e121815c9e17233c4c0419d832e471c0ce4f078cda13349424f0588a20892781c17106c239c2306c0f30c191bb63ba86ec9dff09140ae4efb88fe471a77ac4730d6d3a763128471048919e60d2920f07c63a72258c0310ce612c2259c67b09650a3e01c8679051d3bc622991871bf21bca777c06b00824772411c05f265a1f444114eeb80d20232773c02f00fd3b9617486ae936f0ba44db4ee18d46493276fc17d1585360623f82449aff35fc3a9874f1b7d35fe6bf874d1b013b6e1a9809486b749d404a844f06b53b5e24b8f5308e61d5a259d22909652b7600b8adc9dab1e3c6544ecb8f2a32f2633c6cb18cd086610c8ec5911a18da11bce5925aa08da752c7bd25aa14ba751c79914b137ae26a8dea9c570fcc7154e5f8bfa397a36ec20d0db933c621e8cf09c37095470d489588c6225274cc45124e9047e01c811e9067113c41947e988861fa2166c06705993a3e037918a9d170684948430180de0c02742ce85128e098c4924e8584a2095c4904e35873e4abc1ce4cf1888e33c270ec0150016039270dc45f0a5d37860758de09c27005400580dc9bd7133c88446918e6a0a4c3484dad9f3613347cb4dab884610641cf4da5803a003c0704d7189ee3f3a68ac5f10bde32ba67fc44d24a50286050843699e3112c670419188aa0642095c62d02550da62b7836898db33948b14a418be217b46d1412b9bb204ac3168dd9144a098c520412b825609445114c5d8c16146a1b4c369207506160c2859898a317c42f98b96982f119c6364b558be217cc2f68be8861f1fdc3d34297861e0a5c1878aeb04c6) (q (ReplayFast.packedGroup 6 0x180c31d80e510ba3f94829913d00ba085c4ab8959094e057247ac65b1cda188c3ba8a1c82272e0450c81191cda23d40898d8100bb196c32686d50eea188c02e86030c762174861405d8cb6193436a84a1093e0172089c65b0c9a1b5447a84730eea009400984a1093e067445489a30c46281c089805da32a148c42e805c8227196c32686d511ea006c01086030c7621747f29053020a085c807811311fd281e012801b1d3a270e2e083cc90bb21744e186cb140d2e0673688a90b76268a50ec655232a1bcc20f88dc9433286473641199cda046450cc9bd1b01256e736865b0caa37f208cce6d1b020464736865b0caa006c24f85550de611f415e8351107a256c31d855f077e107c0448001028604e4362832f05f2286439e8715076d256e32d864d128e3ab44ad83bf0c061b4a4a3c5c1124324845c0894692b7429438a90c2920b242c12f893282330464736865b0caa1bcc23e927910e3256c2618954823339b46c081191932196c32686d31cda195437980210026037c6b88905077e18ec50e83250d3621c4126826512dd21c624f891110e23fd208ccc990cb6195437980210026037c6b889050036023c08c4ddf9b0239b26b8c2bd0cb61934227834f1e5123ee2e088fa9933196c32a86f31cda32646ef8905920a242a64cc65b0caa1bcc7368c9904ce268c30183bf083e35c47284c998cb619543798e6d1932377e2278d71869e2a5a64cc47d003622a44d186230c060efc64c91b10d6e35c43ce8ddf12ed35c63a68de6922342dc6b890c2921f006c00985c1011a243c70f855b1bb1243e48789110aa23762628c49f18a104a60948f148823111c20842399bc608e23e3c6cb0f8d20fe1a7883e892711442494d81934622a64548df308fe18ac012801b1b0137f6379898781fa470a494c5f3130d1abe357849f216e1334860492582e24072454c8a912271e6c6fe48a988e62a744898df308e649e4012801b039624943ba88a912510b1e32d8021093210dc1aa82c69153196c012865f0042083422891c111ba125c1aa83fb058e22a26f4c1a501d63fb2489c62d0aca244a492c4730e9e0fd41eb841b1c11244e6f480210036041448980ed0a9637cc4928ff49227152c3d08de91be62494012801b11f6242c23992790396244c0d390649c13196c32a874f0fce0fd4837924f07b12496704892504da2402704c25b04ae23ea6fec7a113d537ce3cd8df29bcf379c4f24df38b72284a6f5c473239137a63cd89769bcf130c4ed4dd9893e2ab655684cd09aa3eaa6d6c75d02ed177e24f90b7099e3e221ddc5df077536061e6824483db39c40b881ec9427284c26189fc9af70f346c0430f861e22ba64cc20f193131469ae8df2930f098c6bd496588fe49e2494ce8512ca31444a5898d1252267c2318ea5130d36ae8b988448cf305cc33c4d7b8c6e22343f44801900218da698c47907ea1d3c224906e997f119c7524c998eea39f263fc1950b31161643490f70b092fe63969034890315042404afd889a2bf2441c61d041215ac4418e1a837711fc0dd4b918c16480a5c4c4cf1f152e06490896f04c2249257ec4711f292a761fd8cbe940328040b889368a37196c32684a1093e146c28e82ef0da9299e23c8e2a8433098c0b882189457099c31b493b927609844ad4961923a09944b04921924224cc1258952924309541278920943b193400982fb25a20a6a50cc9f30cb619344fe86d30d8e01741df8e1893df03b47fb495f92be09944f54119a36204646f38de8937b083430283be92d3454c2969018923345ac36a49058f3a246245dc91d13de128425180b904b217a43128978913725e407589c890e303b44b9485d8d8e1b244de43b58036004c048434d859e0d341da4841920a03b44b4483f88de48c2412c6751e211fae168809a8fcb277425389e0869b20fc1a644b3807a12ca3e9c7c114321e3c50e47c18f2a1e6c510477b9b5647ba3bcc51305de03823bbc52b21a51d4630192168e8308344aa46f1859e1bda357c49f0996134485c46a7889a1262279c4f3217514663ff8518877f1dd4311919486470efc19145e582e605bc5c845ad98fe2e240b88afc894b01b4465405780ae12922b3c6f5244e45a412344a5805e078404043fd8b020aec1bf8870876f37ac6d643b1849e0984571430b8ce60c2a1d7c52d1ff10e860ab922a868b1a8c269812d10810cfe35d885d0da50bf62c781a28007000c3ba82fc866b049402c92f2861b329c64f86cd18bd0c2e01b8b80852f0ea42cd814c83a3074414b43098ef6329a17eced5194d0a9e27085f511350a8602d802d03ce020214bcc9d19321e4464d42498e023cea0c4c1fd019b051c04940c399521b94637402b9a621e3c69740038186000c341802b0786033470a81890df638420c4c7790da50336015827500061a0c1e18779099e3c8c36986fb1e3d02fe05f84d3099e3c5a05fce0909963812015c003017e1ff40d192cd005502fe001868307860334061875d1176108421484990ed202fc3ba84cf1e463bcc7848781090e32720b3cdf5099e3aaa066c5e50baa0edc4db8522817f38543848dfc8057108421787370949000e06680c31e2a383435787fd04ea068c26982c906e613ac2ba8f2d0f8216447188e7700563ac4091821703c602fc00187e50fa503360618129034616fc06181290346) (ReplayFast.packedGroup 6 0x2e62f285ac815b2b8c580824f159501762f29027206a0df4815402580261a249a04021801e4a3a009c013058d006e15e819c8027170405680131226268a009c0bf015a0094009849f003602e4010863b0c72128c0d99195085e108400185bb1c3e04a43b18769073e066c8b1805d12c2146c3c9895e80bb02fc056801b0172008431d8639232a10840098025036616ec251849f1c3e04a43b1842f00061da41cf819b22c624144a94021803602fc056802100ba24cc485825312dd0176056801b004224843028841017e26f445d87930941008600d8841017e02b405c805d0c4a039c8ca86010c0618142da83d301c2387c09a8904803702fc00d801300421dd42ea85dd011a059c70f4021817e006c009802106720924301863b084604142da848f011a23d429e85de867302fc00d80210c7218940828422849302fc8ca820d094616ec0b380e113ea1d044688934836701740d983be833b11ec40b40bf858e092402e85b50b7606740738339017e038432686030c760f4c09ac65b026a284c32a902e8cb7196c3c98a128cb7250c0b88a0e8cab1e4c47d464d817e0ce4124819d0c4a16d436b8135898624ea05fc19d0c4a083c12485bb004a004c30288a7232a10a44088139026a02fa19cc5b5015a379a0cec5bb0b6a02b4012801b03960ce449989e513c225bc0d3819d01c224844928952833b02b419c89330b6a27944b781a7004a006c0e585bb0cb61934009849f0c0a43d445389b501a227740ce86db21021b344f54339867216ec05689210c0a009400988a701a212844de85b50cbd12864bb8255127d0ce612485b50b76195435786d70c72196c32684a1093e198c19c87508daf196c326801b02ce18f40a181470abe022447f91950dae217475a46af8c06198e509865f8f26220a32ac05d0cc6196c32a864d09421dd431186a10e5e109c392875d0c761aba124c0ad00ba009400d82490cbe268c2da85bb13b624d44fb89f50ad6123c4b881cb08be069c29990690e761e044ff889b8c461cba247c0ad13b6017407389fd0f2627fa19cc51d01a61b52124c2c7015a196c3268025002616ec4ed893502ba0984107883d0c4a25541e989c721ea229c8ca89b901a210a419c82490db6204461c8efc817f127c05f44238846017424748718a56431a420c5d50bba18f23f2c4790d411f4e2e8898087e311b41f84313a142434c1898ff88f83111c73843f187e24c0a32fc8a90f81175e235852e8947006c009808c891f431429b8ff48847017429583b58a5a3fda1b8c2631ce102b605682c7934622a43e9424993e626e436689fc815b02b42e083b500ba18ec30185d70baa13fc012865f04920fec3b483f506e2108c163890e8847127c70f8dd90e3e0eda163c48f09220d4c1634249815a181430186010cb61954326824908e2125c22786db0d6a21743f242498caa193435a824887a7181443842498b8216d4012801b0396092405680950c76180c02e84ff0caa197c3b587571dae11b420d83d323ea0d4c4874249815a025430280e10c76180c300805d09fe1934009865f0e721d8c226849708463b241aa890e815b009400d85c10b6a092431c80ad041e3a748ca81cf08423d4a056c2490c7217041da85b5015a017427f80250036072c70f81670946465473389430f1e24fa251c49f085210840948769092d059e24f816718a24652124c5c1076a017427f86550c9a387c35a85471bb10436069851c815b02b4070c025002617042dd8196815b196c32680ad12321b4a056c10d08a2458c20b820d00ba13fc00d8013093e0084124846f11560ca407087510ed202b431c91950252387a124c249021a008400d81070e8a017427f8841123a272444d86e70945210600d8021020e1d1437184a312022102251c05d0942128c8ed86390e264042480c0f301de2402124c10d041a006c010894b0492041c371805d1e92465431c89568493043420b820d00ba004c010846f11560ca407087510ed218e48ca82491e91252e02e84ff135504362288417021a051431e86211ea6252a4abc05d0dc625a24a5c64d108643d432d86d710ba017427f86550cbe1d5c00389ab133e1cfc4c6410d88a223748b1820d0036004c0108cdf23820254086842903fe465431c809102a1251e3b4809490e316d44384937a4de463a441ca09142a283c4a1897914421db444148ff803602248ca84210866000c17b48fb941214f44ff48f59406130c4f94487890e42c23f2c013004203943268299093e265c4a5899b134e25f43d580b71fce3f8c9608fda8a3723fc13088fa833b1f944ed411992fe386a089c4f109de3f4202ece6d1b02017429d8e6d137a044c08c854112ad044e0898750823339b402e81190b8226f424f819d0aa216ec5008e63099640b20cec05d0a8227ca08cc05d1cda009400d8ddf0c46046423f89c30489046629d81130ea226f42e0819d0232255a0cec53b0ea2067408c8972833b14ec3a8824b126e04662a8815c8227196c32686c50da6180c28d8001077d0176736811311ea01746c089bd128d01760ce81191cda004c250849f0042377c4de805d01ba03942af91a291eb39b423f862b004a006c12289c31b01067608c819c822739b40898d80833b196c32686d48227044c4ad8b81143239b423981190cb619340128013093e00840ce86d511ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c50d44c1805211cc2608a1e89c71ba40798c208983071c3ca89a087ab184c12d8de0832b094443440298052108424c402987aa00a424c844d08a20e240e3819480530254141801900460a1426083f909c6113449589b1086e083c4a68967039200a2260c9c1038e1e6c4df4195804600440ca827f1292261449389a102de130481482d1204d0f5600091a1071211340e383d508a22684260c4c104c61e6c4ae44c18f3624f21eac451089a004400c8023129226144d28095038e0ffc1fa89a1032a249c4c5879102de26a493c81cf133a06a480e41c78b82071c493436f83ca3d820e3c0190b82071c2dd80110046066c2da836f039e3a7432786610e7226944cc8985133a258c0b9872d034e40921b7c1c70b7616d47a9844f134a26644c2899d14aa25ea1a5c7531349071e2e0834b06de16ec49889e9139a193c00880230cc21ce40cd81c713bd0dbe3ce836e85030a0400c8023050a072c1ea81ce86df0d2c02e8917098216ec1b743e18dc640ca1b7c34b00461704008819513a224f44ae816f00ba245c50583e111ea0dba260c5c10022008c2dd819b17220f8650289d10b8224f432780110982282c0b9902d094e27ea1a5c05d0b82197400880230cc2007c1a583e1041a181447c82550b7616d40cd857322c610843ce891712ea2e44312863091f30f841a5805d121227344f490f513661b242dd85b513be203c4f143e1869617041f088f90f3a254247cc261049625b448c892c87c327a4130895c869701742e088f91262170449e83e111fa188c1a548fd8c0a16d410685c10022008c33085bb0c7a066c2b989070d6f10848b143e18b8224f448f824f124624641a5c7931281071e0b98bf880bb017408781c70c4624ba0e3c6050b6a08342e08011004619842dd863d0336229c2b991630842115c8ff85e880bb170402e81c7069623f4498434b84d6097c4a841c78b76170448c86b707c2248448281c680bb01742e0925f021e008c2e08011032a193c00c86610b7616d439c86b70696023497d83e11242240c81a872d139d0f861f089de8d6f1704492893880bb170492f86350b76193c330873900b9100632e86570d6d01760118011032a09fc49389850802017248cc019004618946bd48fd84ca247a35bc6b712661cba477c10f11fa25b4132894490c726cc0878011003e254406e88fd01623f423a9c78f135111d63c7891a87c3282c3c98a0c87bb1cfc21d434b83aa274423a89e912ea245c508843908be386c8b988630695071e2ba81d5139a25444f489190bf21cb43fc88932326278c0e389d507c20d9447741c785020a1423b81c70ea60f72499c47d0de50dbe4928023002206541b789510f3a25721b7c36f139a25ac73987f522e624cc63589ca9267274431a879313a50dbe43487f522e60dbc39689e9126618d43cb8a1e926725d463589d686df193c33085750e72006401189330392409449a81a506de25b249ac9d50f3a275a499c635125f2414496c9e90f1e27b2482c90513492496496893d123e24c4396836f0f2624bc31a8940924305c40b9894e920f197400f863914c5240e13f890702e6248403c890292433da47b284cd1eda1da43b18f6706fa3dca483c907129e01e412f8b4a923b247426784d3209124767b484cb1ed5243e104861d121d23f648e824f04b223f248ec951049a242248cc95110d2277a489c5f5121f138433843e1921e0f8c1f08930921f24b41f289cc92170044011828504fe0e7c1ce8737032d24163c989a8909b0b4c84c82cf21510b4e16a82d3212911d649e89d107ce27a221dc36508750dbe1f0884c86db11d415e8333041a115c21b836d06de009406280d5004d24062a090d091ff19548e140df81be3dec83b81e72041037e06f8f6b03c2411206fc1db03b23e8a00ac0150016037a47dc76d0bee1f8247ac6250db5238e61587f491a711ec07e8240915311ec45d452f88a218141f691631d3a205c3a242d785ae1df2197d193115214ba012c2bd065e467c01282f691a3188c77a47238c4a1c8a45dc6251022004c12245858bf205d42c248b3834e39d2454c8931009220e441878f0f2e326a441ccbd0f3a327242ec17d1229205e04e804700251f5e8bb8751883208aa3a0ce490e4b1e843cd8c9a8c6b1d3c31a411da18e3fe408e8f908ddb1dd423f91968db7180c2af863c8647184c3eb8636855f1ab41908323055d1b5e09c926c865b1af404f84e88027004c19646af802631b234bc0131c151a4e0098a488ccb004c52d4663802633920e1c013038506d600981b48cbf004c459465b802627c232ac01314f9193600986ec8557004c15545e580261a4a18fc013063d071600981c4831f004c0c7430180260c022efc01324ad16b60098664804f004c013453d8d2e0164337802f0a7a091c2d6808107c64aac13c45ad8cde4ae229ec6970cde234a0d8c05903620b1a28dc13d253d128e1f991ee894316440f991ec893f45b429084ba891f011425d442382b607bc02081ac87a70f4c36486c719950f4e6b286cb19a10efe036930c86af076c5958ae7035e2cca19cc357246e2f32163c0591dcd09260a092bc83671b9c3718d42833b050c71d4167808201ac0f7808c826b057c8cb81298832458a082c42b083a0e72070c0130192238a05fc0bf20c63e140ec902a817f407c7b381d71eed) (ReplayFast.packedGroup 6 0x13541508815213900e601c8053805a4334337866b213a0bf486a4039806642d401690cd206e4c843a18f90806700b48668695010642b475e8ec10066428401c909d00a21a3c1c78317053201c416f8ff9055e019a01cc0390ece435201cc083215a00b486681b1037900ce81b827d0066427405d80391f220164029800d0016012c7ea876721aa047c409881b0dea4a5c15182c725e20c0c08781071ff106f601690cd0cde06f481b40538066427401690cd017619bc81b805321aa06f68ec811e80a71a2c2c792fa807340dc01c8083215a0114953839104021d0c048824921aa3fe483580531faa047c04c83a08177020c856802d219a06f405d8f90837b00b426a90cc8067020c856802d219a00cc0d8c0bb024f13547c840bb8402033426890c68067020c85680510d1e0a6475e829b070e164c003831d1faa02ec86a802d219a40dc0198f910402033409340338cd6016401986b3054a22f446183a90dea4a5c151808100fe4bc418181d503b2043c7fc906b047a040a096c3af218d049e38790c68143041c11e80a0810700b438d90cc805b00b47fc86810786019e29b90d280bf14b4863402da06e017c037806900e241ac7c890a1024e427401690ad0016019a016c053256e435401a802d06fe0d14863808310323f54092931e80bf017c84e805100ce42b409690d30eee431c99d81ab8dfe001a096c6810785019e2c98155000e1bec869405fa06e017c850803903563e4435488b70ec61da41d490d5216a020c1cc405f802a42b43408ebd1d82017c863813f10323f5403380070516204c37a87a5060615940838639001a12f2033c13f23bd017e00a90ad00be3e4403384d3021e04dc163852b1faa1eec86991d3064a47dc1458006824f0054856805f1f2200bc340800b00de41ac96692b725f640dc86a857503b2055c18d408383ce4b3481b406780ce433400a90ad00be3e44269868114e6049c7ea804b013a4bec91e8813259a163c81b811f21a9019e00a90ad00ce3f5404e8137041618ca033c0e9002a3aec75f80671f22137409387030361019e00a90ad00bf01a409d929a806b1da485a4015802a020c01a8f91005e134c26790c7217e206434092cd1faa40dc09287691f2242d40f383c31172434a01ac083002a1a8c033812d217e00f426590c7006a4af485a805f1042474c0b5c3e9052d017e151805f25c20c0c7fc906b00d2466c46d412d825a00d438f90c6825b0054340804525f615d446d92bd254e4b3483590b521aa40dc01c815703b60c6a041c0150d46019c19b828701063e4438f90c7006a04b485f81d31032001c17d8fd505a20a2c53f88130dea0d0c151412d802a020c7c8871f218e00d4123829e810700543518067005e04b486380831faa0c4409283350cea171c181800723ee434a096c02f002a1a8c033852b025a434c16386a50f761ee48e986f5104a0a8c003830325b1020e0178015103242fc33d8083102621ac41292250e0e001c16484eb0db1020e35180670dea1a74151805f21a60c0c7fc810b02720274084923d00de4aea00ac067219a19bc0de80151f221c741888083218d005686681bd0e0a3aec75f871f218e005498c881310361c4437a922723aa001c7668ee103a6185485f816b02da13d42768901059b15ac41541bda19a1a8c26a84d1099a3e4486390bf006a0054022808f263201a44098ff90dea017a00ad0cd1faa020c26a84cd1f2242fc01a803f0a1e023c00a8a4b263a182422b859122c5020e7ea866f0d46019c75d8ebf07b23e4401784230dea020c0de8ff9060604e404e810700de41ac2b382cd0101108e017866f0f72204c03f834924490f6633791990dea23047668ff8806b1a8c0a1813d1faa3fe4167803500be208c37b882109d642fc8e990ed110a4332123c247206e0eb603082978ec64352123c6a300ce108c4108879048e0a5c770429fa57a41ac33d829f1d763afc85a83d9110e0eb44108b3b153246ec8e9859f0b4205b438387eb25de150c48945c7858e48fc2e346338e1e001a19cc339095a3f5440b90368b9f17ec27085ce8a17027c28287ec8a03090c12085d10ea112f625e92fb0a1614042c385e88af3003c00581ce8763010c2bc40f1889e2372056c0ad01e22dd41d88bfc81e3092c12a8b8c80c7018c078427f84fe071a317c62b0dd9183619e860c874b184c1d2461b8006290a2e3c0590d390e061308e72851f0e04147450980064b1a196c509065917167228a5c8b87115435745338e2a364a234c44b13290e1e001838685570fcc15543eb88d2186a1d2c25b07d50c4601a8310862f000c18b438387ea0e0a11ac47324f108a631687410c6618bc2f685f1196234542f98b970b8a170c2e3884314f23b2c1148b0b046a301c3a382ca846b11cc93c8cb5034e0e9464787e70dbe03b429c91cf04690e962399279196a118c4228533100e1cec3d987870dbe03b429c42d988be305a0e4c9091262271400c802308f213044ea81c905b237a44b64285806a486c912427f8c46170413f8659050909fe008802304fe17042dd819710990a16485801100460a1413f85bb0ece355a1cec3a50ece0e72426c7610eb20e8a3a9c79d13491ce637387ca85a721347e882d185a63f241688fca8983083c26046318ec205da260c77508fe4682014c8f1098200a423981c70f1e)) (q (ReplayFast.packedGroup 6 0x461a580110cba195c00f83530de613fc4d2879b1341007e0118661003e188c200874d0b7615cc01d8775002218ec13f820d120d00ee311863d0c0a09fa01cc1131f99007e00f872713cd00d6488811309e5007e3d0879b13d100663ac839e802326940218039006a00441418019003e1e743cd892f10ba1dd40e38453098200ec13f92130cca49f40e4403b898225b43ba80110506006400f847d0cca46848d888ef01da00ea021c039006a00441418019003e0d740218049125e1dd423e866500b9012601e8034808700e41ae80350ea6193c32e86d513661b24431896d0d3624ba01ec79b02f900e601c844d0f36071c42e403b9c7e39048d04039806a1e3c3cd817d0076125c23989a8806b245c01a803912121e6c48a803b87f6071a01cc79d122d00d648b80350f3a242201ac917006a113424b847308e900d648b81c70f362452017c3b31fd633ca016d14b23c21cba00ac015219a00b485f84cd005d00ce3868006805f00b485f80331f2200c400a90cd00b63c1c45f88c323764a5c07a807f09d6043c429802e806700cc850806d261a40dc01a90ad002a433401690bf1e0e22fc8dd82bb21aa1d9c05590b4806b00548668033214200d484e869500da4c3481b8039047e42d201aca6b0086139c01a4039a57a0e4401ac147025900ce01a8007002a4334019909d1c1e1c6c8564035806642740218015219a00b485f87110e1e42b48638147019a146c539808f1ff200d48dd830b1faa0ba45258e1324d60a5201ac82101de1e92019c015219a00d445f8032806b00b485f803d002a43348dd91d301ea221427582c9006a1b640034035802a433401690bf007a474c44291bb0d9603d2019c02d217e19b413c402f8ac2431a00ac02f214200d47c8803b213a00548568049206e010401c81fb011600cc7fc4039805e428485a80351f22012481b804100724a5484b906a809300ec84e8039005a0eb485f403b8ed200d47c892e520d6012481b8157005a42fc01d8039216a076c1fe8296809300d47c892e520d600e401790a105e2425c85a4039806a3e4401c909d00861a0c01690bf0996431c1e1851b00a500e63b490b5006a3e4401790a1005a42fc1438015215a132c8638763019a062486a83a30b7e40dc1be9306806b00d401790a100b200b485f80311d763afc02b909d009200e4410882723764a5c43d808103aa079c0f0903720d6056c13990d51dc219dc30a84af25ba13842fa8577126d00e601790a100b200b485f8031007221ac43a92270f86020403f81d503c2043c02f906b1dc2166c747403980ae427401790a100b200b485f80311d7a3b0444387a5103e41ac18183a900c221fc3e18039010201fc81b81d5021e01340ad827321aa19dc96e857503360e2c1cb806300bf015c84e802f214201640aa805e80c701bc050810280c300bc85087a50606221c7708061000e47dc37390d280c3185401690bf00623aec75f8673096212bc2b582a680af00bc850802d217e00c475d8ebf0cf6012402b87bb0f7246ec8e986f5244e1c1c0b6809b051a17d41ba83790f4a207c77082b9075615ac30a84e1097d017e85090d306264c1202bc02f2142016401690bf009212b481b83df006201dc02b808100fe41ac0ea810f02b6017c863811d0672004414081ad0b3621e4770405f805a42fc0b5881b23aa4aa43834049805a133c85f4039899e0a82017c049213a017c7c8802d217e00e481b84cf00b612b4030802f21690126031805f1f223af403390ad024a046c7ea8ff9009201c430d406780c6017c7c8857d136e3fe40888fd480c7018c02f8f91005a42fc01c903700761aa4033857d1ff2015403d87bb23a61da485a809723f24272033c06300be3e4401690bf007240dc01d90ad00ce3fe403e88750f860e5203ec05f1f2200e481b802d217e1d8c86a84cf0575019e031805f1f2200b485f8039206e00ec35489af0752133c02d807d0f7e215c031876925c642d2031c05f1f2200e481b81e703b242d4334906a80bf00e481b86a91d7a1424711909d00be3f540318ff900ce431c04190ad1192434c37e8bd3000d020e7fc8fd5218e045c01690bf09e2026433d82cf0509019e01690bf1d9e001c27b82d50106019c8564083805a42fc06686b507ee19fc85a90d506f61604259406785aa00b485f84f700764cb43ea881b0ec60a3c86a40638d5215f414e90ad21a63b3c0d5405f80da39a48638ebd0a12427401c9037052e00b485f84cb00c1014e0338ff880731aa43b190d5077e3e4401690bf099e3b3c029402f8eca4352016c02d005e4b34866402f805a4abc86a866b0072017c7c88063213a00bc1f491d3117e4c5a031c5970059017e02f83bf0059017e01692af21aa00e433590a10b22068c84e808300c614f48358f9103de017a041c127214200b42c881a3213a0054856804f22da001c01c81fd00be41ac8f4882123a60a2c7ea81410125017e02792fb0c9e056c035805f004d00e601680390b2e427201cc0392169017e027878b0dba485201cc0391f22135401692af21aa013c2c8916d00a70c240034039805a129446581fb214201a400a8ff9215a00ce066805e805b00e48358053006642d404190ad005a433481b80bb21aa4c843d68f912142011446490dd21a6051c43840bb806642d401690cd206e4a9c2c78f910346) (ReplayFast.packedGroup 6 0x175417f84370a4e0b920ddc19f08ae06ec2388297092e09a416582998f2a1e6c5634297837611c434f819f08ae09b424b8269059609c63ca879b16e509a63148471048a0704722820f1c86177c6c391b71e0a175435c41bb8b7206ec134826f0f32259451f42698f2a259455541bb8b7209c4136879512ca2d3a0cfc297033e06ec134827104ce1e545e84269852e067c0dd82691d462932134c297033e06ec134879515550a5e34f8235052e0a64131829d8f2a28fa14cc79514b10a5e133826d0f2a2b82147c0170016066a099c1e702650a1e06a8026850702d436582da85031b9c941427da50e40aa13cc6e7120107b622784c8805b00b465a41c78c9621b2089c5f70bf6371a016c1130b8200b20d9c5fb0d8e04be2ab812e824f4b547f5411f85be0b9c21b4113807a29d2083c6c70d9233ba016c02d196902ee3ed87dd062a1fdc20383b2805b1e74016409b8c0a026a016cb07017600b464b408d85c6072a016c23f0226071c0168a75011a041c3c78cb6820f188c90584ff00ce23446148c030b760e9c3bf8a7504be041c8be8d7f1b6e18742318284820f29d412f8107050633dc66a861d050d041e53a80790eba097c2258789069e1b441ef875b0a66024c0f68f7f034a3612046c60304be18943a2828f01d222ac31e853b0bfe1e3c2948cfc805b044c0e3823f14ea097c046802d0212042c0d9827901da041c1fa9009023e200c3fb8e5903b6079c7f78f5f0042236a08fc5350f52350a083c1cd1fde06943c78d8a805b29d412f808d0c06188c27f88d118520e9c355890d25b21b0435f802d043a1fd43fd91730fbe0a84083402d821230a453a80a90162029c2918c03005a331466a811f19cd00b661484730eea113c17f802d01261ff4028807518161a4a083cc1b18860d0c140408d8c0629d43a28e9d15fa0a3c03785bb020e042c0d98199001a40cc04680a100f23e3a089c27d14ea071c12f85ff047e0a640938c4b053a188c4688c290e76360c23181a50a9e03b40898529052d049e0938a74853308fc53a87451d3a2bf42dd88ab053202cc0588cee84fb29d40e3825f047e0a7c151829d016609e43c7827c854732ac3118c2914ea097c72e80b30fea1fec8b987df0542306c1a182a28543187415042a38af6306a150cde1241e346214fca75038e08fc31284710e8a3a7457e85bb053202cc14e8c291e150a660cc825f05321b640718fd11f8a05bc1e94299889e3d4c2bc925d05310a763c78dca8533066405c8fc4806b00d4488429799de070c6b1428d82de05c46b3428b8bee1cb43be41c7847e29d43c78bef0c462344614873b177e071c5f0860317ae01e41478b7f04a60a2c5d8861d17be0a341a48ba2851f188c61488d109fe1d1474e806f119e4c2c3d787610129071e3118c29177e13fc36f828f16fe094c30e80ed038e3aa2147cafd0b762eec5f3844507c605cc1b2872d070a46ac523428d9852070c5df81c517750a2e6148bbf023e2f5a143c463034a0a160b8823685071d2405883490ff61f7c140c079114909fe8b2821c824f097c2ff8e5d01661b1c43040bb8176325c11f84170152049c2288a7504fe11bc1408499066e3d4c129878f1d86362a140c12704f109fe0938a7504f2094c084810b036627ba13ecdcb0aae350c6e583430bf61b1c09742798f1e315208fc34304a601e42ad811e825f03ac09787db0fba45cc43985c91bc102ee11f82790c4a11ec1228723010618143c781171b521dd41e685610176056c28288d684f308fc04186250f1e36a423f92bb238618d472282ac84e717fc3de424988c210ea123c79b0f42369a11fc20b02fa29d2113c79b18a5082e3cd8cb483fb11cc7ca41fb8f2a1e6c6eb41ef834a0c8a093c89f082e181410687750c4613fc468930b0a16049c87785e8820718141f69163008e027623b8103013a20420e4c61d0dce03cc3d481c7a39e24020e2c7c9241d070e1a781bd87f633fa0dbc06701cd06d60c79176836301dc120417f818e035c013407197220344305822702fe01c20d6c6290ada1824106824322ee1f5c029842911b106ae2b881c10302438a0abc18f0a0101c61158419031e09043eb81b702ae01c20c7c0f901ee009a01cc18908ee18241209177037e176c040803902d5062607c82dc82db04dc837416b809220a20abc5db0071049607c812482ab2bf4165413591a211cc098c761065104b646884730ec2125a093c6390c0a43a420b820d0eea13fc285858c823f11840d280eb023d049607b80491721047e1e881308137115c39880c522c6035404d411da576171446787ec8237181422b87310022458a08bc6250c0a18f2089c7bd1c6610ea088cbcf0f1e2f4201cc08123e6029a01ac0350071040e3128077048903862868af28177083409a85e88157115c11540a1814202ac56a817516a102ae0b7817317a902865dc8b2f02e23562008c011102d026e00888a8812f004445d408f80220db2045c01111fd020e008852e8103004407040138022004a03ec0110b8501ee008866280ef00440e14071802206d2033c0110cbd018e008865a80c3004432a405f80220aaa02ec0110bc9015e008831e80a700440e240498022063a021c011060100ee00885ac804f004401340298ba20912008c03b002200a442c834a80771d4c4c7402388aa102200fc2b91d05))) (q (q (ReplayFast.packedGroup 6 0x72458f438b8e9a226a1b0c31f169e1e745b9431f8f1e0c763cb8b4c823b18ac23f877502390c665f186c9173d00be0178318861f0f8c18743198f3632ba187c3610f79033e3ba847f0c56033c95d8e452386233c2bc8665060a039a136d2bb0312470c0df8081063e063a11fc74f0f1a299c3568367041e11e43ba8ef083f7152c191407780ee1fd2017c7a1005d04ce1f384390919023e3cd8bce805f00bc39240779132463a017c077005e0554180402f80ee00bc131826d0f2a1e6c1e88a57238638844c38833061d00be03b84710bde09bc04781770e76154c3cd81fb047e183c31b88ad115e22643fb88731c420c640178a5717822e9c05a81a90d9612b2017c5ef0c1e18dc45887df115e1fdc456884b0f4e0f645428cd70d4e00bc72f80b303520cdc201840502650c6671085ef130e2bf48e183d9061f03a418e8bb2847f00b467d8bed130e10446a041fb8f36154c0bb873b0bde18b4419823f0c1e18dc45688af1162212c44c87f710e61f7c7108a79191e06a42d28b970b960ecc72f80b309fa100c2028715026704cc1dc408f80ee09bc0fd860f0a7e1e543cd83d112522bf46ba407780ee0c04137808f044e1e6c2618d94811f023c12b8282811f023c141c79b180d023e2f7826f0c26154c3cd820b034e18dc19188ad115e1034201846708c645cc416808f108e335c68d828302562a82047c4730632023c4178aa0811f11cc18c87cf01d21dd4047882f151904ae22888dc80ef0c042f7826f025601dc113860f035a0e2c2a9879b0c6e2f3c1878ce0871709bc180812b00ee089c3ba85ef0c26069c2a9879b06462f3c23384631252348c6be8d55077630a2113c79b1b4d04ae3cd84a880ef04ac36c826f044e183c2f78077072e1e6c1c54077844e14fc0d3860f08e617bc31b8323115e100c23384630fee1e6c03b83b30f4e0f645428cc706a61a9a03bcba717821b2c3a78077000d04ae31683dd0aaa04aa1eec26f044e183c2f7898303fa0f741cb879b184a1fa45c143dd8c1e17bc0d3853f064618dc23384630f362f041ee81c31a35089e2398423044e1e6c5f687c719f5089e113802d084617bc1aa89830d4e10ec96a841a8877184c907843a88371e6c232436182de0d82200c44d1ea505ae239874f1ea60fd422440778412183c2f784e10a7e18dc19188ad081e100202ec1a9034e309a024c1a90e7e463a01cc189007203dc02e816b0092106c064808100ee44e21c5c38b182512b674484fc89571cb45bd44a984c6095c5c14475901223dc3c140cf88ae033c23a424983520922249c1a9034e297a146c28d177605cc5f34475a576470c2bc80430449041616f810488cb2fb43de8d6c888711c4067857f06aa3c142e884931c8a07c4122443b8f363622211c26304ae2dfa205c0fd1d5e234a200c59d10b50ff611a83138f2a0c4a1fbc96503a109be137927b06010e66316879507310fc6253915a87d31e545fa43ab84ae0eaa1eec8ad115e45cc3fb920f0f7a35321ecc7bd0f4e334218ecbc1174e154c230861109c21b9c18e43d5867a0ae423384e10dce45c21dfc3bf07a31e6c5fa43bf8f222e5a1d7c25115bd0eb65648af515ce1eac57843ab8c2619e21d0c7950f3635221ccc03d1a050c4e3cd8dce84df0c4c13743978a7e3b12168c54d05a10e561f8819887230514861438f87ae106c24b438b8f4e2e0a1bdc37b09d10e1e3568d5a870b1b1c3658b1886fb1b1c3658c1286f71b0c21b43798dc63072168c25b05a10a0e1a4828286eb1db42e742db8e2e0b6a18ac457062903fe22180fe803f0cf400f435d88ca0d721b6c04d005907f622681fc86bb06a41ee40b983aa02e219cc5f314550cd61258cbe8597092c752426f8a961e8416580a704de347c58f8c150bde0cd428b8d1308c607ba165c7a1058e09bc05386270e9a06b41658338869712ac2548644868b1e6c69143398f36367219ac7951a490cae0b88d5084df0cac12e826f066a1e7457a4335865609bc3cc879f12ca2dca195c0a724ce095c0d6c79b187506ae3048629035a03243eb40a792ca0b1a029c6290356029c06480c1031e014c12141578eda1cb41f1836502e61732053c62903560c7c0ab8053031e029a18fc455031a089218ec2b9067a1f2a18dc6c71a05029e8bb8425014e1f5a188d14f099a44fa154c44f06220bda047c34f107e0aa404742198be6086218bc5d124c10c569328286809b0134189c23506010c462128498861318b483040ef81de0faa180c79b1d950bf60f08f6285cb191c90042e38c96194c35a42dd8df20b6c8a6870522a50b6e37f8711229d0b5610891c485a3184c40083d481ff0d940b78a38809b013407f42cb89c203cc19540ff8f4203fa026c04d058f1e84165404d8c5a1e842a68565009a259493d82c685971e543cd8dae858f04247fa80ed01de305215dc45323190abe2f885f3179d0aae15582ad899a2e22155d0b909aa3e1a004c00914a628dc0b78a92854f068c8b682fe854b1afc151c0a309d10a8648686a0853f1b44367803a852f14742058520814f174c0534287818a0a1a134c26d04b602ae3cd8af4809b02ac02682350531013602680ab04b606ee11a819f8f2a1e6c62c40ff8f362aa2055c04d0b722982026c20f0c5241e40cf845722d606ec23d82bd22ee091407f805301aa390c11280ab009a) (ReplayFast.packedGroup 6 0x6c2071c353037902ee07986e7112a21f494140b5816a122c24340b5a1521224881409b81e609e202bc0bb1612026c05a805681671e3c51e40578b6a16ec02b8b5f0f1e015c5ad8b5f146a2d84468813515ae093457781fd166206643968175063a1a6c45580950db22c4c3ad86c920bd015e2dd805701c61e3c57e8083005a185c3b78a3d16ca2b7c59a856b040e02cc28c888e81c7015c071878f0405038e02b878f08a23d4c0168a3d15ea2cfc37180ed1841015e02b808315fa038c2fd86c7023628fc5b38ae106ae2cda08dc62508e2391474e808311a20f34462831d11561a6c36c812d1fbe1d7438d8fe681c7020c57e81990c4a11c47228e9d0e8a28f45b28b7315be2cd42ab85f509fe30a41e680b302ea233c462888f1f8e1fec3d7887710b2038a02bc02d04b2046c0fc82030c462344614920b03fa15ac36383a700ae0dfc5648ad1059a082430c80ed06ea118c405823a80af06645178009052a015c811437f8bea0934573835781661cb43be87b5111d0b3656481af15a10a560cc8a2f145a0024811872d0d0a409212cc417026a10340548a3f16e62d9c2ab876d0bf61b1c1664203947a2bd41268ade83f32bc451b824d15b1046e51f8ae1049a2bda05acb090b6a02d43c78b0a81c70e1424040b5813602d42aa8b0c816b026c58480b5010611c431287451d3a20f472280f715fa2c142dd86d9080a13fc4688c290d5624342bc864901ca024414a86b515960e1407180b704b22c42071cfe71eb207e47ed40b581362c2405d815d016a130c5ae40b5961a057409a81fd0db216ec05a811b0eda17ec071853b070a080c12c837f06ae0b3458a437f89862d8a1abc5fb0eda1eac59982cd8ad6243a12cc0b709862c52101c4c315b5038e31185bb026a038a08dcadf16322d9459a8541070a13ea071c8d103fa30a41d387590ec206642a88385225e421c8aa905306fe0d5a05ac3ad15c9026e04d8b450f3a2d7a04dcb09017602d4101809b01c60d84518855723864aec4b2811b0b7600b45698b4d168e081c2fe80b30eda1b1c2b584e10c2a19c2071c09b161202ec05a820301c62d3c3c78b4c81c743d456985fd040e20f458f91c312ca03a42dd8b49169a2d1c30a84e10eda0b3204dc0bb161202d40718203076609643cb809a84b3080c8e192bb02361e7412c43b386060d8418ec625257611fc31a89651e15038e05a8b090176080c1b08b09107a083c3ba91c3257611fc31a896501f2039c0bb83cd0e96058477880e30f3a2c9a071c1770e764aec0d091c301d20c741d9845b10a21e743d980e316d50ece3ce8b34863b1e7459f409b8846026c59442658c2a494212ccadf04ca28f2101c203063a0ecc5a7878f04b10ece1018e07068318141ea431d84061e7412c4203863a0d045a286c70bf61db42a08aeb0c3a13842dd8b47041205742da84a704062d221a0c79d063b2d3487a8af5049e2b7a05acb0901760c741a0841108360d845878a3106922d1405a86c70db2470c95d806f07722c7c34d8fdf1b4a0f321a0cb09063a20f405d841108722d145878b1f06820ecc3c78b4e876720f458f82b9238611fc07484e10a821b9c0bd874f0e9a2ce45a48461076510e6584831d0176106e3ce841188222d3451e826515be106c08ec6350239108e51f826515c110465af8b4d107a2c64593834708ba0ae4208841b8f2e2dca208c83d164e25948e18b6b01d2185427085410e710f562b0930a863b02ec584831d0b6a2d24261815c863b1e7405d8b09063a0f545b98b2724f605742618b6a87ab0f545af4259969a2bd412c8a3c87ab104420d83d50f2e2c3a1a0c341067a2c3a20dc79715d510462088b1b08262bda208cb4d16322bd41278adf0c0a4c2c29d841087ab187c2a083d488271504208c61d07a91036041813515ed101658d8b73166e2b843d58b6687bb474457f43d988ea21121e8c72d0b090b0e20e82c313210eee22a88550302020411543b9961e20c451843b38c2a1f2a1cbc8e310d10e462fe86cb07710d0e1a1870910c90d0e855871b219509fe97b82fe825f2b4c5a381751659038e30a827881772c24582839701761b6458586c70f1e04bc0718451010604d457b85b51ea62db40e683b31681038e0718fd1025b04b405a80b3159904be097827f16362ca4208833d15c22d6485484170aa20e4213fc13515f62be42088aca825f11bc1a9809521521c6c864875f02f646f2096ca23016e28a205dcb05161617ec1dd86c70f1e02ec20b8083026a02a4455812f15ed02ee05d88ab025a2bdc5948a3f15c21d141a18557016603a413f412d889e04b205dc6c70bf622ac05d812f147e02cc57040bb88e6289c1e880bb15950f465678e5d0c6a08d43fa8b1d1b562c8a097cb29147e0d0c09743bb961615541dd878f16c10eee2aa883301e22c2c3c78b2903922bda05dc0eb068602cc05d841287731e9c05b87fb10ee12021cbc36109362c2c3ce8b450bf61b1c31a83b914620e5c575811d15a630b472e43979462155c31a8b39072e488c36f84e11d5218740768a8687731e7431a8b450bf61db41dc8aeb08fe259408e883d16922b4c58f88110b76081c0748b4709c21854166c2cd04f10ee63ce8b45072e082431a8b390bf61db493d8b4909c2187442288030fc215ac2dd8b46876706bc833411d81ce2594302811c872f)) (q (ReplayFast.packedGroup 6 0x5ac12641f983f21e6c5cb8b0b049b17cc12641f98f362cfc5e08265185d05ae0fc83af060905663cd84c3194d026e04d91cf02d502be2b584e1040e240426384c511161fdc32081590fc2087c2c187710ee602bc1a5421b8f42086a047c7a1011d097612e82d684cb17cc19a4257825e0cac128c16f02e62f22126c1a9061d08fe2b583d0844f1db4396885e84371e6c6be42198ba208aa104c4e104ca22041f84039881210645c880d1007107e612b8304837713a42e241b781e63492030c25100c1064e2f6826c830b4c740fc41578b820472017c747005d047e001811e825b17dc255412786e606ea080c44502ad038e09e8e248163099c12d825114ad022e3648dce80fb1b9c1bc4077913a376c09640679bf62d52030c1271121009618d8cf480371c9400d8373115601da00dc01b06e601dc012828300c20b1c3a3927b0f360a743d082270412368a030c02508aa0dcc80d8076804b006c1b9807700c201f414e82c724f61e843cd808f19c20abc113854b08fa0dac30981a70412368c31b83230e6e22bc23187f71afa00941f9874f0fce05a43b58ed300cd01f6226901a80c306b40fe819e80bf39bc048404da2c21bba017c60b0dba01f200dc02f06e601dc10d801b08f6070c16387751bba083c15e8453131206dc02f804d00c2064c045406188f6083c15e84531312070c16387750c56039c32681771bba1b44149875d0ae61a4428382fe805f0dcc03b8061005e11ec54e829c80c708fc19c406186e601dc030869b0601018603186070e6e0dcc03b847b0c5a1a9c163824d01ce0dac0338193096a470c030856f0309018e1b9807700c6038c4c382c680c7086c1b9807704320404031872506e601dc10c847b089a0fec24a832501ce1844058421b95fa0b1210cc21b06e601dc23d8a9c81630efc1d0829904e20e64058854d04310b16017829c8437470c16341938c0e12dc0c991bf0b3215e42ec41b78e6a06da0fdc763074507be0ed82fc81fb0b141994025888e17cc10d401b81fa11ec1078351057a114c00d80d31312009203bc07704e207f40f741098c96191c3ab407783de11347a9807703de09040dd81fd005e067c0848843077e069c23385f303f504260fe859b039a067c14c80eb034e042c08486e71fdd07be0dd824100ee0a740d684670f4206b40d381ef055e07ea0f7c1ad0e8e07ba166c79b1b450a763d0926683df29040fd41ad8f4206b20ddc1ef03761e6c3ca81fd1bad09be421802c837706ec27582cc837707bc0dd826f053a09448e3847306270c4c93583be853b09bc0dd81ef04820a743ca91c708e60fe404a83550f361834681429d87fa0134309926b046a0a646f0839910061fdc7f583be84df06ec0f7826f04ae08d4138426f83de06ec137829c87431e6c3ca8dd484df09041378843046a184c3d49173061222b42a286370be217cc1f443858c1a2e9a14ec1ef053a09021b8c33b25050a7611a837104ae096c14e4371846a013414c860d073106ee0f780770375099e534826717050c1657a82631705053e0a78a4f02a507be03b87a1044e07bc166c5b904dd07be3cd87a1058e145c93c81ad1afa11642d88a41059a2f3c78e82510a9607ba166c2c70f4249e42d88a410f36116428b8d7d035a0b342a581ef1e390b3601182cc85af094404742cd94c249ac50b426d8ab218da120c26d048108262b581a70bda095c30982090a9618dc19188ad115e103c8b987e10a621f3a136c26d03fa0e82136c7a1068909063cd8d0e847f22347f5407780ee060e3cd8c82824b1e843cd8d54807300e409281830482389c0a540a78be6099c05340cf9c72439203bc07704da3bec39240a78aba14a203bc26d0f420b3403b84532576470c07b847f0c5639141078965047e15e434b8df9116901de0fe926703fa18ac23f87750c5a029c067802f044e01dc303824d01ce05dc4dd85c480ef023c678862d049a379403b40a783fa029a03bc60f011e1e6c6be8da3035201dc1b842cd91aa09b657e82c6819f09b40674281967a2dc439f8b688233117c08c424d9c42074211dc20f0eea11fc073817723860c1495d41b186ca1184220852482d7119c55840bb997238bc64082cd01760d5c3a0835506a6039c1c9824d02ee243427285210bd6470c0748843066e0e1465c8c6501ce1b7c5ca82071c420b5c2308c8c81771d041a982cd10860d5419b80bb196622846b98b951a8a32e474085ff0f1e340462b80f305ad02ee3a0835306aa0cdc0d88ccf1a1a308c23380f30c3a0a0411a883b1ad6202405d823b1a9606840b541b199720cdc3a08355059a210c1c28b950bfe35cc1a986e7180a31940d8846705ad0e4e96c864723590b5e36482b925060b5c41b43858e820d4c63942d7888a1db447282d6850303cc140411984aa04620d5c12503550b361668e5486ff3ef42668fae86eb3e9c85881e3208d0b361ba82cd06ae09343a083550e661b646328cad0a823f9405b8e9917290dd631882cc86af04fc8e14305860a0e4a18ec13b23850b363a0835506a631946568c05082631ca06cc06f23d60362165c00d001639e214ac00d1ac109fe0ad924484b301243d18782849b04dc8e1420388c60b2a0fccaf304fd06f632388ed0661012630b8048836303cc639417582ea07a40ef8f8082eb3ea40ee907a825b111c8dc411b88ee) (ReplayFast.packedGroup 6 0x2e6c30c8253241e20143d881af1dea1cec8c785bb1741022e0fe80ba8107170402b407b8c8e1f62037c6c90d8e3302031c0bf00c60dbc7ba406383ce407c80e404da39a0132012c0250d96022a030c37d18221b24626405387c60d943968ae88027004c041806100a602ec66f406180de020c1328155015500a682090a903c63e7200dc041007e3c12009c4710106004c047807b030e00a403188cf130218ac030832b04d20c1400d80b1067101860c3807b002600b4041806100de0cd4199873f0dd21e0c12c88f30636213c3a38249061d0186009808f00f6018c467818708e2020c4c0862b00c1018e031806f8106019a031c47121ca03a495d8029030e01ec009802d0106114419a82fd0666097415c873f22460faa014c07b0026023c2388451005215e406a8219048900a62388451092e004c047916b00ae061c03d847108a200a403180cf02d9018e228847100f600a40628013011e45ac02b81870106018c008806f21d20b541328287062a17ac19a833302c20c6c23082b702020fec187406388a211c403d802900c60b8466f406388a211c403d8013030e38a42ee91c307be00b4047916b00ae020c106843706c6019c1a28063118e0cd20c3ccdf08a211c424b807b002600b4047808307be019c34d8269066a09743718259118e0c6c1b28747061d00a611580290ba239120b6c0830ac64aec085834500ce0c842a090c502373edc0ee908881930dd40648f8d03ca3dba064c1e703d240c203dc3f51d31004e2288013019201ec11585d11c5204fc83740138026046c87240138026110c4218083023638a48e185d121d205340b6814519bd05b60a8835302160d1419d86d912d1046e009813719bd004e2388451044a08ac2e88e29048a03dc00981870af101ee238808308a206240648225045617440dc8e29048a03dc021807b008202ec0a940c988a20324060816d023500a6112822b03e200a216ac10f018a11c43e990e882c311c4228820d05aa38a41228161002610dc2ea90e885ab11c422885d10bba0b5487442db85b60b74385871d22b10d2e04391f4850b1c4c86742818c32069c142401b80360a021a2c01b114102ee00d80ba80af006c02b433b80361cca19cc01b162d0cd600d8a9e8667006c545432b80362c92191c01b17e10c8600d8aba8637006c560431380362faa13bc01b04ed0c3e00d8a948613006c5b4430580362dc2180c01b16dd0bf600d8a8285af006c58442d180363202166c01b18e50b1e00d8c04858b006c64642af80362e9214ec01b17e50a6600d8bd88513006c65d428380362e5213cc01b14ed09c600d8ca484d3006c51d426580362b0a131c01b1b81097600d8ac484b7006c680424d803636c2123c01b1565090600d8d2c8453006c02b82610496150461a4205993609541308b828137187404d40af8dce18542fc856b09c209e43d98289040a02ba10dd0eb0a39082e2a38aac841319f415841f9907a22d20e8c78f187506b63c78da6835710f42ca8380833f11f40bd4195803632e20c9c79d1b65060e3ce8dd082fb34246828d07040e17f4104416b8f2e2e12086c60302190566287931c81df423c80a8231219502c619d82b901dd02ae00d80aa811f023c3ce80b0824f1e3c69241258d921b1c66d40b18b82006c0be801b011e2a9c6f580ab8f1e2b12047c5c1011d029e3cb8ac6811f006c76f4067803605f2031c01b0216158c56292771a8d018600d817d158900e60d58038807b057c0cd401b8e4a029c092801b15fa067a00dc0a700c20494047829904b6006c2df8067007a070c168824080c3023c05381250532096c00d839900c216fc1d0861308de47241df85e70fee22bc0314061811e029c092829904b6006c01e8127048201841d28312814f060c01ec03d0601018e0c98308807b1c940538e2102aa023c31680ab00c60db4058803d0aba2c2c0ac8b9680c7029c0558e2102aa08d4047862d005a183c058855d007a018c0ac803d02aa2e5a031c55d15be018c58c40b1811e1e6c52b8a3d049a2a82055c0a7011e0ffc6e6835a814f06b40538deb04d202ac11a808f005a06b4316803d180e157464781af08c608a419140ab908e029e0d6808f0c5a029c01e80b0814f029c047844f152e0d3c1b680ab130607e413240ab814e18b40d680ab007a2e5a055c08f06da06b4316803d180e15742f981950b7e32c2053c1ad046a023c316802d03a205ac105803d04ce18b401e855d015605640538b18841711cc1fa87e70e9e120c7a9832122dd05ae047862d03a208d401681ad0aba00f40b58b97015605645938061163105ae0d6862d007a15740e8808f046a00b40b5815904c507460478235005a06b4316803d0aba183c2df81d11706018c60941d196aa099c2ae8195014e33e20d6c79b011e29e20cac60f1d8a06520acc60f1251029e07680a6811f0c040478125846a0564105408f82b218b40e8824724f6023c0938124811f1e843168159048e0fdc0d681d10a2e086c047829d075616c4166408f84e218b40e88159048e49ec1a2927908320fdc0d685bf059a1024047825d072d09c60ac82470b720b12136c46f06a6237404a841d07ea102a055c0ab049a30ba133c4c317b5098e0558b190c1a2c9a0b5ce2113061e6c0b58bb3070a2e0a126c26304990996132879b1a3509963cd8bb3164e)))) (q (q (q (ReplayFast.packedGroup 6 0x52c0b5c25504962f2c5d681a70fc5052e0b58b78823f098461a411b845215045be8255178d03e60288031028e04ec02d83510216034c0a586210276051c3128351021643d41aa81010996404418887692262122410282190f1e06da02dc0310c4a0d44085805121ea09241aa80ad217900c61a8810b00a2034c018805b023e44ac08d913f028e03e208fc1e503be07a482790831dde3eba08dc05b00620d440858051020213443b4914480b700c41a8810b01a6016c0a3811f023644c40f281df20aa3bbc844411f80b6051c01883510216014408f81010ed20c4208fc11b0061016e018805b0237132c080405b80620d44085805101a643d4124805b023604040ba81610eba133c7d481e51ee21d8c2dd85b502b6065c0cc8add039e0a443bd411b80620d44085805101f303e4080c0af02b903e63b4816080b7016c0b091f100e61da40ba405b80b60f1408d813f1e1d016e0ba8c45079e016c7db81e92261016e09f841480630d4408580510592043c85e8eb701f2016c8628147027e3e3c7fb8055099e00c484f8c4507960f3c08f805880b73adc1a882c9021e04047c784d90062427c62283cb079e047c02d80599bde426a018c0310592016403f8def0f76426c8dd82e905d63f4c18590ce820304ec1da40f986a2042c069906902f242cc07c8101027e40020bcc1e11f1e051c09d814b876a4312080c351021641a402890bd01a643d412480f9028e3e3c3b482672196136c2dd85b503320fcc8be40f986a2042c86287690e32432a028c5bb01f201440a08045037212ea028c0f900a20d442dd823b09764c7416540f98c72157c13a814506a20d542dd80e1097205e45fb86a111050146124862500a2051409f855f1022090c93f8275084a05e423b818511ce16bc2bc405191ea16ec25c835500a218d444140518d0e0144312824901f2032c0bc82450b6a15e207cc5bb11ea12ea07bc59104fd0146312820f00060ba416f82e70d1e01443fe8287029603dc07c818f0d2608f41b492fa81a7092402b855f0c06034c10d824902020a02143c13b0e86090a140c2810492015c2af80d306a216ec91682cb25f50a0612480570abe180c06986d103e214820bcc41902f109a6010929483b3419c7c681d92061099e83481d9206504661348119171a2ff464a8c9704ce326a08cc3e5023109a65c58c89191e322c5fd826785b20a0208cc267087a1e7460381191969099e5c98b9704ce2dd2132c25504c9099e21f811884cb092c5e3425d8f2e1e7462c42498b8208da11dc55f01a623d40a58295037108de1aa8740844b1b8c3738d24843f063c8004219898630da0f8c5d321d506e630186db1c06176c8bc41af82de092c11b41898c46109415e82c1054205ea0c3d2130046015a0bec13d238502de0fe80bb016d05861bf84d5099e4512057c2710b8209c4057860302c203562af930a815f09c401280d51b1a09c401280d5168605844ec92bb0342470c074806f016216ec4b28bc51b1e02bc6c840d582fa058413880d502aa015a0bec1d504e201bc0b092bb0342470c07480b10b76259447a879d13f22f6c6dc8dbd1b6602be0b880ae82c305843cb816da476058613880252495049e2dd819881ab170413840cf8c6a2d62062c79d194d01de7de81e320b500962da874501f23a7441e802509fe155445a88f5072619242dd84b90b822bf411d8e210026015c0cc8579012201dc05bc631012901de00983570922032405c83d3123a328462f8b8f193e1eac6534025907a042c3a2801300de2bf42dd88f5106601dc01280c5016e1e3c2618db2818b1e3c13340b78dca1b6405b878f098633aa05bc6cb016d009636c80250dce031419e9121027604fc0678fc122a602dc2698db4819f130c5ee40c5898633b205bc33d016e448409b8fe880ef01dc3c78bef1b9635bc6e987ab19f901de6e88bed1b9233ec03b8d6c80df16ec06280130b8220f406788f51066015c03780d5175e34cc66185ff0896150427080b709fa22243ff821f02de2bf468440d5819e1e3c062883311ea033c009883d01aa2bf4093816112ca2ec466287ab1a1505865da8cc90f563442093cd3912ca34d206ac0cf107a23d4062883300de170402b880f0eda004c57e8bab1a0e15040be40cf818a004c2e0883d1a7a2c9c5d985f902e220f40628013176623d44198d37198e15042708447016e1b2c40e40c58b7616d406a883d018a033a08ec12700ad035606a8161023a16d441e87971a85058608e80d50b8220f495d81a112ca2c8c31a80b11a322ec41f2843d04c23c0a0aac55f1199047606a84c3107a1e74697410191ea015a06ac83d01aa41e408040d58b8220f458f8d13023a4aec69286e304b20352093c6030abe0ef208ec83d1936049c0bb883d0b56040669084c31a3903562da8d20819f20f42dd8d28818b130c69d402fa426188c23f811d1c8a00ba058c8f5023902ae06280ab16ee0abc058847f019e0f7c24b844d173218d45cd83e301a9033e15780cf01ab170456640cf855e02c45d380ab16ee25940fe85bb0c6a2e8c5cc8ba1173611143968365025a05cc8af40b181622e72055c0ab159a170415740ab815603165d4878f174d02ae0588b9d046a2e8c06280ab14890316157862301622e7436d85bb03fa2e7c5d38ba107922e62058c79d174d02ae15786231852) (ReplayFast.packedGroup 6 0x51a017c023002605740158451026a211c8b5872b190e16d41378ca90e7e005408485bb25f600bc0f88c5d00f6071c3ab402f804604d4423802b0b6a004c0ae8ca9190e09bc39f801522d6105c2899093005e030c2378130805f05741ec90cf181e1b246234023818a008c0758d8e8047031402e8c3322ae00ac017855f0c164c2c1de8ca908d636440ae8d95172205a40118d4f0e5a036a075c0c50b76455a06dc0c522ae16ec2e08d8f168617dc197405d818a00bc087813a805f031492580c522ae188c18386a1018a455c6ca83070c46023c5a1802b02f601740ae8eff22d600bc2d58cd91a9e00b4364880f22b90176062830722ae05ec6ca86230eea2a8c0478b430056083402e8c3322d6045c01791c3257633646a783270b560d2436490a9005a144c281880f11ae16346c7405d818a0c1c8ab817b0e76017407580db19b103ae0629157154618740478b43069249ec31a802d190e118c0e28ec31166353c05481911b1d036e8b5802a80bb031455180ed0c3a0c1c8ab817b0d561b7c3118775011e2d0c015860b041a34742338141100e20e43d9837119b2115c06d822d00ba14ec29c92d90312137c29182ff0b16068a02ec6230eea26ec14b402b805609340a380c522ae004c474815d00ba0724120405d818a04ac8ab402b80ba03141a0924b0c0a03ac20c916307da109402e8341002611bc0ae802b012a05ac09b830d05f20bc40b6c7150e1a429a0b5c33f0ed20d0a09bd0a90e361da486440eb80ba0d04302820d026e1144009889f082e0ca424c815d03fe00ac455899105861b641868eb50d7216ec1bb402b866e02a40ae802b01d636d46e28ab703663122075c15d1ea21e3c55a8c471b66187c0758557047104de062805d0682492a02ec05d015e057487a80c519521e3c6ca8c4719d6114446e860d1a5d0176057815d21ea18140628775026a188c6198d8d19b21b2c30686d91a3a488c0cf86eb0e9a1d3c2e08d91026e015c02e906682c32114643414b8b7636e20a3c067048d05060758467112208cc01681a50a2e321a067c0cf1ffd02860b4889f014104fe6e1815d0c4a04fc5ac8dbf0282365c00985bb15fa04646e28dbb1abe097c0968ab7112e1b6c41987ff1b6a2274676414182ba09ac0b68ab6827f17046e1413b815e2a8a09bc1cd119e11ec0dd40bf817e018c0ef81ee824f30dc1258bca823716d4016411997b6049c14c811915aa04dc5dc844502362f5c31a85bb190e2f54050836507c604b4396915e826f049c3ce81fd1789046e08d81278f1e2f7208dc79d046a2f1208cc5c1053103f627486bf01f9043610a80a11cb23572080c0af048d03e616e82db0e321c4c88c40f5907a00c2078c0a5086d038e0ea821502de09f2042c3530712013202fc709211d013623783530932107404a80a7009a017c042855f0ec216ec46881bd0971021623783530932107404a80a70ec216ec4688153009606f497d405f808a017a026c35308de126420e80f1014e0214301855f0db60c5c985807b009a0cc2042c0f108de0d4c36c8057012a03d424c841d0d4e470441e80a70b6a1da42dd80f90202038c36c80b9010a413482984d720b104061db871b0e2a450c2678fba81f30734050815d22fa407207ac46f06a61a9c8e0812681a71b2c18c40bd83ba3dba05bc24b0721029e1fa8eda810b02146338cae810b1b243638c6080ff043c047405980b21e74053406f84ae09445db405ba1fe42940f2903c80b32aa43c78aaa80ab1c6c82d405384c206aa028d125099e3e8a01bc17300a500c63a081950062014405b801304da1e3c01b829c80a302dc3c7883304b500de3c7828915fa02ec04a83df040e1db495d803702ee068439d82cd03620b1201bc1fd05a100c620083f501760252002c237000a43d41248355006e02b401840378dce01ba018c5bb06aa220c00286df01a643d41a88355066e188c3f2838b023100161aa90f5000a0404018803706a22fdc1e1805104920154105831d0159015687a824906aa0d5c0564037800a00c4311805101a643d41248355006e039c36d811b020205840a38310806f016401840058062001401b8055219601663ae889a80ab14ec1a88bf7078623341588713219100de002835509a200d60628c90800b00c40288351000a42f485b8bf7028e04fc2af835707863fcc155805a800b014402a805906a22fdc00283c321810016266835117ee0b2408780851f9e00dc01a80f510de21d43e887c3017a001404c8ff5027601fc7c4403589d60ac401a40858592043c0a082e9026e3e240328dff1fe901661a8805517ee0d540a3855f07860ab402c81931b19016602a803106ae0d445fb814707860ab402c405b80b6016663781c917fd0156018862306a2043c8628147028a04fc2af83571f1e3f4c7fb805509b6432c3ae872e80ab0154164805b09ee433c175805880b7349c0798c3e806301440698351021600c42ed86210c4a04340a5805b0c72431202dc0510062176c086816b00b603e41a8810b01a61884312814b1f1e0b24042909b05d60a12042c4d9010905ae06980310c42189402885db021a052c02d8351021605ac86284ef09e2433c1778fd282d718e4018414ba1ea09241aa811f0236052a08fc265023e2df2086c55f0219052e1aa90f506a205ac0a5826106aa05d60e88c3c8297)) (q (ReplayFast.packedGroup 6 0x2ef2028c051015506ce600824b04aa2f220d8d31d091e054a0d6c1ad02c204bc85c41afa25a052c89241ada16e052c860415582aa02bc1844155815e015c0168155161a1e3c5b541ab839a233c23880250c4a26020d0c6031aed067633e802e832b2c3403181678c46015c36d813f825604ee057802c826f00c40154123805e16ec97d411b826e04ec09b8c8507c631ea080c12f1f61027e8a0815d1f7101a604f8068812302447c3814b1f1502460b5815d217101a628284e880cb019486f806902d63e4a034c06900ca437c0a590db03a61c34870406980ca459c86f406582023e4c031811b00ca04bc86d813f008a16f47fe80690121046e03181910246015c2af80af0235048e0808f930ed243640c88063212a077c0f2906d207201ac0ad804102ce067409e80db0b5e04c490a410182ba436c96690390202078c84a4101824604040b4806502ba436c40c80570a1a0bec19c90e10d920c02091c10102d201940ae90db10323f5c9669039212a085c09187850b6620a4057831282473f5c81c9095042e143486b90e105f60c8c36480aa820305a4032815d21b620647eb92cd2072425446b81e3042e048c080855f0b82288a0c9cc310f1e30ba0c5c0630b6a02bc0c580251805062e057818b000a018c65a8c630f1e104c65b81551955062e0c5835318e9062e0958353031631c20c8c5c100c5062e03185c100c60d4c0c5805702aa1e3c594418b804a018c1a9818b0322064c0aa8635026a16ec6998d17175e342460c85fb0405064e03183530f1e16ec69f419186a6001462d8a5518d1062e1a981fd0f1e31da0c4c1890f2e06b20c4cdd70f3a36a20c2c5bb22d902360108e13011905e63ce8abc803f151c00f417789b2007a0b5c4d5003d05a6269801e82c3134400f415d899e007a0a5c4cd003d04be265801e806b0d9c01a405d80ba04ba0a3c77500b105060a28778816317040584039831600e207bc1f301ed04fe340922c804b0094018413b87ce0f9463c413787ba2c02098c60511ae0104453412b8b6a018a08cc359000a0d7a086c5bb00c504162dd863b0c724c6a080c0570b7a1e1207fc37b0bd103b600985b5108e0732071c78f1579037653d873f14dd01e603c801e8167105c02b80e301ba034400986e301661e3c57a85b501da308401640b381c6105c02b80d1016503ae2a4801e81c704d458640dd826a03744238b4081bb211c3c78b3e81b701ac71388e10395028e19684e901460522067d0c50e124292007c00f002e0242024c049003d03162a8801e8187030c38d871921fd030e896871f220102ee8558f9f03c6410a02fc76901761c6c02f40bba0ea1c0483940a1876e007a045c6872459018e3a0819500ce09e4018806301160282057c4c3003d0286239806704f24704163828307121a9c050861d05ae0b4403782c48143029c3f38383070e34c2037c46300dd022e0318067011609e2037c1a5035d018e144878f032901760ea806e80a305bc0b88ccc802345dc12285c500a2004435b4051919e15e406e404980a2132c2698fa0806b0fcc71a402f8416007a015c06704f1008e253801f806a008c08c802f003e0574015801f02ba02bc024801f02ba00b423886251c8a3a7401780230232081c57e85bb0142017402b8b5716a22cbc30185ff0ad61854113878f09be04fc31783cc80bb007c0ae85bb15fa012401680230232097c5578ab5151e1cb409688970f6e03fc64386350f1e04fa024c5b5003e05740178023023200ae7ff825f0201007e138802b003e00bc011811915fa0122015c02b003e09c401780230232012602485bb021901261388049003e008c08c827310d2052a024c02f160500ae01581fd195100ae015806304e21134017804d1ea616d40248b21190e138c02e4049805610046438df7100a1ec405d80c300ba01246504063817600ac062878f005602ec1fd82710046046400f80c5043a02a472c8169089a00bc103806300ae2d645a88a33019e180c31188d108e608d4905874b0bce321c353802d1622041442286190ad60a7c15d82a710063b4447d4063805602ec1fd82710046046400f80c51cb205a4017863f1b76234431a8235074e45f40498062818b007c138802f004604645ab8ab51b7239c420180c51b8a234439d88b3046a36f2062c01f004604640178b571ce2101c3e08ceb0386144469740bb8b7609c2015c01f04e200bc011811915da311c31f812a803f007c3fa917304e200bc0158b2f15fa2bb405d80c5046a18d40b0802c818b00bc57e80db15d900ae00f8c7d04e21fd48b9802b018a2bf45ff402b8186328a00fc7f522e609c4061801f0056031401680850f5234aa062c8450bae03aa015c22f04e200bc5a980bb108a321c31a80c4803f09c4061802f0046046400f8b5316ae16ec11f8b50803f09c40618373005e008c08c81311d3a007c6548e21190e15e431883e301c5007e13885bb018600ac011811902de0dcc01781990e8a03a43fa884b106a0d7464384831ea6113c09b878f19d6007c697413784e21d1419283e0826309c43fc8893188e030c621812d025716ec62040eb990e18d465440db817603165768b591b3628ca061c5b504e102ee138802f010a1ea4590402f8b8200ba02ec78f1b7900be0a38263071202ec3c781fd1b8500ae057802c804700bc011802b1086) (ReplayFast.packedGroup 6 0x78c0ee8e7b036e3a8200cc4291f2a1dd4441401380c610a40099213011e3e5403192130baa458c0c085b5016608ac02387750312016404b800521ea102403d81a70db2006474387151d2d006603185b5000610a421780731d66073400c84a28167018c2ee84290206091472281ce80b31dd40a3809700f2094c02c88db1be9023e031877501660d82009c0630b76004a02cc1a704a639fa009c0630b6a018c2ea822b02b217742149163008e03540479273048a0a3c97f8377005a01640598f53092e12643b481410026124c0e1870d1d2d01663ba80c506c2035c3ba8058818b10a4217875d0ed20f5c08d80c481af38340a58e0481ab018c2ea822b22c6011c2148775000a1024060814323820bb406a85b5012e17042dd818900ae49cc0d38df102ba3a3201ec5e90b1a00f2068c84100c50316700815d1e11016603c8058813b41f40a59084812f09740ba406f81d60314037407f80d60522033d2c90073001402280388027025c087806700fe02cc04e802d0026094c0d3809301da3dd2009c06700fe0274059810f005a04d404b80130126211c07680d701a21d740c98e4d1811035e2dd8c0103261c0412c8c0881a33df4063c1a9032502762da8066812f019c0878079011e02ca038c8ed01f101be0378a9102f22a9407181fd157d01be55e806f00ae170413c406f80e2299413c878f157e18d40958a9b14ea18640378a5102f204d4552407184f22af40388a9b0c6a1e3c55f4071812e2a44038805707c60d940bc8aa50026294413c8abd0b7604ac55c802d025a264c234409782f22bf4552407182f22a9403880e3157d01c603881ed150101c613c847f011e29441038abd08961db47e18a9b102203a40bc8aa509fe479c36f8a9106ca37340908a888073012c0a94031800a0252015c0f101fd004600880310056004604e8039011e027430580110e560fb406381128023027401c916b0c4a1064722824500e2004408b4071813a106486b8625048a056c72283cd01e500e6002855f01a2102401c80711722054c20c86dd0082025a06ac6050852108404b9162813b04dc0ab80f280a7014c06a40118c0a189406b817f0a0a02740ad81c10252004208acf9702963e6a089d163012e11fc079c013110501b603680b58d4a018c35a87f10eba02c204cc63500c501b6036813d013202d4079814b202503ce002811301e607dc03581430f8a052c7f386f121e5044e0a5911881e7052c87d40b5800a442c38d9142813301b40fb811500d6050c09e80050d5a0ec43aa809902961c6c8854099800a0bec88c91431fce404c03190f30916026415a881081330b3c002810f012a3034079834c80db04f4002810f013201b435688a3022a04cc0a59013234e423408981d504020d2c71180b506060ea40e44113827a404c0a18fe7000a446408783b100c643cc089933903be41642529134826701b409e88a302860014885900d1fc6420411881330762439c17d9339059e413457284a503be44a2099c0052216043c0ea82010696388c8948303075212140e44115a176052c8644099828604f408a814b000a043c88c90c91fce404c8d390fb01324b6a08ac005021e442c8068fe32176420408a90f8824f00140a940fd8dfe03f2083c1071f6d03f607e910682333d6c0ae90028227015c2af8a2481ab035489e410782ba44fa07ec15d1f3103560ae8fb48163226c0cf8bf68107014c38b86fd221a05dc7cf4053825e05a47d64037826a18142bf8005016200dc64d8c5319f60d1c0298dc90db21b2c85482550105014e30280d4806f181406a81350f3a36642fd80b100a618142bf8107026a17040b384450b7618d46d080371af1014e09a80530f3a354a029c1350c0a15fc029879d19b9014e0c386050afe041c36c8135000a014c6cc8c4b068e095485440538c0a4c2c46f80c101521d1c089860510aa06342bf81070eda04d43118775041a001429d86d70f3a30dc209890f1a4215a423e80fd0bd10016086818b0232326c03180af0256062c08c8da10bee001466e80530342366401186cd09c2031427c887711d60a2c6a981ef031104660ec806300a6046446f8145025602bc0c586052616062208cc119025602bc3ce8d6c8233074408c817307ce095419b845f0266219c3f981eb034a04ac05780630f3a36243cb86351bad046609580af0305014e09580af0232300c0e3845f024e0744057812b00c60cdc3ce80531ba1049e0e380af02561e745f6405380a6049c65a86350f2632da0e3c11903a202bc095818b02222f2c057812b0316062403180af000a04ac0c58cdd1b4207443e087f522e6046461b863518d635e2093c3e519150446093825504c22dfa05bc79d0f1e30f46718111016e367a0cec1611ed901ee30283ba8077147c424807b038e13940ce803a83e71da40fd41ef80c6181446f8145261507860d0806283b31e7408c8c0683a3018c2e0818b032b0c7c0ca41a18abe2e4406881a0838b071480541c984624ac44068276838b05747ae41c3a0fe05747be40f181e217a20dec16b1f11048e073812b0c6a36b409141bb9f1e05ac0ae90cb217a16ec96441b9815e06220dbcadd071904660c580f50231048e5fb85790245034e0ad80da8157034c0554125824a326a05ec1d9017a078c0eb8f7e817b02f4811416f97d205bc0b8cd6902e2))) (q (q (ReplayFast.packedGroup 6 0x11e37d87150e1a446a015c005128e00a600b88828017035c0058421083e106400b86490c960094051819102560424015802901c6051c082837709d100ae324864b004a028c002824502fe1fbc0134029800a005c0958109090600a2005c0d700f20094002800b0112011c324864b014603e424c802901e6091415187ef000500a63ae8191002e23b4015400b808e1d7400b88ed004a001407c84990052002c043802b825600aa005c0250146002c25d8029012204ac0c8805e808f009407c875d002e23b4002819102561d84084809508ee00aa00bc0170162009405b86a108321d7407380dd01f204ac0c8802b800a017c1a1401780f200145fb804701f6028c058801708fa02dc3ba864b004a0524737842b083a10c401585a70ae5011e012800501122fdc23e80f50eea192432580a3016202643b08191074e011c09e804d09d2029474f404d8c961dd40128005011202c43b08bf701ea06441d38047025601e405b85e9001e15ca023c191003204ac01280a3000a052405f82a5020900f607a817d021500a60058017000a04dc0c7807e804f035c03c800d001613a40448002804b035c03c802500d2194432480050286013435a80a10e2a00140a180a3004a014495f80690c92194435a804d004e1c2402c9118804f45640a59148804b00940138029021a0b8c3f740298322050c01280270bc6178409c8019021a1da43b180bf00fa011c0af8197007a08843948081073e1cf403a4025809a050c048812b03220064013804d028604e403081630052009402d80f52386042c002871500b21bec88d405b8146059c078811f0d8e0812014c1390146001404a808501fe05041e081cb238212642278e1c804b0094013806102c6064400c813900b603cc23b810d0af200a40088196805304e48e180f50216050c00280290916089438d807680b701840c8805a80c3064400c8025004e178c2f0804d028604e400280e9015202f4023858902be00f4674857311e2026c0308096815300140a1804d0e2a045402c81dd20e5026e08e812d07dd0186030823100aa070a030c1c50e36046202ac71b00b100960138005013601841c480a3000a1b64227849908da149c172808525b204e407f809b0bc617840268143003204ac0828055004a024204dc0a3028606443b480190a4e01f6086812b0bc6178408287ef017d018605180270272149c0308243021a1fba030c06101e2028c36280270ad201340a180a90a7604ac048807d01aa0064102811f02221e74270876d0bf618544878671040e2de203ec0a30a4e0bcc17a86c50ad215cc0af816500fa0e7415f407d8286013404880a914da064407880a30a76006410281b3023e04443ce876d0bee203c4878c1e80c3028c36c405f81860062013c0050006000436280050006000420f820d084e083c0518499004e032c0558061024a093c38a8ea6804f043403e80050006107c2188213041a028c07282f90422009c0c8819700be0a6c3b4841f085a1f3203ec0050006107c2188213041a028c07282f90422009c21a804d0d060a4c346807d0446064402fc003000a050c00c805f243d01f606a8c7e809b028c0028643263a09d402582b30c92031403480d70b0e0134001c5e90842000a026c20d083e10c402689ac80bf1c6c3868028809b0be470e4025814600140428025021e0374241807d04961b8c0264055800a02540ea809b017603640078e2d00be075c3b4805481b31c6c3b480768177028c002871506864d3c867405f800a017a04dc1d5017642ac821800f03ae38b483a404d970a2f0c5f281a503aa026c5da804d17a21e745fa40c3815e0442020c1d501b2010402dc1cd013206e2020c1d501b206e400281d5021a044c0d880f50166007c09186310266039c6d680410186016c35d81ad03ca1c5482940d9804a001404280d904d2054207ed0c902c2430a041c083020e014c04180fc829b07947b5404187360534020817f88ee06fc0da40c1803a0304098417ba20e0584884417582ea41420bcc14b220d05de8a8814b228105d60a5904882cf018412a812480c7121464a8023192500de01b806282af06ec03140b18162018a091c12300c501ee03d8062828f237c031403b8076018a0a2c18500c505060d5806281db03b403141318262018a06dc0db00c504160828062809b01340314085810a018a09bc21f00c504d60f88062826707e4031412d833e018a094c13500c504869858062823b226c031411b82f6018a08bc8d100c5044e47a8062821f227c03141039d3a018a07fc74500c503e61f6806281e7204403140f1a1ea018a074d00100c5038e46b806281bb13fc03140d78c72018a06ac5bd00c5034e2db8062818b180403140b78c46018a059c62500c5028e2af8062811f18f403140798c76018a039c60300c50166358816b0229014635e80a28087018c1ef800503d2077c02d8f9920e2010402180d28033055408e8062802705840b58fb88007018c00184330bba10a400980190b8216ec0cc8059012600140a1813d09320bdc40886db0db2015c03982d300a239aa039c77500ae02dc102405980c6006400985c10b7606642da805902aa01e405c8dec80b3018c00c80130b8216ec0cc85b508521dd40398147005a00247a9849702aa37b43b080dd00b101ce2148775000a12644414059802a) (ReplayFast.packedGroup 6 0x1da40868033005e45b428a8023011e02cc01280090ed200bc027800b021a068c3b3876102560644010801300220fec1fa8117003a0a32008c031002229c408d4013809a004a019c027004a00243b4810d011606b2018c0330f3a0172013c02700121da40c880310125009e01280090ed200bc0868027263a049c03781bd2181009e0128009026a009c3b4802f021a01cc290812100964bec47686fb02ad00d60c88028801304ac004813a805b168c01640118022062200fc01f013900260048016806300c438c8713008100c6021803c8047012c02780e2802306540d38096801300c401b8035020600940c8812b02aa0434004802f0eba045c011802d002200ec00e8847072900ee01d907d02ba3dea01dc16900a1004602480df0b4600ec0f38050801300c401b8035020600940c8812b02aa04340d180110eba4b340f98117021e037c016800900760074236838e807705a47b04011821a068c0188037006a00940c8812b02aa004402792af25f61dac01d88470252042201dc199248a113466940378322024a004c0eb001100d60c88035012a00140494035832203b4012812b021a04d404a803f000a066401b8073011e02cc0e68f53089e023401d80350a4100fe095819115fa10040e6403382e20dcc0b9816e803b069c0634011802205a406f40139efa05847bd40118016011c06f81db02c23df2006c12b0019002e009800b02d24142006c00d003a0fd40088882803b00043a1800d021a00740c88155003e00ca01bc05700de00ce0198036806b051428a8044803b068c07b84a108aa00d2008c099001b04ac008813500190046000810d00e612ec0c88578801b0034000810d032215e424f400d80020434025931d25f6192c3f780d10256004428380b300190046107800d83220732001c2b3000500060178053021a07dc777805500ae00340088001002a06b40f2801d007e0fec05c403f802207dc086803f07e604ac1e3403f89160172006c1f707b6014c01f810d001a003c1ed803f035a04c4056400d801a0014042814e80ab07dc1ed803f001a003c029800500aa38b402c80a7029d01660fb80551dde014c5c880ad035901560898052802b00540ba4053a49200ba028c12f1ef101360b4816b2109011e7d181611f49011601080b3011d007602281ae80030004002801d025e05ea022c12f008900e6000803925f501160b0912680870004002870d0e2a4442020c0050e3e446201ec001000a444c38d914c806f3e8c0a68f88806700cc82281e9205d00ce0f181e7215d009e0128033004e014a019c02500663ed40b08fba806705a40b5914c805304ac0aa4027a59a04ac0c8876901920552012c001027d00560b0812f2095004e0ce8f6a800f0094003801302c205da009c007002600940a581d5019a1c6c887400780260114014916d000e009c0128161002a00dc0199132806f01140f281df20ae422c07b84a100d601ec46d403380561c4488b402b800a4af2014c015004a009c2c880290026075c0f28161008a44cc0fa908a8053058482b4027802600940e98032802700940098027029605ac7d84027821a0384019402583aa00947df815d02d2451c8a88079002a07740f1909120ba03dc2c8804f02b605644534025804a009c0009151025e451c0228144804f0754049402583aa00948a8812f228e01140138eeb0a5a405a013c02522a2001c0028717223d00960ea80010125008e04f81690201005e0008005021a008c00b803900ce05140b680fc804704ac0c880190046044c0f080c28047064400c812b00020104002810d0362007c01187090e361c54012914f229a0b9496c91cd015e03d401b8110804b064400c80010ed200940ef908704124222012d131170e44ba011c12b032200040028043003a1da487f401d800200140bc9110802f007c00081ad000a02d40674003800223b400280030d02020a001c00511da000a005c16b02c23daa001c003008e005a000c10d000202d400580a3269e0002005c0a3001612e4002801d00464484885815d1f3a04f429b90068047007400280a3001612e400080250df644347f090ab09ee1da404a9105091202bc0958d98803b1c5438480050146002c25c80012292433c3b4809500c644da001c023008e4462000c0010052028c00584b9000a000c011801d0e2a3eec0ae91428047011c3849158803b000c051800b0972000438a806c8007028c00584b9000200a4012800522323f7488480a1214e011c27b813d007a4014001802320e608c4057812b1895000e0028029027a40140009119008e00f40128fdd0146002c25c910909ee429c77b80d700f2000c95687ed004e007494a9073046202bc62580d30182065c81f8b7c800300a4051800b0972001401580012236028409e85372009008e0fb85a902c6036a000c0050d8a0004005802b0052028c25c83430e12122c8a2815d1f7a01e406b813d0a4e1b4c35e80030fde03bc0748c010046313461a878f01ba313a014c0a3001612e400280290d8a0144015c0a3056100a600280290e1a01b402a4029800a011c00280178e361c04890400b804a028c002801711da002c0158047005201640288047009a456202cc68905521b62028c71b0e024484070814b221901363338709223e446434c87810d121a14032911d04f61c8437080af0939)) (q (ReplayFast.packedGroup 2 0x401280090ed20434015808b245a123c039812100e100060c8801d0126064400c8017003a004401280090ed2064408683fb001e000400d819b021d00060008199003e075c00a401d804a00243b4802e800f00940048769002600243b48761000e04ac016400d804a00243b4800c8023009c01a80250012) (q (ReplayFast.packedGroup 1 0xa40008011004a00243b4810d001e000c3c5800d0009000e0078001004a04340398121001a000c00340058016075c0094003800a054c0018038801f) (ReplayFast.packedGroup 0 0x322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30344 : (runProg 6 (evenMask 217) (s30344,get4 s30344 0) p30344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h39 h56 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s30344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7091,(R u1 Z3 1)⟩,⟨(R u108 Z611 108),Z4596,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1460 u84 84),(R (R Z5201 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),Z5988,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3671,Z7357,(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4804,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z5347 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6238,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z3984,Z7637,Z343⟩,⟨Z1147,(R (R Z4941 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1951,Z5502,Z1951,Z1951⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6480,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z491,(R (R Z4260 u20 20) u84 84),Z491,Z491⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2156,(R Z5671 u100 100),Z2156,Z2156⟩,⟨(R u64 Z3216 64),Z6775,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7180,(R u65 Z30 65)⟩,⟨Z714,(R Z4732 u126 126),Z714,Z714⟩,⟨(R u93 Z1488 93),(R Z5237 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6038,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7421 u80 80),(R u65 Z232 65)⟩,⟨(R Z957 u20 20),(R Z4847 u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6288,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z362,Z4052,Z7678,Z362⟩,⟨Z1181,(R Z4969 u100 100),Z1181,Z1181⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z4294 u20 20) u84 84),Z512,Z512⟩,⟨Z1356,Z5095,Z1356,Z1356⟩,⟨(R u35 Z2207 35),Z5732,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6829,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z7233,(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z4751,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5270 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R Z6112 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z275,Z3797,(R Z7462 u80 80),Z275⟩,⟨(R u93 Z1077 93),Z4884,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨(R u113 Z2720 113),(R Z6344 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4118,Z7746,Z391⟩,⟨(R u56 Z1210 56),Z5001,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5575 u126 126),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z3020 u60 60),Z6662,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z551,(R Z4362 u126 126),Z551,Z551⟩,⟨Z1392,(R Z5136 u126 126),Z1392,Z1392⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5781 u100 100) u126 126),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3357,Z6874,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3613,Z7285,(R u35 (R u1 Z101 1) 35)⟩,⟨Z789,Z4773,Z789,Z789⟩,⟨(R u29 Z1564 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6156,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z296,Z3866,Z7507,Z296⟩,⟨Z1124,Z4920,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5462 u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6426,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5028,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5618,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6748,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z573,Z4528,Z573,Z573⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5923,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3403,Z6978,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3465,Z7124,(R (R u1 Z18 1) u33 33)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4620,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z6000,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z178,Z3679,Z7373,Z178⟩,⟨(R Z904 u20 20),Z4817,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u64 Z1625 64),(R (R Z5356 u20 20) u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2555 113),Z6250,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4006,Z7646,(R Z350 u103 103)⟩,⟨Z1154,(R (R Z4947 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1960,Z5514,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6496,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z497,(R (R Z4265 u20 20) u84 84),Z497,Z497⟩,⟨Z1336,(R (R Z5075 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u108 Z2166 108),(R Z5696 u126 126),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3260 u128 128),(R Z6785 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7190 u80 80),Z35⟩,⟨(R Z720 u80 80),Z4736,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5248 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6054,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3741,(R Z7429 u80 80),Z247⟩,⟨Z979,(R Z4857 u126 126),Z979,Z979⟩,⟨Z1729,(R (R (R Z5381 u20 20) u84 84) u100 100),Z1729,Z1729⟩,⟨(R u113 Z2605 113),(R Z6310 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z367,(R (R Z4060 u20 20) u84 84),Z7692,Z367⟩,⟨Z1192,Z4978,Z1192,Z1192⟩,⟨(R u39 (R u35 Z1982 35) 39),(R Z5544 u100 100),(R u39 (R u35 Z1982 35) 39),(R u39 (R u35 Z1982 35) 39)⟩,⟨(R u113 Z2939 113),Z6564,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z522,(R (R Z4310 u20 20) u84 84),Z522,Z522⟩,⟨Z1360,Z5101,Z1360,Z1360⟩,⟨(R u108 Z2219 108),Z5742,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3320,Z6835,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,Z7249,(R u65 Z67 65)⟩,⟨Z776,Z4755,Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5276 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z284,Z3830,(R Z7474 u80 80),Z284⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5430,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u56 Z2749 56),Z6369,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4126 u20 20) u84 84),Z7759,(R Z400 u80 80)⟩,⟨(R u56 Z1217 56),Z5006,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z2037 39),(R Z5586 u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3029 124),Z6676,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z559,Z4420,Z559,Z559⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R Z5805 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3368,(R Z6932 u80 80),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7303 u80 80),(R u65 Z115 65)⟩,⟨Z793,(R Z4782 u126 126),Z793,Z793⟩,⟨(R u29 Z1568 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R Z6174 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3876,Z7540,Z300⟩,⟨Z1133,Z4925,Z1133,Z1133⟩,⟨(R Z1920 u103 103),(R Z5468 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2807 39),Z6436,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z459,Z4200,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5042,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z5636 u126 126),Z2083,Z2083⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6754,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z582,(R Z4546 u126 126),Z582,Z582⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5176 u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z5958,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,Z7027,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7148,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4686 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5213,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6012,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3708,Z7386,(R (R Z191 u84 84) u100 100)⟩,⟨Z926,Z4829,Z926,Z926⟩,⟨Z1643,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1643,Z1643⟩,⟨Z2574,Z6270,Z2574,Z2574⟩⟩,⟨⟨Z354,Z4016,Z7661,Z354⟩,⟨Z1165,(R Z4956 u100 100),Z1165,Z1165⟩,⟨Z1964,Z5520,Z1964,Z1964⟩,⟨(R u56 Z2853 56),Z6518,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z504,(R (R Z4272 u20 20) u84 84),Z504,Z504⟩,⟨Z1345,(R (R Z5081 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u108 Z2177 108),(R Z5711 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3267 64),(R Z6791 u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R Z7197 u80 80),(R u1 Z39 1)⟩,⟨Z729,Z4740,Z729,Z729⟩,⟨(R u93 Z1496 93),Z5257,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2450,Z6080,Z2450,Z2450⟩⟩,⟨⟨Z261,Z3761,(R Z7439 u80 80),Z261⟩,⟨(R Z985 u84 84),(R Z4862 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1736 u33 33),(R (R (R Z5401 u20 20) u84 84) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2628,(R Z6328 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z378,Z4078,Z7708,Z378⟩,⟨Z1196,Z4982,Z1196,Z1196⟩,⟨(R u39 (R u35 Z1990 35) 39),(R Z5550 u100 100),(R u39 (R u35 Z1990 35) 39),(R u39 (R u35 Z1990 35) 39)⟩,⟨(R Z2970 u60 60),Z6614,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z533,Z4322,Z533,Z533⟩,⟨Z1370,Z5109,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5756 u100 100),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3333,Z6846,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,Z7266,(R u65 Z71 65)⟩,⟨Z781,Z4759,Z781,Z781⟩,⟨(R u93 Z1529 93),Z5298,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),Z6130,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3848,(R Z7481 u80 80),Z288⟩,⟨Z1108,Z4909,Z1108,Z1108⟩,⟨(R u35 Z1824 35),(R Z5441 u126 126),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2779,Z6378,Z2779,Z2779⟩⟩,⟨⟨(R Z404 u80 80),Z4146,Z7806,(R Z404 u80 80)⟩,⟨Z1230,(R Z5014 u100 100),Z1230,Z1230⟩,⟨(R u56 Z2042 56),Z5601,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3034 124),Z6683,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,(R Z4462 u126 126),Z563,Z563⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z5841 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z6941 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7335,(R u65 Z126 65)⟩,⟨Z797,(R (R Z4788 u20 20) u84 84),Z797,Z797⟩,⟨(R u93 Z1582 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6194,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3881,Z7544,(R u39 Z316 39)⟩,⟨Z1138,Z4930,Z1138,Z1138⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R Z2835 u120 120),Z6454,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z472,(R Z4216 u100 100),Z472,Z472⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z5645 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6760,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z594,(R Z4553 u100 100),Z594,Z594⟩,⟨Z1440,(R Z5185 u126 126),Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z5968,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3433,(R Z7070 u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7163,(R u65 Z26 65)⟩,⟨Z693,(R Z4704 u126 126),Z693,Z693⟩,⟨(R u93 Z1484 93),Z5228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6024,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z7406 u80 80),(R u1 Z195 1)⟩,⟨(R Z932 u84 84),(R Z4839 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5368 u20 20) u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2586 49),Z6278,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z358,(R Z4044 u126 126),Z7673,Z358⟩,⟨Z1177,(R Z4964 u126 126),Z1177,Z1177⟩,⟨Z1969,Z5526,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6546,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z508,(R (R Z4286 u20 20) u84 84),Z508,Z508⟩,⟨Z1351,Z5089,Z1351,Z1351⟩,⟨Z2187,Z5719,Z2187,Z2187⟩,⟨(R u64 Z3274 64),Z6821,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7203,(R u1 Z43 1)⟩,⟨Z748,Z4745,Z748,Z748⟩,⟨(R u29 Z1501 29),Z5263,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2466 108),Z6102,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z268,Z3771,(R Z7447 u80 80),Z268⟩,⟨(R u29 Z1044 29),Z4869,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1759 u100 100),(R (R (R Z5410 u20 20) u84 84) u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2682 49),(R Z6336 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z4094,Z7725,Z383⟩,⟨Z1203,Z4991,Z1203,Z1203⟩,⟨(R u39 Z2001 39),Z5558,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2997 u126 126),Z6654,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z544,(R Z4332 u100 100),Z544,Z544⟩,⟨Z1383,(R Z5117 u100 100),Z1383,Z1383⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5772 u100 100) u126 126),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7278,(R u1 Z91 1)⟩,⟨Z785,Z4767,Z785,Z785⟩,⟨Z1553,(R Z5312 u126 126),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6146,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3855,Z7501,Z292⟩,⟨Z1118,Z4914,Z1118,Z1118⟩,⟨Z1831,(R Z5454 u100 100),Z1831,Z1831⟩,⟨(R (R Z2784 u120 120) u126 126),Z6408,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z429,Z4164,Z7833,Z429⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5020 u100 100),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2048,(R Z5610 u100 100),Z2048,Z2048⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6726,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z567,(R Z4513 u100 100),Z567,Z567⟩,⟨Z1410,(R Z5152 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z5868 u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z6951,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3644,Z7348,Z159⟩,⟨Z803,(R (R (R Z4797 u20 20) u84 84) u126 126),Z803,Z803⟩,⟨(R u93 Z1592 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z6214,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3974,Z7592,Z331⟩,⟨Z1143,(R (R Z4937 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1945,(R Z5492 u126 126),Z1945,Z1945⟩,⟨(R u56 Z2841 56),Z6472,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z482,Z4252,Z482,Z482⟩,⟨Z1318,Z5062,Z1318,Z1318⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6769,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4581 u100 100) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1451,(R (R Z5194 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u45 Z2336 45),Z5978,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z7080 u80 80),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7108,(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z4600,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3672,Z7358,(R Z166 u20 20)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4808,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1620,(R (R (R Z5350 u20 20) u84 84) u126 126),Z1620,Z1620⟩,⟨(R u113 Z2552 113),Z6242,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z347,(R (R Z3986 u20 20) u84 84),Z7638,Z347⟩,⟨Z1148,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1148,Z1148⟩,⟨Z1953,(R Z5508 u126 126),Z1953,Z1953⟩,⟨(R u56 Z2846 56),Z6482,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z492,(R (R Z4261 u20 20) u84 84),Z492,Z492⟩,⟨Z1328,(R Z5071 u126 126),Z1328,Z1328⟩,⟨(R Z2158 u44 44),Z5674,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3237,Z6777,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7183,(R u65 Z31 65)⟩,⟨Z715,Z4733,Z715,Z715⟩,⟨(R u93 Z1489 93),Z5242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R Z6042 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R Z7423 u80 80),(R u65 Z233 65)⟩,⟨(R Z959 u20 20),(R Z4849 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6294 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z364,Z4054,Z7680,Z364⟩,⟨Z1182,Z4973,Z1182,Z1182⟩,⟨Z1975,(R Z5540 u126 126),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z516,(R (R Z4296 u20 20) u84 84),Z516,Z516⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨(R u35 Z2209 35),(R Z5736 u126 126),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,Z7234,(R u65 Z64 65)⟩,⟨(R Z772 u80 80),(R (R Z4752 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5271 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2494 49),Z6114,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z276,Z3799,(R Z7463 u80 80),Z276⟩,⟨(R u93 Z1082 93),(R Z4896 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 (R u35 Z1770 35) 39),Z5424,(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u113 Z2726 113),Z6350,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z4120,Z7754,Z392⟩,⟨(R u56 Z1211 56),(R Z5002 u100 100),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z2034 39),Z5576,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3021 u60 60),Z6666,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z555,(R Z4364 u126 126),Z555,Z555⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R Z5782 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R Z7296 u80 80),(R u1 Z102 1)⟩,⟨Z790,(R Z4774 u100 100),Z790,Z790⟩,⟨(R u29 Z1565 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),Z6162,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z297,Z3868,Z7514,Z297⟩,⟨Z1125,(R (R Z4921 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5463,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6428,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4190 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5036,Z1254,Z1254⟩,⟨(R (R Z2080 u103 103) u120 120),Z5619,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6749 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z576,Z4530,Z576,Z576⟩,⟨Z1416,(R Z5163 u126 126),Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z5939,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z6996,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7131,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4666 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),Z5208,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),Z6006,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3682,Z7375,(R Z188 u84 84)⟩,⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1626 64),(R (R Z5357 u20 20) u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2556 113),Z6254,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4008,Z7647,(R Z351 u103 103)⟩,⟨Z1155,(R (R (R Z4950 u20 20) u84 84) u126 126),Z1155,Z1155⟩,⟨Z1961,Z5515,Z1961,Z1961⟩,⟨(R u56 Z2850 56),Z6510,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z498,(R (R Z4266 u20 20) u84 84),Z498,Z498⟩,⟨Z1341,(R (R Z5076 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2171,Z5697,Z2171,Z2171⟩,⟨(R Z3261 u128 128),(R Z6787 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R Z7191 u80 80),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4737,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5252,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6062,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z250,Z3756,(R Z7430 u80 80),Z250⟩,⟨Z980,Z4858,Z980,Z980⟩,⟨Z1730,(R (R Z5384 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u113 Z2612 113),(R Z6312 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z370,Z4062,Z7693,Z370⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨(R u39 (R u35 Z1983 35) 39),(R Z5545 u100 100),(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨Z2942,Z6606,Z2942,Z2942⟩⟩,⟨⟨Z525,(R (R Z4312 u20 20) u84 84),Z525,Z525⟩,⟨Z1365,Z5102,Z1365,Z1365⟩,⟨(R u108 Z2225 108),(R Z5745 u126 126),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7251,(R u65 Z68 65)⟩,⟨Z778,Z4756,Z778,Z778⟩,⟨(R u29 Z1510 29),Z5279,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z6124,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3842,(R Z7475 u80 80),Z285⟩,⟨Z1096,(R (R Z4905 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u35 Z1819 35),Z5434,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u56 Z2750 56),Z6370,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4128 u20 20) u84 84),Z7761,(R Z401 u80 80)⟩,⟨(R u56 Z1221 56),Z5007,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5593,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3030 124),Z6678,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨Z1400,Z5142,Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z5806,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3370,(R Z6934 u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7305 u80 80),(R u65 Z116 65)⟩,⟨Z794,(R (R Z4784 u20 20) u84 84),Z794,Z794⟩,⟨(R u29 Z1569 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),(R Z6176 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3877,Z7541,Z308⟩,⟨Z1134,Z4926,Z1134,Z1134⟩,⟨Z1924,(R (R Z5471 u100 100) u126 126),Z1924,Z1924⟩,⟨Z2828,Z6442,Z2828,Z2828⟩⟩,⟨⟨Z462,Z4202,Z462,Z462⟩,⟨(R u93 Z1287 93),(R Z5045 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6756,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4548 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5178,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2329,Z5962,Z2329,Z2329⟩,⟨Z3424,Z7029,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7158,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4688 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1478 29),(R Z5220 u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2386 45),Z6014,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3710,Z7390,(R (R Z192 u84 84) u100 100)⟩,⟨Z927,Z4831,Z927,Z927⟩,⟨(R Z1653 u80 80),(R (R Z5364 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,Z6272,Z2575,Z2575⟩⟩,⟨⟨Z355,Z4028,Z7662,Z355⟩,⟨Z1167,Z4957,Z1167,Z1167⟩,⟨Z1966,Z5521,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6520,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z505,(R (R (R Z4274 u20 20) u84 84) u100 100),Z505,Z505⟩,⟨Z1347,(R (R Z5082 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u108 Z2178 108),(R Z5712 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u64 Z3268 64),Z6794,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,(R Z7198 u80 80),(R u1 Z40 1)⟩,⟨Z745,(R Z4741 u100 100),Z745,Z745⟩,⟨(R u93 Z1497 93),(R Z5258 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2451 64),Z6082,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z262,Z3763,(R Z7440 u80 80),Z262⟩,⟨(R Z986 u84 84),(R Z4863 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1737 u33 33),(R (R Z5403 u20 20) u84 84),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6330 u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z379,Z4080,Z7710,Z379⟩,⟨Z1198,Z4985,Z1198,Z1198⟩,⟨(R u39 (R u35 Z1994 35) 39),Z5552,(R u39 (R u35 Z1994 35) 39),(R u39 (R u35 Z1994 35) 39)⟩,⟨(R u124 Z2976 124),Z6616,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z536,Z4326,Z536,Z536⟩,⟨Z1374,(R Z5113 u126 126),Z1374,Z1374⟩,⟨(R u108 Z2272 108),(R (R Z5759 u100 100) u126 126),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3335,Z6857,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7267,Z88⟩,⟨Z782,Z4761,Z782,Z782⟩,⟨(R u93 Z1531 93),(R Z5301 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6132,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3850,(R Z7484 u80 80),Z289⟩,⟨Z1111,Z4910,Z1111,Z1111⟩,⟨(R u35 Z1825 35),(R Z5444 u100 100),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6382,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4148,Z7808,(R Z405 u80 80)⟩,⟨Z1235,(R Z5015 u100 100),Z1235,Z1235⟩,⟨(R u56 Z2044 56),Z5602,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3035 124),Z6684,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4466,Z564,Z564⟩,⟨Z1407,(R Z5148 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z5842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3376,(R Z6942 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7337,(R u65 Z128 65)⟩,⟨Z798,(R (R (R Z4789 u20 20) u84 84) u100 100),Z798,Z798⟩,⟨(R u93 Z1583 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3883,Z7552,(R u39 Z320 39)⟩,⟨Z1140,Z4932,Z1140,Z1140⟩,⟨Z1940,(R Z5479 u126 126),Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),Z6456,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4220,Z475,Z475⟩,⟨Z1307,(R Z5056 u126 126),Z1307,Z1307⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6761,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4556 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 Z1443 124),Z5186,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),(R Z5970 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R Z7072 u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7165,(R u65 Z27 65)⟩,⟨Z694,Z4706,Z694,Z694⟩,⟨(R u93 Z1485 93),Z5229,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6030,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z218,Z3719,(R Z7407 u80 80),Z218⟩,⟨(R Z933 u84 84),Z4840,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5371 u20 20) u84 84) u126 126),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6280,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z359,Z4046,Z7674,Z359⟩,⟨Z1178,Z4965,Z1178,Z1178⟩,⟨Z1971,(R Z5530 u126 126),Z1971,Z1971⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6548,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z509,(R (R Z4288 u20 20) u84 84),Z509,Z509⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6823,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,Z7207,(R u1 Z44 1)⟩,⟨Z750,Z4746,Z750,Z750⟩,⟨(R u29 Z1502 29),(R Z5266 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2472 108),Z6106,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z269,Z3773,(R Z7448 u80 80),Z269⟩,⟨(R u29 Z1056 29),Z4871,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1760 u100 100),(R (R Z5411 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2708 113),(R Z6341 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z4100,Z7742,Z385⟩,⟨Z1204,(R Z4992 u100 100),Z1204,Z1204⟩,⟨Z2030,Z5566,Z2030,Z2030⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4334,Z545,Z545⟩,⟨Z1388,Z5121,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5773 u100 100),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3591,Z7279,(R u35 (R u1 Z92 1) 35)⟩,⟨Z786,(R (R Z4768 u20 20) u84 84),Z786,Z786⟩,⟨(R u29 Z1554 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3856,Z7502,Z293⟩,⟨Z1119,Z4915,Z1119,Z1119⟩,⟨Z1834,Z5455,Z1834,Z1834⟩,⟨(R Z2785 u126 126),Z6410,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7835,(R u65 Z434 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5022,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),(R Z5611 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3082 124),Z6736,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z568,(R Z4516 u100 100),Z568,Z568⟩,⟨Z1411,(R (R Z5155 u100 100) u126 126),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z5879,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,Z6954,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,Z7349,(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4798 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6228,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,Z3976,Z7618,Z332⟩,⟨Z1144,(R (R Z4938 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1947,(R Z5497 u126 126),Z1947,Z1947⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6474,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z483,(R (R Z4254 u20 20) u84 84),Z483,Z483⟩,⟨Z1321,(R Z5063 u100 100),Z1321,Z1321⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨(R u64 Z3169 64),Z6771,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z605,(R (R Z4582 u100 100) u126 126),Z605,Z605⟩,⟨(R u124 Z1452 124),(R (R Z5196 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2337 45),Z5982,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,Z7087,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z7112,(R u1 Z8 1)⟩,⟨Z618,(R Z4614 u126 126),Z618,Z618⟩,⟨(R u29 Z1469 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),Z5992,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3675,Z7371,(R Z167 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4811 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1623,(R (R Z5352 u20 20) u84 84),Z1623,Z1623⟩,⟨(R u113 Z2553 113),Z6246,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3996,Z7639,(R Z348 u103 103)⟩,⟨Z1149,(R (R Z4943 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1954,(R Z5511 u100 100),Z1954,Z1954⟩,⟨(R u56 Z2847 56),Z6486,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z495,(R (R Z4262 u20 20) u84 84),Z495,Z495⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨(R Z2159 u44 44),Z5687,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3258 u128 128),(R Z6782 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7185,(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4734,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5245 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6046,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R Z7426 u80 80),(R u65 Z239 65)⟩,⟨(R Z960 u20 20),Z4850,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z6298 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z4056,Z7689,Z365⟩,⟨Z1184,Z4974,Z1184,Z1184⟩,⟨Z1976,Z5541,Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z6558,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,(R (R (R Z4306 u20 20) u84 84) u126 126),Z518,Z518⟩,⟨Z1358,Z5097,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z5738,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7240,(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z4753,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5272 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6118,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z281,Z3800,(R Z7464 u80 80),Z281⟩,⟨(R u93 Z1083 93),Z4897,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 (R u35 Z1782 35) 39),Z5425,(R u39 (R u35 Z1782 35) 39),(R u39 (R u35 Z1782 35) 39)⟩,⟨Z2734,Z6354,Z2734,Z2734⟩⟩,⟨⟨Z395,Z4122,Z7755,Z395⟩,⟨Z1215,Z5003,Z1215,Z1215⟩,⟨(R u39 Z2035 39),(R Z5579 u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3023 u60 60),Z6668,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,Z4378,Z556,Z556⟩,⟨Z1394,(R Z5138 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R (R Z5788 u100 100) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3363,(R Z6902 u80 80),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3615,(R Z7299 u80 80),(R u35 (R u1 Z103 1) 35)⟩,⟨Z791,Z4775,Z791,Z791⟩,⟨(R u29 Z1566 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6164,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z298,Z3874,Z7523,Z298⟩,⟨Z1127,Z4922,Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R Z5464 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2796 56),Z6430,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4192 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),(R Z5040 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5623 u126 126),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3093 124),Z6750,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z577,Z4532,Z577,Z577⟩,⟨Z1419,Z5164,Z1419,Z1419⟩,⟨(R u109 Z2325 109),Z5947,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7011,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7132,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4670,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z5211,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6008,Z2382,Z2382⟩⟩,⟨⟨(R Z189 u100 100),Z3684,Z7383,(R Z189 u100 100)⟩,⟨(R Z907 u20 20),(R Z4824 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1627,(R (R Z5358 u20 20) u84 84),Z1627,Z1627⟩,⟨(R u113 Z2557 113),Z6256,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4010 u100 100),Z7648,(R Z352 u103 103)⟩,⟨Z1158,(R (R Z4951 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6512,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z502,(R (R Z4268 u20 20) u84 84),Z502,Z502⟩,⟨Z1342,(R (R Z5077 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u108 Z2175 108),(R Z5708 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3263,(R Z6788 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7192 u80 80),(R u1 Z37 1)⟩,⟨Z722,Z4738,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6070,Z2435,Z2435⟩⟩,⟨⟨Z255,Z3758,(R Z7432 u80 80),Z255⟩,⟨(R Z983 u84 84),(R Z4859 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1734 u33 33),(R (R Z5385 u20 20) u84 84),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2614 113),(R Z6318 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z4070,Z7706,Z372⟩,⟨Z1194,Z4980,Z1194,Z1194⟩,⟨(R u39 (R u35 Z1984 35) 39),(R Z5546 u100 100),(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨Z528,Z4314,Z528,Z528⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R Z2241 u99 99),Z5746,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3326,Z6843,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7252,(R u65 Z69 65)⟩,⟨Z779,Z4757,Z779,Z779⟩,⟨(R u93 Z1527 93),(R Z5283 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3843,(R Z7477 u80 80),Z286⟩,⟨Z1106,Z4906,Z1106,Z1106⟩,⟨(R u35 Z1821 35),Z5436,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2754,Z6371,Z2754,Z2754⟩⟩,⟨⟨Z402,Z4130,Z7803,Z402⟩,⟨(R Z1222 u20 20),(R Z5010 u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z2039 39),(R Z5596 u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3031 124),Z6681,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z561,Z4426,Z561,Z561⟩,⟨Z1402,Z5143,Z1402,Z1402⟩,⟨(R u45 Z2308 45),(R Z5809 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3372,(R Z6936 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7308,(R u65 Z117 65)⟩,⟨Z795,(R (R Z4785 u20 20) u84 84),Z795,Z795⟩,⟨(R u93 Z1580 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6178,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3878,Z7542,(R u39 Z309 39)⟩,⟨Z1135,(R Z4927 u100 100),Z1135,Z1135⟩,⟨Z1931,(R Z5472 u100 100),Z1931,Z1931⟩,⟨Z2831,Z6444,Z2831,Z2831⟩⟩,⟨⟨Z466,Z4210,Z466,Z466⟩,⟨(R u93 Z1292 93),Z5046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R Z5641 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6758,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z591 u44 44),Z4550,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5181 u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z5964,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R Z7053 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7159,(R u65 Z24 65)⟩,⟨Z671,Z4692,Z671,Z671⟩,⟨(R u29 Z1479 29),Z5224,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6016,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3713,(R Z7399 u80 80),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z930 u84 84),Z4833,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z5366 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6274,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z356,Z4030,Z7663,Z356⟩,⟨Z1172,Z4960,Z1172,Z1172⟩,⟨Z1967,(R Z5522 u100 100),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6538,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z506,(R (R (R Z4276 u20 20) u84 84) u100 100),Z506,Z506⟩,⟨Z1348,(R (R Z5083 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2180,(R (R Z5715 u100 100) u126 126),Z2180,Z2180⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6798,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R Z7199 u80 80),(R u1 Z41 1)⟩,⟨Z746,Z4742,Z746,Z746⟩,⟨(R u93 Z1498 93),Z5259,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2455 64),Z6086,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z263,Z3765,(R Z7442 u80 80),Z263⟩,⟨Z988,(R (R Z4866 u100 100) u126 126),Z988,Z988⟩,⟨Z1755,(R (R (R Z5406 u20 20) u84 84) u126 126),Z1755,Z1755⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z6332 u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z380,(R Z4084 u100 100),Z7718,Z380⟩,⟨Z1200,(R Z4989 u126 126),Z1200,Z1200⟩,⟨(R u39 (R u35 Z1995 35) 39),Z5553,(R u39 (R u35 Z1995 35) 39),(R u39 (R u35 Z1995 35) 39)⟩,⟨(R u124 Z2987 124),Z6618,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z539,Z4328,Z539,Z539⟩,⟨Z1377,Z5114,Z1377,Z1377⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5760 u100 100),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,Z7268,(R u1 Z89 1)⟩,⟨Z783,Z4763,Z783,Z783⟩,⟨(R u93 Z1532 93),Z5302,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),Z6138,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3852,(R Z7486 u80 80),Z290⟩,⟨Z1114,(R Z4911 u100 100),Z1114,Z1114⟩,⟨(R u35 Z1828 35),Z5448,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6386,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z406,(R Z4152 u100 100),Z7809,Z406⟩,⟨Z1241,(R Z5016 u100 100),Z1241,Z1241⟩,⟨Z2045,(R Z5606 u126 126),Z2045,Z2045⟩,⟨Z3044,Z6694,Z3044,Z3044⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨Z1408,(R Z5150 u100 100),Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R Z5852 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,(R Z6944 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3641,Z7339,(R Z139 u99 99)⟩,⟨Z801,(R (R Z4793 u20 20) u84 84),Z801,Z801⟩,⟨(R u93 Z1590 93),(R (R (R Z5338 u20 20) u84 84) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6210,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z321,Z3884,Z7553,Z321⟩,⟨Z1141,(R Z4935 u126 126),Z1141,Z1141⟩,⟨Z1942,Z5480,Z1942,Z1942⟩,⟨(R (R Z2837 u103 103) u120 120),Z6462,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R Z4246 u126 126),Z478,Z478⟩,⟨Z1309,(R (R Z5057 u20 20) u84 84),Z1309,Z1309⟩,⟨Z2136,(R Z5652 u126 126),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6764 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z599,(R Z4564 u100 100),Z599,Z599⟩,⟨(R u124 Z1446 124),(R Z5192 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2334 45),(R Z5972 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R Z7074 u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7173 u80 80),(R u65 Z28 65)⟩,⟨Z695,Z4708,Z695,Z695⟩,⟨(R u93 Z1486 93),Z5234,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6034,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7409 u80 80),(R u65 Z221 65)⟩,⟨Z934,Z4843,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5372 u20 20) u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),Z6282,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z4048,Z7675,Z360⟩,⟨Z1179,Z4967,Z1179,Z1179⟩,⟨Z1972,(R Z5532 u100 100),Z1972,Z1972⟩,⟨(R u56 Z2859 56),Z6550,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z510,(R (R Z4290 u20 20) u84 84),Z510,Z510⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨(R u35 Z2203 35),(R Z5723 u126 126),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6824,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,Z7230,(R u1 Z45 1)⟩,⟨Z767,(R Z4749 u126 126),Z767,Z767⟩,⟨(R u29 Z1503 29),Z5267,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6108,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z270,Z3793,(R Z7449 u80 80),Z270⟩,⟨(R u93 Z1070 93),(R Z4874 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u100 100),(R (R (R Z5417 u20 20) u84 84) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2713 113),(R Z6342 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,(R Z4114 u126 126),Z7743,Z386⟩,⟨(R u56 Z1205 56),Z4997,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z2031 39),(R Z5570 u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3015,Z6658,Z3015,Z3015⟩⟩,⟨⟨Z548,Z4336,Z548,Z548⟩,⟨Z1390,(R Z5125 u126 126),Z1390,Z1390⟩,⟨(R u108 Z2281 108),(R (R Z5777 u100 100) u126 126),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7281,(R u1 Z99 1)⟩,⟨Z787,Z4770,Z787,Z787⟩,⟨(R u29 Z1555 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6150,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z294,Z3857,Z7504,Z294⟩,⟨Z1121,Z4916,Z1121,Z1121⟩,⟨Z1837,Z5458,Z1837,Z1837⟩,⟨(R (R Z2786 u120 120) u126 126),Z6412,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u126 126),Z7844,(R u65 Z440 65)⟩,⟨(R Z1251 u120 120),Z5023,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2050 56),(R (R Z5615 u100 100) u126 126),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6742,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z570,Z4520,Z570,Z570⟩,⟨Z1412,(R Z5156 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z5899,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,Z6976,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3649,Z7354,Z163⟩,⟨(R u49 (R u1 Z846 1) 49),Z4800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),(R (R (R Z5342 u20 20) u84 84) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6234 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3978,Z7625,Z334⟩,⟨Z1145,(R (R Z4939 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1948,Z5498,Z1948,Z1948⟩,⟨(R u56 Z2843 56),Z6476,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z485,(R (R Z4256 u20 20) u84 84),Z485,Z485⟩,⟨Z1322,Z5064,Z1322,Z1322⟩,⟨Z2154,(R Z5661 u126 126),Z2154,Z2154⟩,⟨Z3183,Z6773,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4584 u100 100) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1455 124),(R (R Z5197 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2338 45),Z5984,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,Z7089,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z7113,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4616 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R (R (R Z5206 u20 20) u84 84) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z5998,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3677,Z7372,Z172⟩,⟨Z883,(R Z4816 u100 100),Z883,Z883⟩,⟨(R u64 Z1624 64),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),Z6248,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3998,Z7644,(R Z349 u103 103)⟩,⟨Z1153,(R (R Z4946 u20 20) u84 84),Z1153,Z1153⟩,⟨Z1957,Z5512,Z1957,Z1957⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6494,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z496,(R (R Z4264 u20 20) u84 84),Z496,Z496⟩,⟨Z1335,(R (R Z5073 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u108 Z2164 108),Z5693,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3259 u128 128),(R Z6783 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7188 u80 80),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),(R (R Z4735 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),Z5247,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6050,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z244,Z3739,(R Z7428 u80 80),Z244⟩,⟨Z962,Z4854,Z962,Z962⟩,⟨Z1723,(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z6302 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,(R (R Z4058 u20 20) u84 84),Z7691,Z366⟩,⟨Z1190,(R Z4977 u126 126),Z1190,Z1190⟩,⟨(R u39 (R u35 Z1978 35) 39),(R Z5542 u100 100),(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨(R u113 Z2934 113),Z6562,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,(R (R (R Z4308 u20 20) u84 84) u126 126),Z519,Z519⟩,⟨Z1359,(R Z5100 u126 126),Z1359,Z1359⟩,⟨(R u108 Z2218 108),(R Z5741 u126 126),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,Z7243,(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4754,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5275 u100 100) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3823,(R Z7466 u80 80),Z282⟩,⟨Z1091,(R Z4903 u126 126),Z1091,Z1091⟩,⟨(R u39 (R u35 Z1783 35) 39),(R Z5429 u126 126),(R u39 (R u35 Z1783 35) 39),(R u39 (R u35 Z1783 35) 39)⟩,⟨(R u56 Z2748 56),Z6362,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z398,Z4124,Z7757,Z398⟩,⟨(R u56 Z1216 56),Z5005,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5580,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3026 124),Z6674,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z557,(R Z4384 u100 100),Z557,Z557⟩,⟨Z1395,Z5139,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z5796,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3366,Z6909,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3616,(R Z7302 u80 80),(R u35 (R u1 Z104 1) 35)⟩,⟨Z792,Z4779,Z792,Z792⟩,⟨(R u29 Z1567 29),(R (R (R Z5325 u20 20) u84 84) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6170,Z2522,Z2522⟩⟩,⟨⟨Z299,Z3875,Z7526,Z299⟩,⟨Z1132,Z4924,Z1132,Z1132⟩,⟨(R u109 Z1906 109),(R Z5467 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6434,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨(R u93 Z1281 93),Z5041,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5632,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6753,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨Z1425,Z5172,Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z5954,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3418,Z7022,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7147,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4672,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5212 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z6010,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3688,Z7384,(R (R Z190 u84 84) u100 100)⟩,⟨Z908,(R Z4828 u100 100),Z908,Z908⟩,⟨Z1637,(R (R (R Z5361 u20 20) u84 84) u126 126),Z1637,Z1637⟩,⟨(R u113 Z2558 113),Z6262,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,(R Z4012 u100 100),Z7650,Z353⟩,⟨Z1160,Z4955,Z1160,Z1160⟩,⟨Z1963,(R Z5519 u126 126),Z1963,Z1963⟩,⟨(R u56 Z2852 56),Z6514,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z503,(R (R Z4270 u20 20) u84 84),Z503,Z503⟩,⟨Z1344,(R (R (R Z5078 u20 20) u84 84) u100 100),Z1344,Z1344⟩,⟨(R u108 Z2176 108),(R Z5710 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6789 u80 80),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7194 u80 80),(R u1 Z38 1)⟩,⟨Z724,Z4739,Z724,Z724⟩,⟨(R u93 Z1495 93),(R Z5256 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2449 64),Z6078,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z256,Z3759,(R Z7436 u80 80),Z256⟩,⟨(R Z984 u84 84),(R Z4861 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1735 u33 33),(R (R (R Z5388 u20 20) u84 84) u126 126),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2616 113),(R Z6326 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z377,Z4074,Z7707,Z377⟩,⟨Z1195,(R Z4981 u100 100),Z1195,Z1195⟩,⟨(R u39 (R u35 Z1989 35) 39),(R (R Z5549 u100 100) u126 126),(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨(R Z2967 u60 60),Z6610,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨Z1369,Z5108,Z1369,Z1369⟩,⟨(R u108 Z2269 108),(R Z5752 u126 126),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3328,Z6844,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7253,(R u65 Z70 65)⟩,⟨Z780,(R Z4758 u100 100),Z780,Z780⟩,⟨(R u93 Z1528 93),Z5284,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z6128,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z287,Z3847,(R Z7479 u80 80),Z287⟩,⟨Z1107,Z4907,Z1107,Z1107⟩,⟨(R u35 Z1822 35),Z5438,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2770,Z6372,Z2770,Z2770⟩⟩,⟨⟨(R Z403 u80 80),Z4138,Z7804,(R Z403 u80 80)⟩,⟨Z1229,Z5011,Z1229,Z1229⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5598 u100 100),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3032 124),Z6682,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z562,(R Z4430 u100 100),Z562,Z562⟩,⟨Z1403,(R Z5146 u126 126),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R Z5816 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z6938 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7312,(R u65 Z125 65)⟩,⟨Z796,(R (R Z4787 u20 20) u84 84),Z796,Z796⟩,⟨(R u93 Z1581 93),(R (R (R Z5330 u20 20) u84 84) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6186,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3879,Z7543,(R u39 Z310 39)⟩,⟨Z1137,Z4928,Z1137,Z1137⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨(R (R Z2834 u103 103) u120 120),Z6450,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4212,Z471,Z471⟩,⟨(R u93 Z1293 93),(R Z5049 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5642,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6759,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5182,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z5966,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3430,Z7064,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7161,(R u65 Z25 65)⟩,⟨Z682,(R Z4702 u126 126),Z682,Z682⟩,⟨(R u29 Z1483 29),(R Z5225 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6022,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z194,Z3715,(R Z7403 u80 80),Z194⟩,⟨(R Z931 u84 84),Z4838,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5367 u20 20) u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2579 49),Z6276,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,(R Z4042 u126 126),Z7665,Z357⟩,⟨Z1175,Z4961,Z1175,Z1175⟩,⟨Z1968,Z5525,Z1968,Z1968⟩,⟨(R u56 Z2856 56),Z6540,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z507,(R (R Z4280 u20 20) u84 84),Z507,Z507⟩,⟨Z1350,(R (R (R Z5086 u20 20) u84 84) u126 126),Z1350,Z1350⟩,⟨Z2182,(R Z5716 u100 100),Z2182,Z2182⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6819,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R Z7200 u80 80),(R u1 Z42 1)⟩,⟨Z747,Z4744,Z747,Z747⟩,⟨(R u93 Z1499 93),Z5262,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u44 44),Z6094,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z267,Z3767,(R Z7445 u80 80),Z267⟩,⟨Z1042,(R Z4867 u100 100),Z1042,Z1042⟩,⟨Z1756,(R (R Z5407 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2681,(R Z6334 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z382,Z4088,Z7723,Z382⟩,⟨Z1201,Z4990,Z1201,Z1201⟩,⟨(R u39 (R u35 Z1996 35) 39),(R Z5557 u126 126),(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨(R u124 Z2988 124),Z6622,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z543,(R Z4330 u100 100),Z543,Z543⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨(R u108 Z2275 108),(R Z5768 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,Z7270,(R u1 Z90 1)⟩,⟨Z784,(R Z4766 u126 126),Z784,Z784⟩,⟨(R u93 Z1534 93),Z5306,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z6140,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3854,Z7493,Z291⟩,⟨Z1117,Z4912,Z1117,Z1117⟩,⟨Z1830,(R Z5452 u126 126),Z1830,Z1830⟩,⟨(R Z2783 u120 120),Z6402,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4156,Z7810,(R u1 Z408 1)⟩,⟨(R Z1248 u84 84),(R (R Z5019 u100 100) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u56 Z2046 56),(R Z5608 u100 100),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3051,Z6696,Z3051,Z3051⟩⟩,⟨⟨Z566,(R Z4506 u126 126),Z566,Z566⟩,⟨Z1409,(R Z5151 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z5862 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z6947,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7345,Z141⟩,⟨Z802,(R (R Z4794 u20 20) u84 84),Z802,Z802⟩,⟨(R u93 Z1591 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6212,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3885,Z7559,Z328⟩,⟨Z1142,Z4936,Z1142,Z1142⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨(R (R Z2838 u103 103) u120 120),Z6470,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z480,(R Z4248 u126 126),Z480,Z480⟩,⟨Z1316,Z5058,Z1316,Z1316⟩,⟨Z2144,(R Z5653 u100 100),Z2144,Z2144⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6768,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4568 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1449 124),(R (R Z5193 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2335 45),Z5974,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R Z7078 u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7177,(R u65 Z29 65)⟩,⟨Z696,(R Z4730 u126 126),Z696,Z696⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6036,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R Z7419 u80 80),(R u65 Z227 65)⟩,⟨Z936,Z4844,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5373 u20 20) u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6286,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z361,Z4050,Z7676,Z361⟩,⟨Z1180,Z4968,Z1180,Z1180⟩,⟨Z1973,Z5533,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6552,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z511,(R (R Z4292 u20 20) u84 84),Z511,Z511⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨(R u35 Z2204 35),Z5724,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u64 Z3280 64),Z6825,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z7232,(R u65 Z62 65)⟩,⟨Z769,Z4750,Z769,Z769⟩,⟨(R u29 Z1504 29),(R Z5268 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z6110 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3794,(R Z7451 u80 80),Z273⟩,⟨(R u93 Z1076 93),Z4875,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u100 100),(R Z5421 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2719 113),(R Z6343 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,(R Z4116 u126 126),Z7744,Z389⟩,⟨Z1209,(R Z5000 u126 126),Z1209,Z1209⟩,⟨(R u39 Z2032 39),Z5571,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1391,Z5132,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z5778 u100 100),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3355,Z6872,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7284,(R u1 Z100 1)⟩,⟨Z788,Z4772,Z788,Z788⟩,⟨(R u29 Z1556 29),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6154,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z295,Z3861,Z7506,Z295⟩,⟨Z1122,(R Z4919 u126 126),Z1122,Z1122⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u126 126),Z7846,(R u65 Z441 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5027 u126 126),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2071,(R Z5616 u100 100),Z2071,Z2071⟩,⟨(R u124 Z3087 124),Z6744,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z571,Z4526,Z571,Z571⟩,⟨Z1413,Z5158,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z5907,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,Z6977,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,Z7356,(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4803 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R Z6236 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3980,Z7635,Z340⟩,⟨Z1146,(R (R Z4940 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1950,(R Z5501 u126 126),Z1950,Z1950⟩,⟨(R u56 Z2844 56),Z6478,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z486,(R (R Z4258 u20 20) u84 84),Z486,Z486⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z2155,(R Z5666 u100 100),Z2155,Z2155⟩,⟨Z3211,Z6774,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z607 108),(R Z4588 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1458 124),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),Z5986,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3458,Z7090,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30344 ok30344)
