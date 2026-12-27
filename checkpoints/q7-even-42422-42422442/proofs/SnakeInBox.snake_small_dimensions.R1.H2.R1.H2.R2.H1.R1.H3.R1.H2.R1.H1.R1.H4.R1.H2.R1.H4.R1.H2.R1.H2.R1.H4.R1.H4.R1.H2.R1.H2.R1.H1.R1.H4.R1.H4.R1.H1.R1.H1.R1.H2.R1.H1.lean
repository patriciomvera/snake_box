import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 130851414065166) (lf 57349)) (node (lf 999903581552459926) (lf 1008911876090257472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 864791188308672552) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 138002669158422) (lf 8523604055) (lf 8523604055))) (node (node (lf 2751668233) (lf 3178821) (lf 8560262110191096102934) (lf 2751668233)) (node (lf 11068532857727317475340) (lf 6715389545532692463640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 918828890439909420) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3482023) (lf 140753058660456) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 1008905281033994292) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523735143) (lf 8559964864919107715080) (lf 8523735143) (lf 8523735143))) (node (node (lf 7896026205551489900678) (lf 810734798842003486) (lf 1044949476047650886) (lf 7896026205551489900678)) (node (lf 417835) (lf 7527046288075924013086) (lf 417835) (lf 417835)) (node (lf 12691792317210438467608) (lf 138005219033115) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 78074720927756) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1597579) (lf 3522847) (lf 101165002326036) (lf 1597579)) (node (lf 99517413499013) (lf 1008918479804039244) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 109959619084328) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585337444088905816) (lf 13153894427) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 13624254603) (lf 3408207) (lf 140748495257636) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 8264952076524132401176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59929625468997) (lf 8264961095818015064110) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927719) (lf 138004280246376) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3416479) (lf 8560181053094384680996) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 7527082315773431414812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 123157516910646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941713) (lf 6789140484234552836104) (lf 1941713) (lf 1941713))) (node (node (lf 10330573028832560988168) (lf 13087522846) (lf 1108013065641574504) (lf 10330573028832560988168)) (node (lf 2056371) (lf 7379517371482252951582) (lf 2056371) (lf 2056371)) (node (lf 14564368537) (lf 1130534357481406472) (lf 14564368537) (lf 14564368537)) (node (lf 1108019664322756792) (lf 108861046964236) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 7305739396888977145876) (lf 11074084997)) (node (lf 127005338427527) (lf 1335422) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 7822203208151649861676) (lf 127008023044231) (lf 127008023044231)) (node (lf 827459) (lf 16846323828) (lf 827459) (lf 827459))) (node (node (lf 112710479093893) (lf 3293529) (lf 130854232637496) (lf 112710479093893)) (node (lf 1466419) (lf 900803496814116888) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 8265096203806836424750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621353597059760168) (lf 1130537662727225452) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7822230220957885309074) (lf 864780748853870616) (lf 1062963872409681958) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 105563585773596) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 1008911878103760960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675403390463279156) (lf 8707691939896383438856) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 972878684850667656) (lf 13087260712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 918821193858514974) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 1130534357749841932) (lf 1810635) (lf 1810635)) (node (lf 211114890362944) (lf 9445480640251838119948) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 134150485868566) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 7526983234382605828120) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333745161) (lf 100067101294636) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3228003) (lf 135253218738246) (lf 96217938911371)) (node (lf 64324987297813) (lf 86871887822876) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 105565196386356) (lf 7718232147) (lf 7718232147)) (node (lf 59930162339885) (lf 9076428662987640897544) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985504407) (lf 810737553593761820) (lf 7969885260326791331908) (lf 100615985504407)) (node (lf 12953526455) (lf 123155772080156) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 123158993305676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 972891877848842248) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 918833290969448500) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 94566456066088) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1130494775867523092) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 9445777877827245113356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 8560036925811680657422) (lf 77978150488493595035746308)) (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 12214255656) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 9076843001849941131286) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 6715398552731947221016) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769540) (lf 954857687458938924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3228021) (lf 140753461313646) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 7895981168451274506268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 7822284278442500816950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 101164197019656) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 878307491057238046) (lf 8560262136579375169606) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 774706005782396958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764505) (lf 1130485978969063432) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248985305) (lf 7305550241306580729868) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 872488965) (lf 3260709) (lf 118757188632596) (lf 872488965)) (node (lf 1026919682631049378) (lf 963886874261880899) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 112158642372648) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474265) (lf 13288824902) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 3375445) (lf 13960003622) (lf 1155085)) (node (lf 11745452175) (lf 7379517368183718068248) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 7527136368864564609070) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 138005219770486) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 3473791) (lf 9076770951952484466724) (lf 86321931657349)) (node (lf 105015777091751) (lf 810733703289798684) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105553) (lf 8707601867903835865096) (lf 2105553) (lf 2105553))) (node (node (lf 119307280507029) (lf 94568939094056) (lf 9076843038133824847960) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14564270233) (lf 1130481581190922252) (lf 14564270233) (lf 14564270233)) (node (lf 1040507) (lf 130851279847436) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 7969885233938512265236) (lf 13221601413)) (node (lf 1035927981061849222) (lf 6420169582758764707864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 6715425585324827770924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876611) (lf 16846340214) (lf 876611) (lf 876611))) (node (node (lf 918820095354028164) (lf 3473755) (lf 13960249412) (lf 918820095354028164)) (node (lf 7717969971) (lf 8265096191712208519192) (lf 7717969971) (lf 7717969971)) (node (lf 7449665551) (lf 963865986225324078) (lf 7449665551) (lf 7449665551)) (node (lf 1621353596925313064) (lf 1153059509289091182) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1237015) (lf 918823944382414872) (lf 9445705834526858215462) (lf 1237015)) (node (lf 35737953558553) (lf 109961632350236) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881991) (lf 918844283602698312) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662549) (lf 7969876220142187741192) (lf 16443662549) (lf 16443662549))) (node (node (lf 221203) (lf 864785697394393132) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 963857190132301854) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 16845488142) (lf 1827019) (lf 1827019)) (node (lf 17248821441) (lf 7969876222341210996748) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 8560027923010472411158) (lf 13355786375)) (node (lf 3154485291) (lf 711652312464211992) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7896071249239915102252) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 1130511270958104632) (lf 1990819) (lf 1990819))) (node (node (lf 95667109314694) (lf 3211625) (lf 15839395948) (lf 95667109314694)) (node (lf 101716973740197) (lf 819740897712603164) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 109963242962996) (lf 14295916691) (lf 14295916691)) (node (lf 1639370194860736556) (lf 7305577260705321746440) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 118209782161559) (lf 864780749122306076) (lf 972891881875374148) (lf 118209782161559)) (node (lf 12416622745) (lf 783713199668396062) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 123159530176596) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 8560262102494514708488) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873420) (lf 13087703092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 918829986595848232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 138002669142036) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 936831195394785294) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7969885230639977381902) (lf 1335429)) (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 11007123492) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 900803497552822404) (lf 3375433) (lf 108862657576996) (lf 900803497552822404)) (node (lf 12684992653) (lf 8264925054926368129048) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 1008900882987483180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1130538759554515012) (lf 16443547813) (lf 16443547813))) (node (node (lf 29138736029715) (lf 3162487) (lf 7305658340891777351716) (lf 29138736029715)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 8265042165009354391606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040927441) (lf 118756383326216) (lf 16040927441) (lf 16040927441))) (node (node (lf 48932092846103) (lf 918841536971112478) (lf 8707908146763358076998) (lf 48932092846103)) (node (lf 1548443) (lf 7527055295275178770462) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 1130494775062216712) (lf 14564384969) (lf 14564384969)) (node (lf 16443449529) (lf 8781289767206029213708) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 140747421515796) (lf 1409392645)) (node (lf 1368103) (lf 14362632278) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 116556688949288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 2056400) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020136461) (lf 3359063) (lf 130853024677926) (lf 3020136461)) (node (lf 16040452263) (lf 819738703521300504) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 864786794422992942) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 1130537661385048152) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 702645109250031640) (lf 936849888703348774) (lf 117108257235077)) (node (lf 135801968320663) (lf 8264961085922410414108) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 8265060184905422045248) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395719213236274) (lf 936839991085285384) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715094446217) (lf 109964249595944) (lf 8781713156148537688168) (lf 101715094446217)) (node (lf 4362575901) (lf 105563719991326) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 16845471756) (lf 761931) (lf 761931)) (node (lf 70927023792239) (lf 6789140486433576091660) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1105927) (lf 3522863) (lf 8707908119275567382548) (lf 1105927)) (node (lf 57727112241189) (lf 8264843990133075312664) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 7896017206044386557996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 1130512369127571492) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707908) (lf 3408225) (lf 134153572876356) (lf 918828892453707908)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 1504262754990080014) (lf 7084369478396991160372) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1908965) (lf 6051162634893771505672) (lf 1908965) (lf 1908965))) (node (node (lf 47830836387863) (lf 963853888912908312) (lf 936856486981173304) (lf 47830836387863)) (node (lf 31339638497305) (lf 8265060165114212745244) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415255) (lf 123158724870216) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 9445615746041636225032) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 810742494416699432) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130512367651176462) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 936849887629606934) (lf 11208417415)) (node (lf 11745452171) (lf 864774695634141208) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 7527172396562072010796) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 1130531062167699512) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739465) (lf 3342697) (lf 17181573248) (lf 1006739465)) (node (lf 103916265447589) (lf 954848888546983964) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 112162266251316) (lf 1744981) (lf 1744981)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488007) (lf 954848888547205148) (lf 1153035866970521668) (lf 100615985488007)) (node (lf 499763) (lf 1008893184392364062) (lf 499763) (lf 499763)) (node (lf 53332287348761) (lf 15033417824) (lf 53332287348761) (lf 53332287348761)) (node (lf 1112522164304265398) (lf 9445705818034183798792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960965571011592206) (lf 12214362166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601592) (lf 819754091852234792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 91268994875406) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8707908115977032499214) (lf 1335431)) (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 954873077803057192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 16845684774) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 109961364447364) (lf 3391821) (lf 129753378816036) (lf 109961364447364)) (node (lf 61026049810471) (lf 7084360455804573614104) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 98967723868206) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 1130531063107223622) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 3342711) (lf 9445480653445977653284) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 95667980976156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 112162400469046) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958097) (lf 134149546344456) (lf 1958097) (lf 1958097))) (node (node (lf 48932092846089) (lf 963857187447791646) (lf 1044953874765250648) (lf 48932092846089)) (node (lf 1564827) (lf 7527082316872943042590) (lf 1564827) (lf 1564827)) (node (lf 15101272277) (lf 138002669043720) (lf 15101272277) (lf 15101272277)) (node (lf 15638143161) (lf 82472767504396) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630683653) (lf 3375401) (lf 8560027921910960783380) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 15033172008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214430691536) (lf 16846225512) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293049483) (lf 3490135) (lf 108863999754296) (lf 95118293049483)) (node (lf 1433773) (lf 105563317338136) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898132676) (lf 7822338317239982850094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 1130537662458789992) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136348821) (lf 774708756306296856) (lf 7969885243834116915238) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 954868682575216704) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056519836713138) (lf 9002758780282980319240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 327715) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 900806795349000222) (lf 12953559221) (lf 12953559221)) (node (lf 614427) (lf 138002669076492) (lf 614427) (lf 614427)) (node (lf 115457138711704186097745982) (lf 9445471633052583362572) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 108861718052886) (lf 4764803079)) (node (lf 31338833158153) (lf 6420178589958019465240) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 7084369473998944649260) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351))) (node (node (lf 253967) (lf 3514795) (lf 118760544075846) (lf 253967)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 819754096684089396) (lf 15101206729) (lf 15101206729)) (node (lf 16040943787) (lf 936825697433911304) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301523) (lf 734173611149213724) (lf 9445705844422462865464) (lf 87421443301523)) (node (lf 106115288719541) (lf 8265096193911231774748) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 954875279644983372) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8707754990291166740488) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 11678277678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 954857684640038952) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956932425629850) (lf 1152999578523361294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1153035863212425228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677795335) (lf 3473729) (lf 8560181045397803286550) (lf 1677795335)) (node (lf 24741897609229) (lf 1008889885857480728) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 900814491930394668) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637))) (node (node (lf 18253725708) (lf 3260781) (lf 135254426697816) (lf 18253725708)) (node (lf 134702591025301) (lf 85770363011100) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 116560312827956) (lf 46734814781461) (lf 46734814781461)) (node (lf 1067481769849749676) (lf 7231799291609604079624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 10469531676) (lf 9445705851019532632132) (lf 6715326495144419672198)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 138001057775643) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577896633) (lf 8781713103371979554824) (lf 16577896633) (lf 16577896633))) (node (node (lf 105014031999119) (lf 918841539252813888) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 954862082686615592) (lf 12953575609) (lf 12953575609)) (node (lf 794719) (lf 16845553686) (lf 794719) (lf 794719)) (node (lf 3522835) (lf 13959806990) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 286727) (lf 3375385) (lf 135249460641806) (lf 286727)) (node (lf 999903581552459918) (lf 12885426211) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 900819985864507432) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 1130522263792844822) (lf 6376054815) (lf 6376054815))) (node (node (lf 4899151881) (lf 3195205) (lf 8707836062781040951318) (lf 4899151881)) (node (lf 11068532865973856059404) (lf 8264916047727113371672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013001) (lf 7896161321232462676012) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 138002669535300) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 135255768875116) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 7379472334386467536924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 12080627764) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 8707538817509052563464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026205551422750854) (lf 819744752982736926) (lf 1062963874557165638) (lf 7896026205551422750854)) (node (lf 417819) (lf 7822194193255813709854) (lf 417819) (lf 417819)) (node (lf 123709622509781) (lf 1130480481410842632) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577798329) (lf 6051171644292049518604) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335443) (lf 3178789) (lf 107762072190996) (lf 1335443)) (node (lf 125906229502117) (lf 13691543628) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 954875276826345512) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179345) (lf 13154607172) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3457359) (lf 101166210285606) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 98966247473176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 138004548681836) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3359103) (lf 9076689887159191650340) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 7822230220953321111580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 1008906380545622070) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248886993) (lf 7305649318299359805448) (lf 17248886993) (lf 17248886993))) (node (node (lf 10330573028832560971784) (lf 89620801896478) (lf 1153049061915361384) (lf 10330573028832560971784)) (node (lf 1400987) (lf 7527091324072197799966) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 1130537656016338952) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760108089528) (lf 13959790604) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13221568645) (lf 3440941) (lf 936849887495389204) (lf 13221568645)) (node (lf 819750800901554310) (lf 1032259) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575462789314) (lf 8264925065921484406828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942183) (lf 16509747227) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3359067) (lf 135252279214136) (lf 112711552835717)) (node (lf 3691421747) (lf 7822338305145354944536) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 116559910174766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 1153059509154873452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 900809545872900120) (lf 1153035864957255718) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 864776898818342940) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 12885934144) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403390463148084) (lf 9445561702846107680776) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 972878684850651272) (lf 783720904101576748) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 116558836432926) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 2105569) (lf 936849886958518284) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 135249997512726) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 7822131139562495524888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101460469257547055112) (lf 819749698637578284) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3309923) (lf 140750776959046) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 711654511487467548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151123) (lf 864790092957876276) (lf 5839151123) (lf 5839151123)) (node (lf 1639370194860933196) (lf 78074452492296) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 118208171548823) (lf 810733699330375708) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 12416639129) (lf 1008892086894460956) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1008918475173527628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390102) (lf 1044949471886901256) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 846763051944411276) (lf 954862087988478004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 819750793317302312) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1130504671472320532) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 81373390077966) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 936849887092736014) (lf 1106053)) (node (lf 417827) (lf 918844280247222339) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 100064014286888) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370119) (lf 3211591) (lf 91270471270436) (lf 110511187370119)) (node (lf 12684992677) (lf 7084333434206809341976) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 117659287601196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3277173) (lf 135256305746036) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 8265006136212335362102) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 900809546275553310) (lf 8707836089169320017990) (lf 48929945346069)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 10402988040) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985273) (lf 936826797213990924) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 127553281785876) (lf 1409359877)) (node (lf 1026915284114751620) (lf 14228414548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 963886874261880872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474257) (lf 13288562758) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932939) (lf 3391829) (lf 118758396592166) (lf 42333143932939)) (node (lf 16040452267) (lf 7822239225953552613400) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 7822284274044454305838) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339658901) (lf 3506559) (lf 9445705833427346587684) (lf 99516339658901)) (node (lf 101717107859607) (lf 7084369465202851627036) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 109964048269376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153052362330144976) (lf 9445471630853560107016) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 101715094462601) (lf 98966985670696) (lf 9445777919608686968920) (lf 101715094462601)) (node (lf 1548349) (lf 819742002056183838) (lf 1548349) (lf 1548349)) (node (lf 8265118743802991411352) (lf 1130484879725854732) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1007731) (lf 135249326424076) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 8560181044298291658772) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 7084252369413516525592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 7084360466799689891884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942147) (lf 17181139072) (lf 942147) (lf 942147))) (node (node (lf 918828891447050372) (lf 3539291) (lf 118760409858116) (lf 918828891447050372)) (node (lf 12282405043) (lf 116558433779736) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754990112838) (lf 123156980039726) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1908967) (lf 1153059509691744372) (lf 1908967) (lf 1908967))) (node (node (lf 17044108140563) (lf 918817891968114712) (lf 8707908129171172032550) (lf 17044108140563)) (node (lf 31339772715033) (lf 900805695837372444) (lf 31339772715033) (lf 31339772715033)) (node (lf 122610110881943) (lf 116561655005256) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 8560172030501967134728) (lf 16443662517) (lf 16443662517))) (node (node (lf 221195) (lf 900827139401121836) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 123155906297886) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 9076536757075279380502) (lf 10134610055)) (node (lf 11745468587) (lf 783709901133512728) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8265006130714777223212) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 1130512370469748792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 3228009) (lf 15973613678) (lf 95668115988618)) (node (lf 101716973740181) (lf 864776894657396764) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 900818889976905780) (lf 16309215443) (lf 16309215443)) (node (lf 1639370194458083372) (lf 936830095480487944) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 100615985488019) (lf 900805692213452828) (lf 1044949475913433156) (lf 100615985488019)) (node (lf 12953526425) (lf 819741997224230942) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 14228111444) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 8707836055084459556872) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414155484147122316) (lf 878307492667850806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1008901980485435432) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1130522263658627092) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7969669057857863204878) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 9076689875064563744782) (lf 1597573)) (node (lf 1466531) (lf 963880282359513160) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 11006861348) (lf 1843297) (lf 1843297))) (node (node (lf 109960357789828) (lf 3424585) (lf 13959987236) (lf 109960357789828)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 11543756844) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1153059506470518852) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 3211639) (lf 7969741127546529169444) (lf 29139004497941)) (node (lf 65424767508519) (lf 7527055294175667142684) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237829) (lf 109963377180726) (lf 121510599237829) (lf 121510599237829)) (node (lf 1958121) (lf 127552476479496) (lf 1958121) (lf 1958121))) (node (node (lf 31337759285257) (lf 954849988058832926) (lf 9003056051943247773766) (lf 31337759285257)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 119311441666201) (lf 1130504670667014152) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248887001) (lf 81373255860236) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 6789140490831622602772) (lf 2483134469)) (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1008923970718318632) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 14496235547) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5167620109) (lf 3408215) (lf 135251071254566) (lf 5167620109)) (node (lf 16040452239) (lf 7379562404179991855128) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323589) (lf 8265042160611307880494) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1130538760896692312) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 734173610880778264) (lf 8560118003799113007142) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 112163071557696) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 7969741112153366380552) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 117653515862051) (lf 9003074085033454960744) (lf 119307280490633)) (node (lf 4094074925) (lf 864777998329970718) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 1130494775330652172) (lf 1007709) (lf 1007709)) (node (lf 70927023726687) (lf 8560027917512914272268) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 90170020102166) (lf 1006706695)) (node (lf 31338833174537) (lf 85772107743256) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 828753599156125734) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3440993) (lf 135253084520516) (lf 1171471)) (node (lf 16308953267) (lf 123155503644696) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 7527091336166825705524) (lf 123709085556937) (lf 123709085556937)) (node (lf 1908937) (lf 6124949611188743929864) (lf 1908937) (lf 1908937))) (node (node (lf 47832447000599) (lf 10939990040) (lf 936857586492817464) (lf 47832447000599)) (node (lf 35737953443865) (lf 112160655638556) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164807) (lf 13422805064) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 936857583271591944) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 864785690750451752) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 138002669092878) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 1044949472155336716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 936856484699471894) (lf 13355901063)) (node (lf 15772016811) (lf 900803493189976088) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7896107278036934131756) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 1130533261190987832) (lf 7047258181) (lf 7047258181))) (node (node (lf 149534520999944) (lf 3178861) (lf 127557845188696) (lf 149534520999944)) (node (lf 103916265447573) (lf 963856087935942684) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 918833288486420532) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906676941) (lf 82472499068936) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532423) (lf 954870333855924252) (lf 8560262135479863541828) (lf 118208171532423)) (node (lf 499755) (lf 10603528222) (lf 499755) (lf 499755)) (node (lf 48934106505241) (lf 137998641618964) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249001717) (lf 8707908112678497615880) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441222253865320508) (lf 864790088797028392) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 14832738461) (lf 1130537656821645332) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 101164599672846) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 82473304375316) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 954875282128011340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 963880277192015912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695256) (lf 12348489755) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1006739467) (lf 3457357) (lf 130852890460196) (lf 1006739467)) (node (lf 61026049777679) (lf 7379508360984463310872) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 810743598894448686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 8560118002699601379364) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 783712105525526556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 918834387998048310) (lf 134705007206597) (lf 134705007206597)) (node (lf 1941737) (lf 135249057988616) (lf 1941737) (lf 1941737))) (node (node (lf 10330428896601853558792) (lf 963877533244899358) (lf 1062968273274765400) (lf 10330428896601853558792)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 123709622493337) (lf 1130522262853320712) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153056760913527000) (lf 90169349013516) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630814725) (lf 3408169) (lf 6789149498030877360148) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 123153758814248) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 15838961772) (lf 843877) (lf 843877))) (node (node (lf 112710479093899) (lf 3539287) (lf 13960151096) (lf 112710479093899)) (node (lf 1581231) (lf 864774699795087384) (lf 1581231) (lf 1581231)) (node (lf 8117504253868195217548) (lf 8265060175009817395246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 1130538761970434152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283269) (lf 783709901133471768) (lf 8560181054193896308774) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 9445480638052814864392) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 1335336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 7896125284738862252062) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 972862741059141644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 6789149493632830849036) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 118757322850326) (lf 1543626759)) (node (lf 57728185999397) (lf 6641539518842936737816) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 7527091331768779194412) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 138002669289510) (lf 1990887) (lf 1990887))) (node (node (lf 385039) (lf 3539297) (lf 127556637229126) (lf 385039)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 7527136372163099492404) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224444023324234301610) (lf 7969624018563054534664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834835) (lf 711654507528044572) (lf 8707908139066776682552) (lf 100615582834835)) (node (lf 101717107974297) (lf 116558702215196) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 9002902895471056437256) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10478164998020038606868) (lf 11677491246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 963864884028997672) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 1130485979774369812) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 8707836057283482812428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 3506497) (lf 972891878788366358) (lf 2751537159)) (node (lf 59926403964965) (lf 10200875032) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7896125292435443646508) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 1153059505665212472) (lf 7315693605) (lf 7315693605))) (node (node (lf 18253725704) (lf 3342701) (lf 140751984918616) (lf 18253725704)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 954862085505450036) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 8707908145663846449220) (lf 7895918115861830975622)) (node (lf 516139) (lf 6715389548831227346974) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 138001997414427) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249001705) (lf 9003074032256896827400) (lf 17249001705) (lf 17249001705))) (node (node (lf 122606218043535) (lf 954868685058244672) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559225) (lf 1008905279020367912) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 118756785979406) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548871) (lf 3408153) (lf 140747018862606) (lf 548871)) (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 918834384642424872) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 1130531059885998102) (lf 1040479) (lf 1040479))) (node (node (lf 4899282953) (lf 3260741) (lf 9445705825730765193238) (lf 4899282953)) (node (lf 11068532865973856010252) (lf 94568200896536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 8265096202707324796972) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 972885277557686299) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3178869) (lf 140753327095916) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7527046286976412385308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 7379562420672666271798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735087) (lf 90169080578056) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 819741998096760862) (lf 1107999870830952518) (lf 1253401)) (node (lf 352283) (lf 8264916051025648255006) (lf 352283) (lf 352283)) (node (lf 119311441764553) (lf 1130481580922486792) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577667257) (lf 6789041407241773760524) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1597587) (lf 3195173) (lf 108861583835156) (lf 1597587)) (node (lf 125906229436549) (lf 13690830915) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1008918473160097832) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490649) (lf 16845930564) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3490127) (lf 107763280150566) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 810731504266543128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601153092) (lf 819750798149206062) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986798631) (lf 138004682899566) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3383707) (lf 8560262117887677497380) (lf 117108525670547)) (node (lf 101717107957927) (lf 8264952078723155656732) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 12214845494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105577) (lf 7969732104954111623176) (lf 2105577) (lf 2105577))) (node (node (lf 84122774184073) (lf 86869874860062) (lf 1153051260938616940) (lf 84122774184073)) (node (lf 2056363) (lf 7822239229252087496734) (lf 2056363) (lf 2056363)) (node (lf 123709622395033) (lf 1130538755527983112) (lf 123709622395033) (lf 123709622395033)) (node (lf 1153055660596461752) (lf 118756651761676) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 7969822183543728963604) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1597566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 963880284776317062) (lf 95669054717996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843))) (node (node (lf 112711552966797) (lf 3391835) (lf 140749837434936) (lf 112711552966797)) (node (lf 3557187603) (lf 112160387203096) (lf 3557187603) (lf 3557187603)) (node (lf 7449698375) (lf 954858786970566702) (lf 7449698375) (lf 7449698375)) (node (lf 13282128667113555558440) (lf 1130537662861443182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230220957683957892) (lf 900803493190197272) (lf 8560262118987189125158) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 7527172387765978988572) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748167) (lf 7822338331533634011208) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 7305793433487435923464) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 810742501865848876) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 954849990877544478) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810587) (lf 1130485979371716622) (lf 1810587) (lf 1810587)) (node (lf 2105537) (lf 9445561705045130936332) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 7305649325995941199894) (lf 10134560903)) (node (lf 10920940896786378424328) (lf 8264852997332330070040) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614661) (lf 7527136367765052981292) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3342691) (lf 14497218648) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 774704900767809564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 1639370194860933164) (lf 6124958618387998687240) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 100615582834823) (lf 819744752848519196) (lf 8707755023276515573828) (lf 100615582834823)) (node (lf 106115288703129) (lf 10470015004) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 13691240524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 1062963870396416008) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990878240020267148) (lf 12080930868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 864786790262095912) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1130511268542185492) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 82472901722126) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 9445561706144642564110) (lf 1138821)) (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 900825483422728232) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130538756467507222) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370117) (lf 3260743) (lf 101166076067876) (lf 110511187370117)) (node (lf 11611185293) (lf 7527055291976643887128) (lf 11611185293) (lf 11611185293)) (node (lf 8560262138234951729288) (lf 963864886713696300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 140753863966836) (lf 7748434236364146507923)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 105565330604086) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407344877742) (lf 108860778528776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301641) (lf 900806791725080606) (lf 9002983994349209714758) (lf 31337759301641)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 16845438984) (lf 15101272279) (lf 15101272279)) (node (lf 16443580633) (lf 7969633027961332547596) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 134150351650836) (lf 2483101701)) (node (lf 1026919682161262724) (lf 14227767363) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 1008922871206674472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441489) (lf 16845946950) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020005381) (lf 3424597) (lf 127554489745446) (lf 3020005381)) (node (lf 12819226791) (lf 8264961083723387158552) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 8265006131814288850990) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525703317) (lf 3539327) (lf 8707908128071660404772) (lf 117108525703317)) (node (lf 135802102669479) (lf 7527091322972686172188) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 900825487046672448) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 6789149491433807593480) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280507017) (lf 107214597963816) (lf 9445795934007196483672) (lf 119307280507017)) (node (lf 4362575925) (lf 7527136360068471586846) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1130485979237498892) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 140746884644876) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 1062963871201722388) (lf 13221666949)) (node (lf 31338833174565) (lf 7379400274593406222360) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 17181925504) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707914) (lf 3318163) (lf 127556503011396) (lf 918828892453707914)) (node (lf 12148170899) (lf 954846692342661144) (lf 12148170899) (lf 12148170899)) (node (lf 1504253957554880526) (lf 1008901982499110958) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 15638257865) (lf 5239505895649074839560) (lf 15638257865) (lf 15638257865))) (node (node (lf 47830433718291) (lf 954846689523949592) (lf 9445777892120896274470) (lf 47830433718291)) (node (lf 35737953542185) (lf 7822338307344378200092) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 954873080621727816) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 8707745983091911983112) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286299) (lf 918828892922937388) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1008893186406088734) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1130504671069667342) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 9076680866765797359628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 8560036930209727168534) (lf 11208351879)) (node (lf 11611234443) (lf 810731499300388888) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 105564659515436) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876069) (lf 138002669436984) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3260777) (lf 16376266868) (lf 95668115988614)) (node (lf 99517816152213) (lf 900805692213231644) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 7822338320538517733428) (lf 14430134419) (lf 14430134419)) (node (lf 15906726093) (lf 7969660047360073564168) (lf 15906726093) (lf 15906726093))) (node (node (lf 118208171532435) (lf 900827138327379996) (lf 1062963874422947908) (lf 118208171532435)) (node (lf 864792845495992472) (lf 900806791724859422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603545) (lf 123159664394326) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 8781623031379431981064) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 900819985864613942) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 11677319208) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101304989) (lf 1130531059751780372) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 9076473702282449567758) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8707836058382994440206) (lf 1138823)) (node (lf 1351717) (lf 13423108168) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 12885426216) (lf 55531042086981) (lf 55531042086981)) (node (lf 70925010313305) (lf 16845668388) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 900803497552822404) (lf 3457353) (lf 118758262374436) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 783709906502271000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 7084360467899201519662) (lf 630859) (lf 630859)) (node (lf 1892455) (lf 138002669551686) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3252619) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 65424767508503) (lf 7822203199355556839452) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 7896125297933001785398) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248936145) (lf 129751499767816) (lf 17248936145) (lf 17248936145))) (node (node (lf 48929945329673) (lf 954870333990141982) (lf 9076843028238220197958) (lf 48929945329673)) (node (lf 1564851) (lf 95668115193886) (lf 1564851) (lf 1564851)) (node (lf 14564384921) (lf 1130511267736879112) (lf 14564384921) (lf 14564384921)) (node (lf 17248886969) (lf 7305577262904345001996) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7231862348601457147924) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 14362894422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839069255) (lf 14362001448) (lf 5839069255) (lf 5839069255)) (node (lf 1153045214564942032) (lf 14496522328) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5167751181) (lf 3424599) (lf 140748629475366) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 7527136356769936703512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 109962840309806) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 1130533264412213352) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626117) (lf 711652308504789016) (lf 8707691956389057855526) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 819740902544556060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 918839885556187200) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662547) (lf 8560036922513145774088) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007061) (lf 117660831105064) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074909) (lf 7527172388865490616350) (lf 4094074909) (lf 4094074909)) (node (lf 761883) (lf 1130504670935449612) (lf 761883) (lf 761883)) (node (lf 115457138711704186634747998) (lf 8781388846397831544844) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 91269531746326) (lf 1543577607)) (node (lf 57728185999399) (lf 702645113209454616) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163))) (node (node (lf 122887) (lf 3473761) (lf 140750642741316) (lf 122887)) (node (lf 1482805) (lf 1008889887871205400) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8264961099116549947444) (lf 14027432137) (lf 14027432137)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 10201096216) (lf 972891881070067768) (lf 47832447049751)) (node (lf 11511025036863824265240) (lf 918820094346887196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 8265096220299510841420) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 7969885227341442498568) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286173) (lf 94568939765804) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 900814488306286632) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 1071971069919608844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 936857584211116054) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 954846689523728408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 8265042159511796252716) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258149) (lf 1130534360702631992) (lf 7047258149) (lf 7047258149))) (node (node (lf 149534520999944) (lf 3195245) (lf 129756868477016) (lf 149534520999944)) (node (lf 101716973625493) (lf 1008892084880736284) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 7896161325630509187124) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906676909) (lf 6051207670890045292552) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 963856087936163868) (lf 8707836088069808390212) (lf 118209782210711)) (node (lf 499739) (lf 86869874638878) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 137998775836694) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896681) (lf 9076842994153359736840) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399822) (lf 900825489529700416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441222253865320504) (lf 900818886352863272) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1826911) (lf 1130538756333289492) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 107761669537806) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 936831195797438484) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 954875276826345539) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 1008916274136809512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585337444088922204) (lf 12349300792) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 9597722763) (lf 3539277) (lf 134151425392676) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 7822230218754297856024) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 7084369475098456277038) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 3187075) (lf 9445561718239270469668) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7084360458003596869660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 116560447045686) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248919761) (lf 140746616209416) (lf 17248919761) (lf 17248919761))) (node (node (lf 10330573011789929414664) (lf 10940039198) (lf 1153040265822339160) (lf 10330573011789929414664)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 1130531058946473992) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913526968) (lf 91268860657676) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 7305658332095684329492) (lf 9463472261)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 1032232) (lf 118210990497927) (lf 118210990497927)) (node (lf 876645) (lf 16846258284) (lf 876645) (lf 876645))) (node (node (lf 112711552835723) (lf 3211609) (lf 118759604551736) (lf 112711552835723)) (node (lf 1581229) (lf 7822320290746845429784) (lf 1581229) (lf 1581229)) (node (lf 8707800064226900869260) (lf 112161863598126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1153059508886437992) (lf 1908841) (lf 1908841))) (node (node (lf 6641530511650192507012) (lf 810731500307120152) (lf 972891879862108198) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 963875881829974080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 64329148440629) (lf 936849886690082824) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 972878684850667668) (lf 1597480) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 8265060166213724373022) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 1130522263121756172) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 936839991353720844) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 127553416003606) (lf 2617434119)) (node (lf 57727112224777) (lf 6715326495137909162008) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 7822239236948668891180) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1130522264866586662) (lf 1892547) (lf 1892547))) (node (node (lf 2080497675) (lf 3162467) (lf 129755660517446) (lf 2080497675)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 7822284277342989189172) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 8559919828922833928200) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 878288799225069596) (lf 9445777902016500924472) (lf 118207768879251)) (node (lf 12416639157) (lf 954848891365916700) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 117661435084876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260727) (lf 9076689871766028861448) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478164998020038606860) (lf 13087653934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 1008900880973791272) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 10403086356) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 8707908114877520871436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020807) (lf 3522881) (lf 1044949472826425366) (lf 4899020807)) (node (lf 59926403915789) (lf 83571339755544) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8265060173910305767468) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 891820483057057819) (lf 7852564549) (lf 7852564549))) (node (node (lf 18253709320) (lf 3162479) (lf 129757942218856) (lf 18253709320)) (node (lf 134702859460757) (lf 6641602571436743295004) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 117659824472116) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735147) (lf 936831194992132104) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026205551489900690) (lf 774708756708950046) (lf 9445777908613570691140) (lf 7896026205551489900690)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 12691792317210438565912) (lf 16846028827) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249001689) (lf 9445795890026731372552) (lf 17249001689) (lf 17249001689))) (node (node (lf 855771350710796430) (lf 963875884313002048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559289) (lf 12080021544) (lf 17248559289) (lf 17248559289)) (node (lf 6510338079) (lf 1130511268676403222) (lf 6510338079) (lf 6510338079)) (node (lf 3326229) (lf 127552879132686) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548883) (lf 3424537) (lf 6789149494732342476814) (lf 548883)) (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1008906378532012072) (lf 680003) (lf 680003)) (node (lf 778271) (lf 1130533258909286422) (lf 778271) (lf 778271))) (node (node (lf 40134926082057) (lf 3293509) (lf 8707908120375079010326) (lf 40134926082057)) (node (lf 11611234469) (lf 774702707247513624) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 116559775957036) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 1130522266879852612) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3195253) (lf 135255903092846) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7822194192156302082076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 7527136373262611120182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584176538450182190) (lf 91268592222216) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13745439023113) (lf 864780749256523806) (lf 1153035867104739398) (lf 13745439023113)) (node (lf 1007659) (lf 94568603549726) (lf 1007659) (lf 1007659)) (node (lf 14564384981) (lf 1130484879457419272) (lf 14564384981) (lf 14564384981)) (node (lf 17248985321) (lf 7231763265011608305676) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 13959856148) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 13691805772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 13690830888) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 13288128539) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 108862791794726) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 7084369463003828371480) (lf 11745452199) (lf 11745452199)) (node (lf 12249052438445024641036) (lf 7379562416274619760686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 6912794663) (lf 138005085552756) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283283) (lf 3441023) (lf 8707836070477622345764) (lf 117110136283283)) (node (lf 101717107957911) (lf 98966515908636) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 7527172407557188288576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1908945) (lf 8560027915313891016712) (lf 1908945) (lf 1908945))) (node (node (lf 101715094462613) (lf 107212987940894) (lf 8707908156658962727000) (lf 101715094462613)) (node (lf 2056347) (lf 8264961087021922041886) (lf 2056347) (lf 2056347)) (node (lf 15101272217) (lf 1153059502443986952) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 127552744914956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 8560117993903508357140) (lf 11074117765)) (node (lf 1035923583015338118) (lf 6346382606463792283672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 783720901618548780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 942187) (lf 16509788278) (lf 942187) (lf 942187))) (node (node (lf 774704907278172292) (lf 3440987) (lf 108864805060676) (lf 774704907278172292)) (node (lf 7717953587) (lf 918817895323631640) (lf 7717953587) (lf 7717953587)) (node (lf 7449698319) (lf 117659421818926) (lf 7449698319) (lf 7449698319)) (node (lf 1621353597059530792) (lf 1130538762373087342) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 8707836071577133973542) (lf 7822230220957885309060)) (node (lf 35737953558569) (lf 7822320292945868685340) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748119) (lf 112163608428616) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675403389523623988) (lf 936856483759947784) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 253979) (lf 819749701120606252) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 10403037198) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 7305793435686459179020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 7969732112650693017622) (lf 11208302727)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7822284272944942678060) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851))) (node (node (lf 86871016292486) (lf 3178857) (lf 15570960488) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 810733698323644444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 8265042163909842763828) (lf 16309199059) (lf 16309199059)) (node (lf 13429720636300764741676) (lf 81372987424776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879239) (lf 819740898585133084) (lf 9445624786226239815748) (lf 118207768879239)) (node (lf 12953526453) (lf 774706000279437342) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 117661971955796) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 1107999866670202888) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651873428) (lf 12080144436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 900815587817930792) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 1130512368053829652) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7969876223440722624526) (lf 1204357)) (node (lf 1368227) (lf 954873077803057219) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 918839882200645672) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 11006148635) (lf 14967038111) (lf 14967038111))) (node (node (lf 83572078723204) (lf 3293511) (lf 107763145932836) (lf 83572078723204)) (node (lf 15906218149) (lf 7822203197156533583896) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 123156845821996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3342709) (lf 6789149506826970382372) (lf 1220629)) (node (lf 31339772796967) (lf 774704906270769180) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 864791192469504054) (lf 134704470319301) (lf 134704470319301)) (node (lf 1958125) (lf 13959757832) (lf 1958125) (lf 1958125))) (node (node (lf 48929945346057) (lf 918821190502998046) (lf 9445705852119044259910) (lf 48929945346057)) (node (lf 1548459) (lf 7379481342685233922078) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 747672307484549128) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443580601) (lf 8559928838321111941132) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 135249863294996) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 14227767336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 1704091) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167489029) (lf 3473749) (lf 129753513033766) (lf 5167489029)) (node (lf 11745419407) (lf 100065759117336) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 105564793733166) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3211649) (lf 9445777891021384646692) (lf 99516071190661)) (node (lf 135802102669463) (lf 7822239228152575868956) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 7822338327135587500096) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896979) (lf 7305658325498614562824) (lf 7986896979) (lf 7986896979))) (node (node (lf 119309428007063) (lf 109962102112296) (lf 9445804941206451241048) (lf 119309428007063)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 10403020812) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 6125057699778824273932) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 8707836061681529323540) (lf 13221798021)) (node (lf 22542605918217) (lf 7822122132363240767512) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 7822230229749414133804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 747687700647411739) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3375457) (lf 129755526299716) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754990112782) (lf 11677974574) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 15638257865) (lf 76974940848136) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238650343447) (lf 963859940656201752) (lf 7305793459875714990136) (lf 30238650343447)) (node (lf 35737953542169) (lf 7896125283639350624284) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 117661166649416) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 9076680864566774104072) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 10604232734) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 1130511268139532302) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 7305739397988488773654) (lf 13355835527)) (node (lf 15772000427) (lf 819738698689347608) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 864785694911365164) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 1130522266074546232) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3309929) (lf 16510484598) (lf 783713206178758790)) (node (lf 134702322573461) (lf 918820090991149084) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 8265060178308352278580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726061) (lf 8559955857719852957704) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782145171) (lf 918823944650850332) (lf 1107999870696734788) (lf 118209782145171)) (node (lf 516157) (lf 918821190502776862) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 14362329174) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 9076770936559321677832) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551816850382935736334) (lf 12215148598) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601592) (lf 95665967710248) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14832804045) (lf 1130533258775068692) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 90169483231246) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 9076770939857856561166) (lf 1204359)) (node (lf 29140078370853) (lf 13422362691) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 105561572507688) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695256) (lf 11141341222) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 109961364447366) (lf 3375437) (lf 127554355527716) (lf 109961364447366)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 8264952088618760306734) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 1130522267014070342) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 3277175) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 65424633159703) (lf 8264925057125391384604) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 8265060179407863906358) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105583) (lf 130851011411976) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 963859941058854942) (lf 9445777909713082318918) (lf 48932092846101)) (node (lf 1564843) (lf 783713205037154334) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 1130512367248523272) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248755897) (lf 7969660049559096819724) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 7969732111551181389844) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 117660831432790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839052807) (lf 117656200593448) (lf 5839052807) (lf 5839052807)) (node (lf 1153045214564909264) (lf 16846094424) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 42334217805837) (lf 3473751) (lf 107764488110136) (lf 42334217805837)) (node (lf 12953444525) (lf 7822284261949826400280) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629957) (lf 900815591442022446) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 89620398538776) (lf 9445561719338782097446) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 116561118134336) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007049) (lf 123151745089571) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 109961766567966) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 1130512367516958732) (lf 778267) (lf 778267)) (node (lf 115457138711704186634616894) (lf 9076536751577721241612) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 101165136543766) (lf 2617319431)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 810742499382820908) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3490145) (lf 13960265798) (lf 3154370575)) (node (lf 31339638579237) (lf 10201579544) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 100067638165556) (lf 15101206733) (lf 15101206733)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546404981246148614) (lf 13087473688) (lf 1044949475108126776) (lf 84023517546404981246148614)) (node (lf 11511056563710483300376) (lf 7896161312436369653788) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135804116164759) (lf 116561923440716) (lf 135804116164759) (lf 135804116164759)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478020865789331144716) (lf 11677319203) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 918828887084204072) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 1130537656418992142) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 1107999866938638348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3440961) (lf 7969885235038023893014) (lf 1122313)) (node (lf 1417261) (lf 963853888912687128) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 109962706092076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117))) (node (node (lf 149534520999944) (lf 3244397) (lf 130856380121176) (lf 149534520999944)) (node (lf 134702591025317) (lf 10469310492) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 8265096207105371308084) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906480301) (lf 6124994647185017716744) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145159) (lf 10940022812) (lf 8781623064364780814404) (lf 118209782145159)) (node (lf 1007677) (lf 6420241643651337650206) (lf 1007677) (lf 1007677)) (node (lf 53332287332377) (lf 137999849668635) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896665) (lf 9445777875628221857800) (lf 16577896665) (lf 16577896665))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441222253865304120) (lf 918833285130780712) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 6510338135) (lf 10403102742) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 108861181181966) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 90169885884436) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 13422362664) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585337444088922200) (lf 16845832248) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 11476770955) (lf 3359055) (lf 135250937036836) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 7896017195049270280216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 7896026214343152943150) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986864231) (lf 138003206504536) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 3219847) (lf 7969885242734605287460) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 7379508363183486566428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 117659958689846) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105581) (lf 6125057697579801018376) (lf 2105581) (lf 2105581))) (node (node (lf 10330573028832560988180) (lf 10603749406) (lf 1062977069367787624) (lf 10330573028832560988180)) (node (lf 1466523) (lf 810734802801426462) (lf 1466523) (lf 1466523)) (node (lf 119311307448473) (lf 1130533257969762312) (lf 119311307448473) (lf 119311307448473)) (node (lf 1153056760913395896) (lf 101164465455116) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 7231952420594004721684) (lf 10000343173)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 7527055302971760164908) (lf 127007083520135) (lf 127007083520135)) (node (lf 942181) (lf 16846274670) (lf 942181) (lf 942181))) (node (node (lf 95118293049477) (lf 3277145) (lf 127555697705016) (lf 95118293049477)) (node (lf 12886327468) (lf 109961363914776) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132620) (lf 918829989951537198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621353597059760200) (lf 1130534364192292972) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 819738699561877528) (lf 1044949473900167206) (lf 7822122132367603810436)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 123158187999296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675403390463279188) (lf 8560117987306438590472) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7969822186296669536392) (lf 8456044579) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 112160789856286) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 70927023611969) (lf 9076545758776975998988) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 129752439291926) (lf 4764917767)) (node (lf 57728185999369) (lf 7379409281792660979736) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1130531060959739942) (lf 1892515) (lf 1892515))) (node (node (lf 3154370575) (lf 3195235) (lf 130855172161606) (lf 3154370575)) (node (lf 64325255864341) (lf 7526983236581629083676) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 8265006135112823734324) (lf 7718215763) (lf 7718215763)) (node (lf 59930564993069) (lf 8781280757807751200776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87421443301511) (lf 783715955829489692) (lf 936857587298123844) (lf 87421443301511)) (node (lf 106115288719513) (lf 117658213859356) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 963882478899740748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162423) (lf 9445624753240890982408) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 85837127663780156267462668) (lf 900818886352986164) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 11543085096) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 16845537300) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9076842996352382992396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 1062963871335940118) (lf 40134925950981)) (node (lf 11068316684945203691532) (lf 6420241640352802766872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502109321) (lf 112161729380396) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 891820486613844036) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3285391) (lf 135255500439656) (lf 1204243)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 123157382692916) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324271) (lf 7969669054559328321544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026202252887867526) (lf 783715955963707422) (lf 972891882009591878) (lf 7896026202252887867526)) (node (lf 1007679) (lf 7379472335485979164702) (lf 1007679) (lf 1007679)) (node (lf 12691760790363645214744) (lf 138005084799003) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 5460875833932270125068) (lf 17249001657) (lf 17249001657))) (node (node (lf 999886538786652302) (lf 963877535526600768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 98964502642728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 1130512368188047382) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 129751902421006) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p39428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a940d1e911cd49fe444891d0fc922b648d88aca4fb102423f927b808610ba93ac66b0f5a1cdc2ec441988021062936c91d11114966103821aa4ab019404847358f5a1cd42ec524b85b619d401b821ca46319cc22d86c490bf0d54417891d10bd4886082813ea43b12542ef84a681a3058c3078204819b033400680d0a3db0f948f650df9fea186a858c5ef083a12ea857c1c707a6053c0f95055838e0f5c06f81f4a00318747fac3f31fc7235c46c887a8403073c1004aa98a82051e3ee881a82830504007814681330834020869105ee08b204bc0990016025a535c065012d1f46026842a8f9f00243e887ce8957028425580ca889701cc22548fd8c3a1ee4403c923119d1f3646980059236201a000c00500024882225c40b0ab61ad4225451b8d0a10a2001c05500ae0164029807900f6000c7fb9059214e0144157820f0a361acc86f87cd048520b633a821a8f9b03b40b08a6b0e0a29f228dc05108df083c123400380aa015c02980510816000c6fb8fe520aa0abc35c80ed0896092c30783e5040101f620592588007102c02b805300a2000c03e8ff9215211bc35c88fd049501f6001807b00fa015c029805108de146c85886b1243a492423290a48a3701447f18719200111be2378ff1056642c2237c2b1055e4002001c05700a601440018ff921520abc222c20f0d72091a001c07b00f201f402b805300a2000c237844524f23f8c7fe446fa4ba42b2222c20f0d720abc7fe846f105a49d2001c40b000601ec03c807d00ae014c02887cd0a363fc490e80ed214a1194222817502c62aa228dc0510d72146c7f1c24b0d72102c47ec0ed02ea112a3e6c69700f601f402b805300a20a5c7f1921d2496119492487210d6a42bc85986d50cde1b2447387cd11fa1c1c3d8872921693f8e15786b900a2146e28d9248905b49b4124451b841e11b42328ffb1fea20b491892551fde128c7f18fff00960a3c346822a8a1f143c28d85d8a4f3083c3568246a4ef1d4c3d05275881611bc3558448a4e70b2c19a48bf809a050a430d26310c11f5648e88e68aff1f5445f857ea4e304140bf526d82d229ca431c8ff10c5000e02a805700a60144186926d00063f9482a82af049549b6186805700b2014c0288ff7214e0abc70bc20f0485000e03d807d00ae014c028840b24da42a470b8ff11c32000c07680e903f60034052921d214a119492484450c9e155421684b10bb1000e936805700a242a40298ff124ba42b403d807d052e0acc858921d2496119492487210d6a42bc00190b2a4bf102c92f521d80a24974856840b24e2112c35a921ca4e3014492e90ad0ab64876859921d09461c84857526f88ca4922936c30d00a2083c915526b881208340278026a4d313942ec44b78d1612dc2145267a4ca1b123fdc91f0ff5243648e88fc8fb31f644865265a4c623a246ec693009e10b2001c69f000a000c33786d50d8a239c3e688dd11fa19343ae8706917b22f4931c91f104949861a08a6ca4bf153c2368444a4bb11bc92dc6ab249149662a7846d0891495e27e8abc905b1a5c3398003000248c436280b511e2086c3edc7db10591ff63ed87fc814f074c053525589fa4952156c2ad054e0ea292ac005000219cc34b86c52432106a910c57f2442106a929c8ff117d494605280e6a49f102c22252498816111a920c40b24911f8e410861d0fc6236a40bd241102d493626691e18fbe2072451d1e11145487634c921ca4973fd415790a4a4931ae422352478d6e0922922c10502f147262f691c8a4870f0c0f3489f913e490649288cea47f04dc0928026a47b0484098802683cf17c40f3523b8bde148a91cc40b089548de20586b90895489e0e692268497083c35c824aa46b17ac26984baa467139429452318d2e4872912c1cd24492456492889e91ef245447b522f8bd612ea916c91f110548ae35c8248916324944585229901a23423efc7df1145210649088409173236445c47dd8fba22d242ec8b911b22172913c5f3244b0ef40f452238afe4886441891f1179472e2f991caa43f215448d880ea43b001400086730832486e36292199106247c4745217842e33a290ac2172119484e09d84270a55484619e839d0569483e06081e8a41b084410983a8a417094484f51f1879247c2904c875101b248440647f590f603e43f0c7e10fe9481e1d78c76a40b038c101520390ea214e4908852a403103420785d8a3ff0b0c17340f780ee03da8fec4dd0a8147e616591f8a3f70ec45a451f984d60efc1d451f7878247d609583f4a3e707a40f283c1028547c6161831ca3df04cc0e151ed839e058410051eb8d1e10ba8f4c91d105d03ae075801501d9479e49683ef87de21f63f1887c90a31f8c42851e58f9a237432651e3a3ba1ee28f0c9011251477e15191dd92522136480884c9093249442451db820a009a8ecc1cf0405475e2728524a3ab21cc8e9c925102d4746495881f91b2207a491c9251245473e32688e7123a23728e6c923124a21ca8e5c1cd018a47261e181e8a38f0f2c8e2c3b1038a0fcc058887b03ba470e3f08812a383071405881dd237f03e48dec80d12421fba1fbc5f90c39079e0e6812d03cd0fd60e681e686df0fdc1b783f4a37707142f083b103b546e60e385fd079a07ca310c4970971187e31085ad0c3d46de1a483c907e946d636d83a30bb1) (ReplayFast.packedGroup 6 0xe26436838890cf21a41c447f990d60e223e9c8670711040e3fc810280131f4c00447cb8f9600223ebc7d700114cae0e6932aa70b1ac422153838bda4a7a973c58325cd4c460309310a643115c990430b88160c2a961c20d25854a763d6929c843719ec10d5285881e4a12068c1cf01a14e063039054a497096c92547d188121f4292fc07324bd12de20484b68a37102428d407d80e601f28e4c1cd239104360e8810c8e731eb439c4275842209d2122c20f0489126e206849a83c707340f141e5839a07920f5c1cd03d508be106822e845b08341164229841a08a2115c20d045510ae204842a8863102421846db8f5e1b6a224c40b089113be20784ee844f083411341ff839e07fa102c1cf040907f60e781fc885b10242164429881210a2923c071248d4d0e35a9342849701d412548dd881223729bfc4b508594df61ce83970669091e013865d048d090e272855c81db083c076816104854dee0ac8026a6f3116c9b24a6b835629aa9bbc5f1028508e634e820926c208e2983c105260d4dd63399373910e4dc23fdc8e90ff6046a9a3c067041e0abc12352ed80d248e2975c05d04124d1c97592eca5f7116c97d537180724bea9b7c13d26db0074063536b80d220be35892488fab1a6c41787d5258d47e61f191f89027204c1c488d910d921c603392b8906f21c441b532984aa4ca2444c5bf0ab920be1048403105e222411c8439061a14b40bf5369836600fc9b14325864a0ea29b3c71f05294c06021847f0675221e9808886a6cb00e4918921925f523f62fd88fca5e30954978536380ce025245ac5bb116a150294ac255252a4d8694086c4a6bf023c00680e8a48f083c1989246a6bb083c19686b7048909261078249048e0c9415652c98be64b2295cc20f25714d6e3968765122e23fc47686c0a6b32344455c92111554bee200867325f54d5e02b86c526924d429aad20907d94d3e201934ea46f1cd42ec810b09dd147603a92368a231474288441b8802106a9a9c20904714ca6104869d265148ae107922aa6a300ac0ca8088a69f14c421c534d8b7622d645a891b118d48ae195922aa69702842ec531b8ce24b1a95cc6b726351fae3f592b90d854d2695c87eaa68f04040c58156a66f06c499b45538ab2154a9a2c8370c9a21c4472450d8a1a17629a1c40b00e6156c22453418bde149248fc6ab088f102c034844691eb247c47a533f8cfa140c3a2533d84a60c4c42f9294a61f1a1428c930e90cb24944328388a6770efc184533983664cde01f8090a66b102c3558477088d4cce107922a92331d9448c8836a6631dbc19c532f834a0252295c03f011d149e29385bf0a554cb63b78562885f1024217532b8be207923ffc91d0ffd4ca6188823885d70bcc17583a8a52b082494a53278daa1b9a992c10102ad4c8e14b80e8906b20d444745538aa61762990c05926191d8e3d88762923321c448c48df923e237c326531f841e09223ecc7d9110d244648e8910a63b082402b92958d4a4a5298dc32d04914c66200802f083549c60d39270a61f10249875317901a2062941c2730751220e9418882a62b00bc93d531384121a9418b8238a61f0134987531184121a9c11c530f88fa10ba986c4030d4614bc21c530b836e025a478c8f1106d4bc618882df10be4bc2357c69d06224bc494086aea613146409f530785f2050a41ac8cd10694c164479301a6021afa981c5c909710aae155872a8d5f19bc362454b8d5e1dc4330870c8a8f152c2a385d8a6032334477527b880219f427d841a8acb102c235927a8ac7158c2e38564a48301d492052ff8b124bf62728560a5f713f420d527d8d1e145c93e51eb881247aa97cc31725e123c643888f10d814bde351853b08714bd6963805924ab23bc04487e9919a1fa219dc1ad24a90ce619c839506754bce01e92aea497081c92552f184124bb2977c00b02f54bb634e805d0471110e2058442a5d720cc400c8ff10010c2e0378446860f0c2c1c68306a5d3071c3d485fb07b61edc8e881f2a5cf17a4972c60b0c6148ae03a922aa5c7058c3078560a5c304b42f88524a5bf19343b188df123e244a96ec3ad075e315296dcc3925b31efc61e52d7807a023c00a80ca830306048108195217906060c98199205105f60c0801702f94b5696a92d7212e096485f52d784ba097c84652d59e263c2412d8f04a5a73b9c78c82e11e094b461068047044d4b3e1e685fd21bd2a9e1a88343069a2a9a966c10502794b2e26c85a325754b2600e80bb23e521164808844a58f1a6c36252c584d20a8a961c693045d144628885d8a583027406352bf87c60cca95ec10502f54aee3e18636a3c70a8c3d491e2a57321c4478421b840e00cc13e821aa56f04140a152b582720c12959c09d01d14ac604e80e4a55f027406552ad8b960ea2101c1cf0b7a080a955c7c70c6d4aa6074826d013a0a5231cc4090bd217ac21846378c7216f431b486f925a0e2443f886ea54f183c2ae52a5863a4a8e493885b9236216a950c4090d1e10c42f8851f07e9080e074820283d307340f4529f8c1a18c294ec4e70e714a6e4748907923e241a94cc09d01cd4a5e108826d004d4a561898238a527006433552918806018421c528f9052242e47f890aa51b0b2c1d4528b835a29aa944c04d027d4a1e10786b30cd54a16085854709dd20964129283923e)) (q (ReplayFast.packedGroup 6 0x207c42754cd84660a72a65c3bd292953261dc945ea98f1f14a4a54798bd251e2a62c38105c9530e1de83fea9831c143dd54bf87aa1eda421c855108552f62d38632a977169c31b46f5847a4afa377c6f50dde19aaa5cc3cf0f6d150645c8540a96f0b2c18254b58b9212faa59c68b085d52c642e831c894b125425254af82661492a56c85b103552ae347842ca95313a408654a786d60ffaa52c12b0609528e272855ea94308cc18d549f8c16163c319549d892a133aa4dc133060947868f084cea93318348f65497858608cc3fc884d053d21be3d48761058621baa4ac3dd06c20ffaa49c3db0f6e47440fa54918d6a110a29bc0df0c0e1ea438284cf1142229c3ef8869104224a40fb85370f75523e30284952911523638287b8a917044c0ed54898f72228c267548782720fd2a42c60b0b1a18ca437c86f0f75520e2f6939ca9031d843db547f8f8e51eaa3ec2c310c951e63059478a8eb51d425341df8232077aa3dc5990bd218caa3cc5830c6551de356824490a3214445354759136204245cc8b91255111e35a8446a8e71a44114547189361762402c80d100951be0258226a8db05243ac8336a8d71f7c26654698d0e08a2a33c5ed2449519611482270c9e002c23754638bda07a2a30c073249d517e1ee835f07fd517605a945b81ae51660fa945781f251563f9881ca8a7015c22b86a7011249fc21c54518d0e513e020822aa71311dc9c4544da8320b7443051db80d6476aa25c6a7046d4d460018088a5f71f4c42582a2910700ac9a8888325f54e9e28193a6a8931fa447794478d3a1b12a22c2d50439510e023822aa8571a4ca1554418c1e47629f8c693009e4fc2a1fc00b045550f6038832b263d50ee025869105fe08b2a1cc8b30a7950de024842aa747119c9d154358d26013c2185433805e02229d7c7e9275d50c608282f5028550be2a7846723e550b617b822ca857013c2175429a4321062a13c4a9096215262a485450bb1509615792b2a8470a6c99154218a321f429c6c04d2719240e0248902a83f226c43654118d0a5042a0ec2f50459506616e9418a83701cc92d54198cfe0872a0bc4970db55056165833690c321841aa541385160924327822d04560ba414382ad07520ca470b428b85160bc4113541188d210b2a07c2870751503690d8418a0d7018c04e906aa81700e416d821ca81301741889352a80f22b44615405843a499431d53f7807611449fb821ca7b74f6c47453c3a786024aa01c2cb07c60cdaa00c5bd0ac14ffe3279248a7fb193c11553fb82ba04329fcc68704554fde93188e9258d4fd62e38630a7e713f420d435785b6492c4308356a7e34c7c237822d23f208aa9f7c69304594fb6021847b01254fae349822aa7d30a3411553e783164f969a785310aff15fc44653e380ca06ac04753e18082089a9efd24b0cea499a9eec067011d4f6e931821ca66b01a499a40ed855e03b29ecd26311d21b029ebc0430902024a9eac12b27a70f042f983f4a7a319d436253238d3a095c11b44c380ae095c9a844bd897a1704261506b8d4e01848f49323046d419e833853120d514561f283368a1b1454286534f80be4d3a9e7c61b10d223429e6c105117d4f2e1658300a7931adc23753c784e619aa9e2c5330ec94f0e2d4808ea0cb147c21846c98d9241929e0c7530a414efe16a836ca77b19cc35f53bb901a46ea9dcc66f0d7d0c9e193817ea653017499453b791d21afa9dac3df07fd4ece91688e90c754ec62f584b8a75f23bc31d53ada45a23a491853ab824e04329d4c6710d894e9e33e841a9743054c0a88ba0a74b054c21c53a38a3210ba9d0c68508594e7e2e48634a73b0ef41fa512987c207f2835c53b2251419e833852f20d54e6e166810ca7330b4408653978be607929cac5230b9e12ea891c06724251b26298853322451b1e1b183388c771b2431d86c6a72718340ff539191ce1afa9c7c06701254e3628f91eaa71701a4927538980d247c29c3c499014d48461f19210a6ff486499e537190e60fc299ec6730d854c6e3588448906b20d498852f78f4a1ccc3d152f58c1a476294ac5ed03c948de2e38524a4270ac4359846ea41f19cc96352058cde1b028f9c6b9089147c63558448a383480491b40ed80d603b28dac45925e924960e691f292430edc8e0491d8d3a4a5248dc05726791abe12a86ae922f1ebc8da490388124dfa480c03d011d23fe031808e91cb115498d48e388064bda416c207105923862f7921283b707140ed41ef838e07ba0fac1c703e923662f9920e843f081c10f421d840e08720eec1c503b9077e0e281de83af07140eb41d9838a076246bc34123e107de0e381f683e7071c0f941f1838e07c211dc209047510e62018438846f082411b4235841208d2466c3e724091eee3d487ba8f6f1ea43db47b58f521ed23dcc7a90f7121fe22d9370820721fc081482190fe208240ac87f10291fde43f87f69197236446b48a591b222923ebc8cd0fad230646688c0911f2334447489b9202226a44ac901112920f6480883c8fe724043f948939236224a42ac91b10a921a649088688fa724843e9489992422262435c92510d5215e4928856919323fc48b47cb923a1f2a398c9030e611936472864c918f238c32648c591c219322ddc8cb0b75230e46385ba90db23242dd486b918616ea434c8c50b75) (q (ReplayFast.packedGroup 6 0x53c0f75607a3a6581643983ecac070f941d4560184de1b6aaffc8212b7957f619f836ea7d3011c9f4542f878250baafdc1550c0607caafcc5cf097157de1df8139018a07aaafac1330a4d57ce2ce81392bdd57c605481e8abdf107429355ed86a60dba11fc66b2bd208fc19a55eb873a0a52af4c7690eda19aaaedc07701f914561658514ab9f02a407955bf8fee229aadac3c107e91c2e05a91ce8e131c24385866aa9ef1c9ca7b545d87ae517247ec7a911f90c862288320aaf71184ada525788ba495aaabc69d2af502960e680a4aa3b17e4a8e5503881a540a9fbc0572aad20ae019882a9107116c44146818d024fda964c00d259155ae3a9956aab5b17c4ae7555d8bee56faa85c6972771529633f95aca9271394a8551e38c0a478a986c6032619522e3049492a8470f04a5253f3876a522a9a8c02926a1130e23084c28f57015ca11432780724fca084c109064d040e0e481028e631eac39852f183124bc2aa1c3b72a85551630495daa9030f54a40542580da5092a25c0612895521e039955ca74f1a44aa2531588ba4c52922c039274d069e0d39244a85f17c4a4353a3809a4e8a471c073285d017e02f88e2abcf0f8497a48d9839a2362466c1cf119957961de81e6a0cb1a3c83255878816561a9f5c04f27d547ce03a91f2a587013c96155e387c254a2a62d4c504fd550e2f39542abc3179c9aa9542abbf18342cd8632abbb0fd40f4809d247d55ae16581392ad5576e1ed87b6a9031804a4055d98ed21db437955d78bd6135c31755d5875e0fb2ae9c5e52a1156e62f395b8aba31efc2fd861aab9f04e43a985249b7b17dc2f0861a9b7736f46dd85d895532aa40f955cd868e0dbaae5c1f528aa03eaae4c60302a207caae3c5710c3d571630687c90c69570e30d95c1900e1edaadfc56923f956f624a85e30b7552be3a994aeab7705841f283329fd714bc7f555b98166077220dc53510d10c3e1e4826907da0e24187829c864300bc33991b50d3619cc963802f11d2239c916926d083615b421c431f86420de418f47078daa1c1a0f8c607249a07c2a95c5ff09ba54ac29f55b7805a19d48da532380ae4c8aadac673110e4c52832c04d20c956ce02f81910afd247e240891eab6300ec340841aab5f019408281a502fd56b6170821caacb1a2cab255ab80164922ad4c41d0921569e9b08236ab4b0c4411c55a380761a0492c529380364a4a92bc19524ad502e340940aab43208c3ff8156ab3f19cca23559d8ce61062aacc4652ab1566e23284b311b956661ae836902f90a4e0238292ab2f012cac45595809e5622ac9d5751c754cfe4858744a613013498447d98fb24cfaac8c1690379563e0d2808e85271a34149822aab1b0104ac4558b8b4618c2ac4c28f29b550b6348942caac3147cab049c38f320c124afc95f0162270a412c8252495561e0e881d3041e01d401355858bae07342e281d3019a031c02484b8ab0701c41958e16ab030bd4292557f8b4a163c221557d8c1207d2abdc66f04ae1b0aabcc251212555de8ea83f0aaeb1c84717444580ea1112ab9c87507d94c260e881cd261155c60c7853128a5483e228920eaadf1dbc19b556d822a3772714c1d103a6102402180269c47388c2298e28aad70d74182422f809608baab4c0130cd5559e2968438aacb11e425985170851558e02692cc8873016421c556185fe0512aafc40908161232aacc68b2ab155760e881cf0a9e05eaaadc68b08f25566259842caaaf094c0cc8088905720ac10d55559606554e0598c70aaa311b4417463b91d2113431d554f8946117c20c482b90561fa49a8554d8bfa5432aa5c52d061a4c9602a8187264955262a68336a6934d2499e5547879a0fc2986c15103e115fe297857f26194fc635c807527e1551617b8228aa8702dc0ee46f38dda1bcc33555418c1e1dbc0ba8560aa7f216c43b46d78f5e1b5c2ec40a58be2029404e85d9072607a2a9ec5e1291554ee26a8421092154e60b68173004d54de2fd87a9038a1784434553589ca1614291422f85fe08baa99c409081a12e28e7c08101f91b7e37086df239d478e13480db23c554c61f2860f02ea080269ec5f70bf634f2a97c3e502c207f2a96c60f02c607faa95c4cd0fbe22daa94c60f02c608028f1c3d90e0a478aa93c3e502e207f2a92c5e12a11548e2f095092452186aa90c5f92a3f1784a8492290c39547606c81f52a37205c30f55198c3e03e4a8bc7f711b5545604280fcaa271b3421d8488aa2303040f5550f8b9e17242b0550d83ea0a1640b861a85030a141b98280aa171624a805509876e02c40ee516b8bf617f45d94f63a2d63d8c2299180a39f473c361512d89ba15b428451179e5244b412b9116845f1a441175507825a4caaa6ec3c129b9541626e886aaa07009c332849aaa0304b429154ff8bda47daa7ec0df29f71c1415154f98f8618ca8efc70523be1eeaa7bc71b261e12e2a7ac3010ea2510aa79c7c507fd53c635b8244a9df0474a76c4ed021953ae1ef83bd29d30dac3e383fea9cf0daca6141f78c120f6c3b081f6a9cb0ee41b283fea9c701b470b54e1a68647cc19a54df87b618243dc54dd8256078aa6dc68d045521463b887a2899f0a8c42884cea48b0cac0389244a9b30ee41ff41f782aa1eec8e881f6a9af533c15154d586ce0ffaa69c68d045153463d48d52a99f) (ReplayFast.packedGroup 6 0xf040958f97191e0ebcb6b836909260b2ca1183010ea21d2c10a84f319960f8c11f87af0cb24f1a279c2692da620fc13f44939a4235c41398f97191e0f0409596d706d228fc51d83cf187213cc1a395d510e621e443e91d312461fcc24987bd2dba1d443a9874b1ad21c24b5e87a927aa0f9c6b08e1b2a5243046b687b32cd5124e69094811ada165424996bc9f2f0da4139812b07823e5c1658301051a078a8fac2cb23f20f8c3d7823e9f2f09cc7cb8d70a01b16542494f9786d20ae4279cd2118720d1c1e78ccb2d6e13cc5e5962901ae20748e9884d10e60a741b983ec89e70f048fa90a30b7a538c70b815f03fd124e0b181bc84e759b4b688b61201a323c05883b11ae20f3c24996cd102220343f9887507e61ef41f182cb06d228fc51d84f305fa1d443a58709047e1ebc13983a90ba617142e685d72b261b7448b44f398720da427982fb2d961e940d992d489e730e41b4965b0da25b6a249d6d12cda4034647836916c20ec46b883cf0f525b3c408880d102a1fcc422889b10ea0fccb5d87bd2c320e3c1f182cb16c2323c0588369147e28ec61c96dd0ea21d4c3a58d690e1208fcb658b61191e02c424986dd0dda0a04066825b1f4d124e5b085e5038a1ea4a0b86db0e56358406684db09261814ade84a70b5213cc27c8f96adbb30e41b496db2d971b4cb6556db8f4a16a4b65d5151aa158661f182cb016228fc51d9619060a0c0413387510e960854384823f05021ebc36e96cb0bae1b6ab67cc8f06d256e4ae98d611ad21d4c2d08527060e2384212822aacdb40346b88d2116c20f3cb368b6107625b3440688752d9e5aeab36cd21191e0da461c83472baa21d440695d31ad21d4c2d0966cadb34fac18356d3a3a62124b148bcb2b7608c4382829eada3403415f56c18ea604cc1835699aba635a2b0cc0b1038a586413f821506020c1c160875310ca35a440595d2ac33071441f884710ca470c16095d3060a1d4c6b4500d85720efc1b48b61076228fc51d8d71079e332c80682cb04465a645e586092c52035c40c880d2d9a30e4b0c81c30b52354404295caac33182403b95caa01b2d846b883cf201a34841d896d2a01b34845b083b11ae20f3cb688d212d822d846b883b110ea2034adc8d6110f220f469083690dee40340ee85e51ad21d4cb0c96d91aa2021461c500d90f220f443988491a42332c1e780a918725adc1a3900d2bd6085413080f1054a1ec4b3d55eb877e57ac180500d9a4230e41a396b72db640340788f42adb7348461c96b7068e587c89b56c199960da45b083b11ae20f3c3de83f310e621d443c91d31246203441e962929025b34adc8bcb1ada5a546b081630b2a1bdc0df80772db21d4c3b98d6925c6158ca8785e50b7e1594b6084c0adb30c1c10a8c392d6e0d1c13056d7815202d40f585f31ac15b560698920ada75b3440688752da30fb4b67c34718715b36087813303b617946b456cb86020ea410a826704fd5b26b0d80d928ad5b1e05a80d301f1403680694e3226d5b16b3995b8ad874c5cadc56c181520772b5fc39705295af6b0d8bcaad770fb4aea83b116155ae61d895b8ad6f30e41198ccaad6b1814a4656b380c601ac0dd56b182ce10f42b156af87e65ab643996aba3a6586ab54c4952a5710d4a9556a7879a586aab9c80d07920d1cab956a5a3a207caa36d54528da07cab51c5bf0b9e1302b50c215060d5a7e1099652ad3b052419b54b58b7a52d2b4dc5db23ed5a660e783e502c20cdcb4bd5e904df1ebc13783a884470efc1118751060558a63049628acaf1b4cb2b537b82be4deab24c063012503160629648ad0f02a4b4350078466401ab4ac2230ea20c1ab49c7e1108d5a460ac94a8ad1f10d4266568d87da47540f9567b90ae212411983472cf55a2e0e181bd00ca024ab44c58909ca4b82b43c3c102565922b42c29d07020c8ab31c0e32cc5544609a9510ac17035c1eb960aad0708cc8515681908a2042b3fc4d50dee1caab3ed67929b959eea50838105394ac6958800b255d59e68ec809d2c4559de038846eaceb048c09a8026ace748241f95671a3aa0fcab37c41d097959b618393eb0a4d4ad61e092b4acd71374ade5669aa720802b33c4992c450e8e1ce838f07464f1ab32c39d071e0c0ab31c0e1004d598608f8026acbf0b3c39c47d98fb24912b2ec02b0326097c8da565b86060c14b2cc04b0455595e2d487a0acab491c15a5653859a009ab28d10104b64282b27c7510f3959362ce87a4ac9717bc20e95f90a41535e9c083d729ad59262f981eaac8f02a40f5564582665862b21c123004d59063f0887aac7f125c24c8274ab0b17142eb9585097d58f6873909304a242a2b1dcff11fde09447fe563387ea58cc0f453c7a41a4f1c1d45639879a0f245d35637808e4fe2b1ac0812c2158ce02280caac6307a41fa8045255d58be1198ff0ac5b0b3c1d4562b8812102c244562981ae07d20f7c15503dd589eaf5830882370ea4906826f0cd5001e003811aac4b036c06c8b92aaef55dc85756238402476403580e8a81f0efc174940eac4300740bf52ed89224bb4244561f80ce385ab0ec41d0971586e06c860703e9586620e859f0a4d585e17483a8ac2b04e40f556138ea657bab08c0db01f557762f895dcac1f02d407c560d84de505aaf7c59d2bdd54062cf9500ac17180c0fa560981ae)))) (q (q (ReplayFast.packedGroup 6 0x43cb50467b8c1e0812187c5a905931b4c3d2420b8e261e9204fcb61013e098c6478ccb2e9235c405883b7038a0b5410587532d31082e1ec87a904d2202c408880d2386212443287f3108a21d4151829d041603cc141827f0e061bfc02b824f0cf600b410e882323d24d4c164830f14024792598c3d901b653ea585c3e123b11fe62f784b8813f332c5988263013e2c2c5b187f90f7a478a3fcc3e129b1027e665809f07720714b808269076e02c4ba48ad31ae230e43d483d9010203cc3f987ef10221fe442081d705825bf413f574981b6332aba3c60f02ea0812598cccb013e3cd4b808b3118722d840588ad31796020406b80f2ae03098c64756ff87a20f6469154f3a38624aa804d68104fd027e1dc90092e8e0ee404f82cb07ba0c04a7996ff034a0ffc39292d518715bfe16597152dbf5c0419b54f3813e0f74ba383b919965d2461c83ff1fde3fcc392825b1ff93cd61eb83d917993cb664780b116c13c7e7968f1f04b63cd204fc0eb013e098cb128ccb1a4253cc70b94f11fe65bfcb6f54f39f023fc4119974a813f0ee404f900987c253ca04fc2632e8e0ee4804974f05960c0409792c1018e074c04f83a92c4a3722ba7d6250152332c69083d101f22cc63f691d3166235c2804c2632e8e06141dc839507ba0c0409792c1018e005470b974f2c4a332c1ee8d2105aa3fcc7718ff12012246c3ba9002ae9f0f74131974707720e54180812f018e005470b92c1034a58947f78ff31fe23f94188824d180d5d1e13183b90d2208ac17f800f00160104ba394f2ae9b17442e18522ae972f740588af4a853128ca145009987208cc804825f1dc95d2606b8bcaae8f0f741f09744ade35bc478490a304ae42faba2c1c3037216540c1574391561422ba0c6b70f395cfe90483f0ae7b1374554c60315515cee06d80f8ae7346f407e4805900a068ab99c5e52e6520e6480803d107152263029488ae6f0f4cae548eb91ee23aab9ac5e507625cce08a81daae630944851572f84820ad2b7ec2152df95cb60b286f4ae570f841ff5729802a385ab93c0b303b15c962e480b9014d5c8e0758fe4ae430544779571f8d961e8ab8ec4eb0ece1d2cb2f562f81ae58bab8dc4dd15515c662ca8562ae2f11447a9571585960ccab89c0db20055c460a99062ae1f080403591d8ae1b0efc09a80bf03c55c2e0478901007e078ab84c5c704015c1e95981fcacd700f40484f3bacd63ceab82c08104663c1aafbc5f12bed5c0e3f98808ae031adc036846eadff0c5480156f980c65be404756fd821e0c02b7dc06301265be600680e4adef018c95956f580ca023ab52c60307b652040aa96a4ade75bcc12c825321155bce783824d1e095bc6b78825504a63c4ab78d0ad04be3c1a3f0c7e1109d5bbe17683a8addb215c405535f80c64d7ab75c5952d6d5b9e1ec96e6add344dc79d825922315b9e38286052c3247743dd56e584b6422ab71c3bf044204d418056e184660d2c79656df80da01c47f256dda2b242140c68f70adb701940bf56d18fe603eab67c00f02fd5a5e03393c884c7098cb4b56cb80ce4c7ab4bc2bd1a7d0c8ea56832290730054064463d889a1b12131c3eb04c50a7e42b880284c70ae466583cb04e62b4c31e83bf187202041a996cb0f7a35c414f82cb2ad60d746b49697100620e413182312d9e2f2c30480d72b955b3e1f28333029205d40d0856d1ad9098e1ae82cb04c6098435e82150602043c0d185670ada1e8c3b78d6cad2f0efc1ae82cb04460f2c51f8a3b039a474cb148bcb07ca5b3c118969706695b3e1e596cea3fb15b48fe43718292081214fcccb07962b4c61c83531ae21ecc69096d107da0dcc1b8829eada7207406b884d05390a7e61c8ad301020a7c3f69610853f212442b829f0f620c6ab68c7b319960f2c43996cf909258663829618ad9709cc5698c3906a6332c1e5836f10e6248cb658d70ad9b1dbc0ba8336ad975ad466556bd82920802b0ac5f12c294e461f9887312465ad23afc609215d1d763ae875f23ca4e42b5dc00b1c2d5adea78824b1c2e01c42b1566d8102020c60e566b9e5609447bb561981b60a928fac2cb044647e43d691f4a91b0f241a483f08c7b0ae4a46835d0c792cc6b148bca8c7b523419f8d71079e09cc1df863d15a628ec51f8b61199634841d883ed10e621d443c91d310ae20343f9883d2b2656e46b086f716624b6c3d9808104c20854b368d6d0c1e58641cb8295015202f406180f32a7259aab36c1530ec20c7a598cc390f66020485a961f1e3918f6a46833f1ae20f3c13983bf0f7a2cc43c5887310ea21e48e98923101a20f45698b611996348461c87b32b260ec4a40808104c235b410a860f2c320e541cb830926ce043c31e566b81a607fab0cc8571092476410080d30292582614e8381063152366b88273291a2b4cb048b6107620f3c96d835301020fb47848875012e2034adc8d6109aa42eab04cf9721895236b048d71079e1ef45b08ccb07620fcc43991d3124658a45e595311ada1804a46560984e62b4c690834918721ecc04090a32c3e3c22947d28f0e89564e5698ccb17964306b048d209f2f0d4c61c4e1b859a04141804b3186de0fcc1d88a5106922cc23d9d6b71a411bae422881c8dd32e14b148c428c7b02a40eb44f3a6aa075a249c6eb0c7a1ba2139cd71079e28ec51f8273039a) (q (ReplayFast.packedGroup 6 0xf3c69157b582a2067a3fac7f506dd4c3606c930caf6703ac7c057b18d5619aaba3c3e52e8d219e42a8866af5f204c0eb42d985b209fabd6c0d9291559b6b36880eaf57212c59857a984d20f2c14e87d304620b04add536f808a4dbabd3c3c92ba95e961ea8761254a5202b6fd52f02c25b7cadd57a387b6586abd0c68704595e7e169874925394df6153937c854b474c13142a1854a0dec150579d8ede05a499884452e3159be26a966eaf375d8c2e790b0ad33085cb4c5797af2e235abccc6830ead5e5ea9f83ecaf2b0ed42f2811903b55e4e40688752f230f241f8413d807e04f2afdc3d32bf55e3e27292e28d531aa43b8578d901a076abc5c25d22b94fbe02793eeaf13203c42a82e2a95b0554301831d295a07ca901c3ed24060b92bc3c06301d15e16bc28cd5069a342abc2c343068e337abc1d21f05cd5e060078017011d5dfe3a7866aaefb0d0c89b5731803e00440644747ae6242fa3a1c1151dcd18fe3a3863f0e855b3e51096cf01955dee1209292aafb4a640378063091553b6005813e9f2f4884bae4f2d860a012c1814a21802a002c06547338c120f6c0f94273807a4e3a131c3db2af9027ea768d711a7e09cc399809f1f2e0d74510809f04c6323c1d7833f079e0fb443c87f31e5a03f2baac3e72ea95b5e2f784c10b9e14a204fc09f1f2e5dec165976129da34fc1398ad304c6323c61c873306a63c24480808f1f3e00fc79683c12dad5deea768d3f04e62b4c1318f971a420d243998a211e123cb4b8a8f9eaef35c540479777808612f2bbac5a909215d56b8580e300ca07f27cbd4ed1a7e2f2c1e68263191e0ebc7cb833f2adf5ab41f64f97813e5d541f182cb29da34fc1398ad317960f341318c8f2ade21cc7cb95d4aadf35c43048d3f079a474cae481f32ade35b2baad4ed1a7e09cc5698bcb079a098c64783af1a420d24baa5773aeba0104180556f829255babb8c12b28865372bb7c0831e215d561f6975510e55db61f891d50ebd5dae1a59056a9db0aec04f4a219a7e098c64783af1a422b4c1a483c907da21dc00288790fe628fc51d83c1013e5dac2f9951129da5b1cbb68d6d2a722882bb6c1530336043cb6b80fcaed730e45698263191e1c2c6b056c784e202ec9c3564787920fb233dc0d30cf553b61e080d32cc603cc09196469443098c6478a3f1476027c1f3860f14420814b638d6094430f9c307820501c60384a888a21004e048ca765769821e07aabb3c00510355d962c284e52ec7107491d576182e21bd2510c2cd0742084c24e95111442598a112c135044a0c1aba0c6cb2e815d7ea568318aebb0c04b12822aaeb71d843dd575985961d443a5823ea5071ebc941575789ca16142f7841d0a415d568e99750aea705c40b58026aea30f4cb0d574f8bde5302b16c7ad2c595d2e0228047060d49a62f792689e0f3c4c78382511e095c6e04e92c12c13002c074409f813e5822399c73315a55c56480803d002a031a04fc367013d54462f983c12a215c061d783f2ada708c419956cd903659b6002819eac8750bc1e081cd0be64f5446c92c92c8656d204fc09f0f7a098c6658c8f23c635c2b1fc3e52d9928860e692010be6288295ac75325691db63a985f10ed9510eb129443060151b630483db23a6248ca36562586021a44182560984c60afab01c3e50669564e039817ea84709a46b08d5587b2036c3828605092a133a648c2cb2c05027e131809f057d2e9e374962894cb180c2b6971a8edb04e4a6046e9903e0e2204fcd55013e1ba43b683c12e5629946488ba6a3bf18148ef4ba7813e0f04b95826307fe2dc45c9839507ba596c5d3864f04660d2c12290a29923027c1e083ff2846027c1e0972b1e6a355413486e90eda0f7464854f58152489aa11c09f07825cac374876d1aaa29946668609013e0f045f5808107fe0e541ee83051942043c0a790af0696430640d8005033529965328a909ab724ac3dd4d55813e1ba43b683c12e56098c8608c428edb508c1ca94e48e67020461c46e9813e0f04b958bcb013e0f04b958ccb0dd25c0413194f515a6564c0549615016a035c1348f350d12582416583dd2702207440d884d0fba0a7411883352e2a1d6439981490ede1db46aa85f30dda07ac94992bc9aab358c6aa8d5b0c1247f2b04c2691e6a3242860d62504c62e14541860717ba1f861eb80812b951dd6b1f83a88dd3027c1e0972b17961ba4b8080b5199609a404f87e101ae0f04b958f3521820b2c1ee9381103a1fcc426829d054608c437d83350eea1cac07d80812cda135461250c181ae430440e881b0fe6213442d82a30df65824b6986d309aa1caab04cc252c12345ab69d66d01f558260a78233069658223f0c26329ea0f04b95974a8dd3098c04f94f519960f04b9582632e961ba413496d3179a2dc4040962501e61f8459856d381ae515c9c055939e6a2f2c6b88c392c52035cba74c919796564c3d996d28dd33cd45c28c9117ba035c374974f81025152ba5c2631506299656a8a652e9309a406b870529ad53d61e0812b29ba53941ca94f4a8ab51540794283ad020a0a04fc09f16c11bfe1188334813f027c1318f2d199635c41318c8f04d21bfc4248b30adfb01ac0bc46ff876e202c41f81d70dfe09fab50c08103455a6605894fb84d209faa60c58723ad2806134900903ad1c0e49194c08dff) (ReplayFast.packedGroup 6 0x17ecc3d58cf8bde1482a76c01729d963361dc987507fd63162f498c4b1970764c64d2290c31631e2f593030c5d631629085c70c65630e21a911eb1834d6430c566987c259a2c5fc14f07a60a128ebc5e90b06475ac5ec36b0f8a0c3a955c5a7255562ee98b81f2b1734fcc98b95c8af7b0b0cbde42a5854a0dbaa4dc2cb06b6526ac5bc56f0c3d62d63558442b1670ed40ed58b1844e08a4005864f263d5c9e2f39726aa0317c4a8055b784ba56daaf9c7532be54b260e692c883df0f4c0f758af877a5caab48c1212d215ad61ec96b4aad70f04ab555df8bd2577aa52c037294954f61da953ca9c300b484947d580c21f52a4bc3d1292d53161d994c490df0f54437453787b614da694c07329c12ade1e096752d3e0c22559cab71a5215dc5594ab78af615d455b58ad9a7215dc55d4c9d87aa3272c4fc3b1313d62ae1e983db194962a61e783cb07923292c53d8a70af615dc60c58a794ea15d453958558816083cc2a58a586064e3418058a3876e0772996c16926596286c508d4f0ad2352ac50c56f0aea359ab60c3692d81091e1078246b13f5cfc0ee53fb823e4fea5e4c5fb0bfa17dc5e447f98a321fe2c4ec68f0861626e28b8304aa9b035caa65899879a5722c4bc071257962560398448b127005400580c6b1231ae4335588f9a6e15a469d588d978e15a45e1588b809210b2c44d2470ab9621e2ef85dd18456216c428c190ad2306ac42c5750ade30aab13d62708556186c2f9860b10717ec800588187624002c30cf4930c23da2c3fc64f089161f62e785c10a4961eeae0861cb0f334b42ba8d38b0ef0e548ec5875872a0e2c1815873879e4002c38cfe306dd61be00e800f019561b6083813eb0d70f3c47e58698bbe309ab0ac3c12c294eae27493aab0cf020c0d0529d859e4a72648c1cf192161961d881dcb0bf617c8b984532311618ec2f8f4930c311447aa585f88b2117c8b0585d8bbe17746974cb98bbe177465c585b8bba28bac2cc68d0df14a069409322b0af5d2c95753fb89da4feac2ac6b90de5614e46e84290fa21a3c18346838d061a1c1815851b08a10aac27c685085d61362ee8d36b0974754b805849968602cc69a5847b08e2b2c2b88d66b08f15dc2b48ad0ac4f013cb1355e1876e5782ae1c5fb2b8561161e081350092078ac21c13f2eb961063c58308b07f0f04b4f830506060834b3a583d8792437ac1dc0b315b160e621680110cd54eae16693aab06f1a34a2753fb859a4feac1ac5e10bbe2d4a94ec74d25391d1e3a3908c82370efc08d56618bc217745ad5199a2fe466422c8f608d171a2c2145617807e598404a514587620ebc58651339ff23e8c0788f0ea24b01a488dc0410125445640b81f2850b17f414281f2a22702d40588ade9e7f0104b244f2785e2585a78fcf27221e3cfc128825d1e3d443e793825f04aa3c7a79fcf2104ae443a793cf271e7e093412c8f1e9e7f44cc1278f3e9e4f446c88a82531e4d3cce892911304a2097479951139e4a095c8895125a24a3da41279144ac4f0efc024804d2c4d60ce1ce838f061160c632d84eeb05f177c5df582d8bbe34cac15c3c1039a594e9069653075160a6465861cb04f17f41e6861d102e07d2c12c3c9063555361eb954cb0470f2cb808b86a9430f44a5058218bbe17746ab550d8bfa0f34a86581f9196187ac0ec08308c5606e2fb853cac430054b105819802e002c0a2577f8e925dfac0bd54324125c02c0ac3cf079a2f32c09c3d72b9160469f594d325a212f2bc4c1192f125e52c07c2c32fc16036b5695d4b0034b44a3781e29087210c17157d5825a07aaa49c5f129255e162f881e8adfb5f54c00866a81cb0394b7e4c07af0a301c5fd834118255f1ebe38cfeb01717c42915809817e04a40f1579787925e5ab04c00d2c11601e006800b01cd6016bc096dab007010404740e5803a005c0725801a52600840725569a85a1a44ab457dd87ae572aa56c3d329595d6e30280db2fb94a8e1ea87612eb64a8ca5041df876a077abffc2171825077e2f281deafd317cc09497e8a3cf479ca4051dda3ba0a82bfec753293559a63079668aff700f40dc40c587860312bfcc0d901f15fde1ea975aac530f64b144b5982262d62b41c3432d055fd630792fcafe751cca6992d1258651bcb6b57f1842e4282bf7c0170285430686081f2afdb3e7c968908caf070b0cbc142e7875a0b9abf5c8732e015fa606081e4afcf05840de49178dae245a92cc67f24b15f963b397e48ddf1d9c3b586eeafcb1dac37952758d6a49d2b33c5c92ccd5f8e1348d54afc309a41d987d2afbf120c99c57dd8e0a5272bedc00d003a050a37fc819103a1f4c42682c10dfe0a72becc2c307925e44a9f831aad875b0cb0d57d78682581abcbc3412f2d5e0e1da97832f295f5600f801901c95b4e1c082c12da60a72be9c01d002e03a247dc83711f50c761a2831c8b6f0a8c267884b0b6e1f4aa3ec3d128f95f4640887f32e75487e90f93f2af9f202c8e997a2af9b0f6cb56576d87b65db2be5c2d306695f2616182e4a54b0f54bad876102a64a92ad4c59d2b515d6e300975aad8b0ec4b62520385860d049014b59822e2d62be3c3411a415f161a7973f27e55f0e47586e6af8316543b787a2af070464bc157bf8282045481057bd82a65e92bddc2d1066d0a961528872af731d8446b57b78792))) (q (ReplayFast.packedGroup 6 0x8346058e890d264fbc46e942b312249d472f8ebb2b2a1ff475a80070cee3ae428b890f1d551ff62ea85c32b2a636425f400798161a1c0288e890b96102c10685c30f5e17541d3869324ea3aecc488e5f089a50ac46e93ef000e3aac48787fd1d71243e16a943b05ee37b4738819512351ff616a85d10e764d0417a8e710106246a003cc0b0d0e01447448693089a240c6df8029320a1ac475b959b1d6a1b5410698911cbe08242e5840b0b861ebc2ea83a724ea3aeca1584f10d2a4fbc16a93a30a2e37b475c872d0e8a241448791e50ffa020c0034c0b80a211342308c0b1c02097c12b88f92482395a47cc40b08661ebc2ea83a70b96170c106804f27d61a4c9f7990511ba50ac13b989124ea0b54358849d09e2398472a8e671cc650b49938e6511f21cb499f4e0580ea5542700c40b08661ebc2ea83a70b96170c1068e0127d61a4c9f7990511ba50ac13b989124ea0b5434a86b1093a13c470292df1d4a3abc76385171d8a1cb43a2890523d24be492f8e08a5bf641434a86c111ba12749f5827711d2239c47a91e9264e4b7caca8ea2a5bf172c205820d0b861ebc2ea83a70d2649d4acd91031d5a4be492f8e069c0b398473186d52f864812700ce831d0e38047478e051cae4ccc03a91f3061a20bc296854d1d1a3a4434b935a9c0b1a7402b86c111ce47a49a9830d24be64546fe83171d21380620584330f5e1eb410686910f22624433599231cd2395c34a991c98170144219844d0cde302c7418c9f8e423a2a605d3ef28561d4cc9448c580a21a1c2268d9d1b2a4fbca1588c50ce21d4c6d148c59b32231432580511b2a6414106869331223644226942b09e21a549f782d50d0e367460588f911ea242c47486c104aa1d146c982f71b45231610680511b2a1a4cc488d91041264143588da10b96102c2e187af0baa0e9c93a8da50d2a4fbc16a844d2856013c3438d9d1b32566c6058d9f11f223dc36a8863118a1cb46d1943b285a364c28b8d8704aa0c4c1aa81971b35302ec8286b11b42237424e93eb04ee566c9938d9e80a3102c3d783a50baa1eb41d385cb0736170c1d0820d08023814339845f1c02624493a866b0d2a1ac4605805100e601bc03484411b120cf415a8d851b2236946d083170536082464f8ca504761bf43ad93449817381422f820d1c026244226845b224a364410487ad0f5e102c33586b11b42172c2e185d5074e49d46d28d991b361a54339840107360e8492f924f1b120cf42968317181609546c987911b461cb43b2891311be1b5475ec7211b3d302e60587b10e52369a700ce0508b6117c208844d07360e8434888371b32643c753804100d2025419d9339036e38046f495491cda4bc472d48378d221a34327867308020e6c1d0830b27fe0144039807500d236246c88d9b1b3e368c6c2869d0e32368436a829b106e36943c28333322920de104872d062e193441b823a9c0b1a1c7028d9d089a4492343c20d0d0e5ec2702c45d080211347508eab32661e443c28eb91d7619f4396925f1c0a0154c9a93331cbe082418b86a50e323adcc9b806f249e14b43c88eb90cfa100439687290e423af475a87b10daa4b7ac9bcdd51cbe08241d2839b1d6e0ad414d823b194a20c437e88deb26b1e141cd83a124820cf2c99c44d24be39c41cd83a11c0a552472f83330622094c60459158f5a1ad4c8a5549a66655248f9593180aa0634a1958918f5e1eb42059890b25f1544c97589ba8561464c4d592f8f5a1adc1988770a8633a1c3bb8e90a767012ca185315a7664c52c96c451248964ae339845f263164a633786711d823a9cacd8e9c906b20d494857b18f5e1eb420597b0b24f1274c92c047051a4aba6bbc1c9039635dc10487d6b2471ebc2ea83a70b96170c7488e81081649d2c90c66f2369647e39487a4aac3013cab0591d91e24c72c8dc69d2751553e014866f2a9d646625184189cc3396c72b8e592b363982c8bc057123950ce22f94328fcf015c20587af0f5a0834c82866b0cda1a44c8b87e732361dc42a69918b237569470659198d3a015cad286c51bfa382c701991911d11f9ec8b87ad1c0a3aec7448eb9031a1dc401780890a9a1f9c7559919a45a4c52c8bc7ad322e3aec744877108ba153475559178f5a118422f8e911d0e64562a68770b227116422f8e80b21f643c74f59119cde1154735590f88b63a0a9d1c693274564362a79460b2173a542288e82b213642422884551d0d642674b845b1d01641e0d292b6b20b1ebc3d6820d08121a4c33559039d323a242298d9cb20319cc3388e8ea237019c88d58ffa60a4d3ac7ec68f23ad63ee09f94e5028963e63df94b8b1ef1f141b393b4b1eb0ef40f158f38a5e1a8c3b258f185ea4b42ad3c69d2b4d63be783825d04ae422a6adc60907b24e04382881f1ab563b608a966d2e6563ae1e685fd200163a606c9826b1cf18341f08200b1cb053c85783452d99087e01b867f043d637e023828d0456193cb3b532f80ca00fc997518fb1be463c7af58e3873e0e6419945598ab25242c70c6430e89217e42f9310add35ba4129824d1e55463e8b3845d231d637ec6f8f7108a645e2c6fc44f08ae3d428cec727233963763bd872721e1636e0318090b1b30a349f558d7851a58da948c6a72521635684690a3049e3c22c69c27d1e293cc6798824d1e795e161de9784b1a3) (q (ReplayFast.packedGroup 6 0x14e46f58d9b000e0bd4a378c1f04ae397415c935c8a733a1c00385c30ba2010404c85211d6214d46f5933705ea06c4bf745358ce637020d7ce871d5619cc00385c30ba2123404c85211d62017c6e08dea80bf010417a81b12f02050a028c727086601443e5805f1d563adc246405f8f9601443518727000e1e4424181af0a6a36746d186730d7e23a4473922d24da64b402f8d871b1237fc0da93b309e226e229ac0510f9606bc3518727000e14d46ff82f5036a51bc336868d1c7237e447488e7245a49b498c805f09e24ecc703954f051a36b229ac0510f9606bc3c884d90e4e001c29a8eb91bda19f439692450a062214485873e8a6b00bc02c8791067e1a8c00387a70ce637e447488e711de48b493687e92632106402f84390bc6125429c8535121e50cc4db992d1ae621ac401819e936f1e9c6bf8df310d6045c4678619013e2fea487c00704ae26dc9228e0b1cca50f419580710d661c843278e171d8a243c76049b784ae376c6f0943d065601c435987210c9e385c6f88def121f4fa415784c92a9e36a20d7c4830f221a8c39380071d123a3c6ca99010d7e1cb447488e7120e49b4486805f1bfa06bc48784f1276637943cb8e93136e095c72b943d065601c435987211c2e3a3474582970f621c1a4dbc02b0e4e3a248da81170e81243e00387910e4e3a24c8086a30d7e23a44838e8f0e5a1cfa3e5c0510f9638943c88727121e06bc4db84f1276626fc7204df9800e1afa4dfc5031bbd26de4db86730e4e243c0d78e610f221a8c00385c30ba226e46ff8529137e368c6c38dc1910e49124dcc673000e193c346943d1372368c7608e6526324864aab49b98ce61cb435f88e9120e1cfa4dbc727121e06bc73087911d72367433e872d136e221448589b90e7d26fe60c8081157926e62788503276637b24dbc67d000e491498c8ded09e24eca487ce39000e1a8c33986bf11ce49b402f8df88f971a8c39380071d563a1c33987cb1c064c1402f47cb9d0e1c9c75580511d6e366c0178673000e243c3e584190e421c649168ead1d5e23a4a85490f8b9610cc3ac85d10aba1a8c99e8c211836239c3b091e92622300c1958e5c8f9717542e585c30ba2095c72e943d0e42193c38ecead27d2243a028c7590e4e014439487a280a301440e44437898a21aa0e4c7271c71014693a86a3000e19cc0e48051086e1afc47488e7245a49b4486805f1bf639846c9802f04ae1c8438c959d1caa39cc73a84a30e0e36d414b98de886f1a8c003825f0d7e239c936805f261e3632028c6730d46001c21b825f0d7e239c936805f261e1ca438c80511b4d10de3948e7b0f621c6473a41c98ce61a8c20180070f4e4cf447488e7245a47a4936805f039235e46fd8e611b2600bc21c992b2b3a14e429a85e3092a21ac467861903961d6c3b09311086e39ec38e87150c5a39cc73a89b70daa237a21bc7b11b81072e61084d9187507263518007267a239c20187a7137230844df84d509b216442ce8c29187630dc61885e3082e12542fc8535086e1864467886b0392072c3e549b9800e1a8c99e88e724da017c339891d11d248b476487b11c9a1a8c003933d11d248b4473926d00be19cc48e8ec9261e100c38e89b923c94c3e7308df8a3cb001c99e88e90ce6367c8f287891b4526e6351933d11ce49b44748673080610e43ad86fd13713b266e08ec90e2a38fa764c7191d9137060038c1f0f7a0e4c26c848325b630549da87210e323afc7048e631b42637caa78dc0a4eb1d643938e870e523a4c93a87b125f31c6474652759d1239a497c800724ea1e74a1d8de4a5f3097c12a8d951cae4b7e241911aa4eb308424185a91b2a064c53e51e58daa1cb44dcc9b911bd2476030891c9d6f010474386730d46001c2e185d10132148475886bf11d2239c916926d325a017c6f58e0305ea641a730c04109060cea6ffc04b28393756739825f1b3d36ee12b8e649817094c98e490f894636ea42fc081158101463d88da0800f0144226890f11ba001c42f8d9908a63a0a42fc72710bd001e003885f0e4e3a52487c85f18164fbc226942b00a2001c487930f1c5a363422b8e369817302c42f4d979c5a36342298e249817270c2ea85c30e42635c26049c38baa170c25d82930971243e1c985c3074217443a989c30a49217e42f8e38918b644c6cb84511b29217e00380511c5a11646c64051800e1134020805110be5e849f7890f1d32642404b806700ca37fc72c80631ba2172c1cd83a1036e2314735490f800e217c9f780412f420144031806500ce243c2288e38921f11342e5839b07423a2472b8dcf1bfa642498588c51cd1217e0288063000e113442f890f1b7e302c3898dd309923a926dfc7fd11b9302ec858ea0921f001c74a885f889a025c003885f121e2dae3938e98921f014403280071bfe019c72c80631ba2172c1cd83a1118a39ac0db890e918b081419f825506220ccc06c8b6a90bf01440c282d500ca019c462845508a236fc19f8dd510be0e4c1d08e03181637f26eac3930742397472b8c0b8366302a42fc31104aa217a6dfc3930742243c0db81b31cd2302e93e8304921f001c22685c30ba26424c88942b01325602462c05100c61c9c38c8dd509923ada1d3ce0909923712028c041089a024a003c44d000e4494462400780a21a1c205844d0f5e17541d385cb0b86) (ReplayFast.packedGroup 6 0x1a1c7508e83000e011c968822b05aa1a44753805905ea01846f4405980023a543438ea1008e08ac3488ea705263a8c7418d7d1386001c3d38e6d00b2190c2b38c1f187a309c23a85a30b52167424f84a10b22366461c8a7b185e30d42fd818d09ee4d3429f46439d4e3a0c2e185d11d3e148427d8c2e80c319cc92287d9245a190c9db4059808e08ac9688393074239b4b12825f1b32018402c454b910e00d220cc28d1b7100060008e30874f13246e9432785621acc38641af8f5e06ba0e4d26d23d24c449488761187906be346828f0df1018609580cc80bf1b4c2444035806a646202cc28d25ad00e6369962a8003001c3d680390ace00040e4869b00b21a44a1d974d0eae0b5417b8e250ce60c84918937911ce23b46f18d8723d249b44318041269e376c02f8df5248e37840308239046e4a4418682970a5a152c6f88705039615a4618405f8d364d3c6ed80650ace10cc20187af0f5a172c2e887590a5e24742ae89b5186e26cc6f09287011e37c40c286fd0eba0d5202cc1c90d36000401c85670e4e10cc0039901035e3a3c36288e724da4d3c6fe805909fe379402f848d183d016674785670ba2170c290800707260e8460c848d0082017c6f293e300b239a20d7c1c9000200e4190869b000e06bc27d84fd1b4637cc02f92311c16239c936934e835f00e42b385d10b8614840008c2e80b30c1416f8bf8800300e42b387270866001c3d68001091a06bc7448d9d00b20c9c348943b2e9a37b43ab9257032a13f417b81bf0afe39c475d8253248e397a193c727035e3a2400080390ace10cc24680070b86174429084191d7106be34d80010072001c0d78d9504ae395c38c87211d1a3a2ca8588e724da4c849a78e91248e37f20d7c1af0d361c9c01c85670866000424687ad064e0e9c348943b0a030bdcba68756874f1c8401c869b00020e9c760957b1b3d0e9e01c85670ba2170c2908727000210cc24683a70a0236ec6d14501800e10621d3c0390ace17442e185210e4e10cc24680070e320e9c6d1841989f6352a1d3c007074e3b14a8588e9245a553c2648dc3284a375a1d3c69b2af50c9e6c987211baa0c9cabd8e76864f159c00385d50b861a44a1d93e92e9a378c26083271b6906be34d87270072159c2198001091a001c2ea85c304be09546ca8d911d7a1c840d7869128764fa4ba68d870982360c193c4fd094635120d7cd95067e159c6d184fb00a23624076d2470f410006393800700820004348943b013208ac71c80ed0ce606bc6f182551bc21c84891828d1bde37c46d5950b006a50a2076c0070e4e00e40208001013238e434d8e69193e095472b912327ba3a34a8588e724da4d3c2648dfd01da373a0d7c0070e4e00e471c869b26e9000639380011c71017e03281a53005000601c85670ba2170c2908041000e1a6cc8080011d1e017c9a78e0b27c6000401c80070d36159c2e885c30a426404747805f269e382c0208e7704aa3994923872122463b049ee83a71d89017e003888b111e48b447783271be6017c73b82551cca1c848918ec12a163b12000d9010d3600e400398ff000200e4c8085670ba2170c29081af1c32095470f41af8d36010401c8007035e106402f93731bb5106602093e2835f4f8c6fe40018072640434d800700ce06bc000934f111a232420c84fb09fe3a446f2872d31e60c3418a96cb1cd2193c6ff44198082001c28093e4800300e4c8081af00ce0104003841927c638346fe84fb000214060c2808e800314bc000857e883300e42b39901035e1c9c3d043a7b202010400383930742542c26486d511d223d41d381a5060a08b4113864f04ee0a349a386e71b52128c6e743a787360e8419b8dc5055e587a0d7c69b0072001c35b9247035e4d3c8919347074d06be34d8007260901460c893e4807338dc442848300720724338869b035e001c02887211baa1afc47488f5245a241c20c8d931b2a0954c968d911b0e012c28086e30926191c13b874105aa089a280c49d0946360c14694251442361490984c91b41106601c81c90ce206bc003825f04ae39a472a802f2a9e10646da849d051a50945108dcd2426132473a4051910a168c39388b5035e00e439d879d039219c434d8051000e1e9c36288e911ce48b493689b708721f2c2ff8e691af200bcc9584190a0213dc24a886b119e186461c49b7910a168c45a8483035e0e4c1cd8da707fe243e96d8c148f971a6c00386c511ce49b4474922d11de389402c87e908061e9cc9887cb005e35d4c978d76916b22142418039039219c40d78051000e1e9c3be8d811d2239e445a8da5241e23a447388ef245a49b43f487ca910b07240d78051000e221460f877d116b39e412f82551b4a4b7c7334885910a07240d7800707260e6c1ff8e1f121e22d4726490f84be09546c692df1c3122d696d8c0c910b06bc0e485a7012e387c0038d8d1007097c60f471d8c32233c29ac9152eb500e6028872700723aac75c87771d7500e602880390ce650c4c8040398a6a23a491680390e3a39023e5c69b005e4c64c988439083213742ff84950bc622d238ec0510e391cfe02c802b0326022238ec7771c9100e60038e871d621a44a1d8deb0072106429cc5d50b96170c2e887210e3914d634d8df8835f0144724878500a21c9c2198eab1d661a6c3bc8eb11d0e3aac00381af0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x221c4468457089e1e9c22a87271e9523ae22d8f56911b221c3d3888d08161024230845d0e4e458a446c40b0812221c3d38f4508b61c9c7ab4887910e2234204840b0e4e617a45ad0cb21b2114c788488d88161024c318f690e4e221e7b0840b081245a4229917e910b1654971485f8bd654ca41bc1cd12da13642e685c52b151ff620587fd21ae1c8c87147fd8ffa113400d801308a620dc0498f1c906f1ff422787930e4643923fec40921aa1c8c86447a78f4e102c20487fc9007117cb8b47fd9e8e113c7a947a788ba1e9a3d5c3b931ed13e627c886a8c4b1eac7178e310c4a43c2314c0b328e91896314862524011f9e40788ad0a0d1f661e783f08f9736c490047ab8c5a392c31686230c4e393490047a78816102422b915e8df31354b154329a52603a2192c32906491b9e08b811315e11b965fc8ae7022a29b235cc067266d1a1e8f4926d274a4d4a321c1ab2db5174630686328aff0ef4aee40358cf200d2030c06121c9106620c90590a66438220cc5310a5e418a0e4c1c9204613ec81641c989fe13f48684061a1ce115486b4007809e0004ac393f0800338c4030800127de001c3a981c880c3001c00093ef0ea650aa003c001000e01843498dff0b86174429282f7a856072626a943480c3001c393991e80b306642bf400780024fbc1c983a1000e016423c989a80b3018402c8ea680c3000428b841880b3001c00093ef07260e8439d83050a321062003c001320a1a549f7800705ee190c02c8ea70ce21afc02c800127de0bdc7538643320a072435b8ea90ce21cb416a88e9120e1d14278841880b3190c000990503921ebc20487ad0d264a1c9f782f70d2a0b5402780072ab611e4a1584f100b23afc762866f0d7e4a6c31f4059800211e446e849d009e556c321990503921adc34a93eb04ee001c03091030cde0162030c00700024fbc17b87af08121eb434981c9250e641435b804f2ab611e43cb92df0d0e237424e942b0c864fac13b86b91d963b0c33880608d731ec461085a110bd1a1e6d38da51b421ec46a94643800264140e486ad1c7107263c2800127de0bdc3cc8e39039211e446e849d0c864c2c00099050d2a4fac13b80071d7a191e33786bf11d6124a321c00127de0bdc3c287991c72072423c833f0ace641420886430d7610ccc948e0104ae23e2321c00127de0bdc3c287991c721c640e4c00127de0b540038ea71cb636fc3fe8ea90ce21cb423f8467286a366474a84f104ae1d140e489048a7310ec2ae450186ba49da250cdff268110663fe943480fb01d49094061aa1623ac9934059a64e23d447493b88003018402c800116d601843438e3880c3016425092f909420164030807c865b0194ac7407d800201f419687191b410cb6238936b1c7d0186250805900c2000403ec7191d35018625080590832001c03e80610e323b14337832d1cc61a7412b957b1d5e11b460f432da6660c341968ec70d321cb435f957b11ce3abc488846d0eca14b48f944f784ae015cad3407d8942016420c866f09ee1c6423686bd000e0e6c1d08e7504be140403e9549066638247318c03062a1f9a27bc4a100b21c6473a825f081613da280c6b90d6a398cc8b8ec689ef3abc00387af0f5a083427b8691287619ac6f8869526c913de75793151d89128602c85010dca190c34b8419000e13dc323922d0df21b9c20c866f0002001c10687a704be1b0c47388ef23d21fa42508e8f0d226244c918c0b1cad12863378007005e00d4ace84a11d621a4429c44a1800e00bcace849d04be066443f93f72866014c2508dc3324a375a250c20d0d2250ec25047a79cd239bc73b887f2876378a37cc0590a021be439d86bd323d1be602c86e50a021a5c32184f7000e1b9e23688031c3d191e34b866f000e4eda27bc4190cde001c9db8d95083219bc003922d120e00d46c1828d27d24b4434884f705aa191c6d145018dca190c34b84190cde001c37388e911ce48b48f480610a021be46ca8da3006a49146c187a71b0d1be6030922d083219bc00386f90f56395c7328035248a36cc6f087a7851a63c237cc4190df648b43d3866f000e1f2c12b86f926451f2e72b8dcb006a01bc9598db28f4f19bc00383a507360a5c15a93231cae00d40178db3324e56723aec297264501863d686912876018237cc70518791b9e20c866f1bf11b960008e2c8c8710643378001000e06bc740864309063a5ca8588e9245a241c01a887f1b6e379c146943b25a23a7416a864789f618fa321c0410df6001c1d285cb0736446cb2480931cb2374415a80650536081406c8b8e8a03172c2e886b9266601d4915832d249248e4236856089ef366c2368836894362446f0449fa75a49ea20cc7211c7906be238912480b3270c02c81af1d4501660008e950d0e3a8402c82771d06001c20c8e5b00ea127c9098ea4893f19cc36a950b11d223d4372441980023a5402c8e830d0e3a843398007093e23a491680350831127e34e86be80c31e4428040599d06000474a86871d4219cc4e1800707260e8410680591b7212847518035245a23a40308ea70d2250ec9d3947331225dcc72d95571b31018674184a300c239b46138d47093e097c23a8d9889431ebcc2c40619d0619cc2518035245a23a424f878500c1127e39d8e830b86174474f852109f6355a030cea90d321afa02cc0011d2a) (ReplayFast.packedGroup 6 0x4241d4485f8c2228642c387a68df3006c00984830121199e12f825b1e5519763e2945e8cab1f1436987a2848f1f14c5742038406004c32a822b0072091c069952f0cba006c98f95e306d6199a123c0130caa08ac10182bb048d199e32e801b0026199c3b886f9211a427c845898904aa5bcc42f90968df3197433387710df2430c859824d13791be600d801313121be43a398d510bf121404946f9937e096c39390ac848f578c32e80250036004c3338021048e03a4a978ff11fde1dc480189bf06d63fca101c0390e4e0aec1b580130caa08ac00d8203137a4b549e180930df2277220dc5fb0bee28da1d3c1c70f520f6c5d34203819e17e451f40ef81a6546201cc0ef0072006c0098a19012637b2077c0130caa08ac849801b004a008415d82470072024c4de8a190f4e02143cc8f3080bf102c20480ef0f4e080c02f8a1884071f14101432987b21c1406d9488840703bc3d38a190e4e03bc00d80132abe023c1c9839b294d03be077832904060004067865d00360aec39389bd08de136c24198ef1c710ca620582030002197400d80130652394426a82bb0e4e26f423780931d32094412e8d908653080c19484091b9e006c00984d51432114c9e18d84865313241938e3e84070c9c2058ea51d2a0e9c077c6630caa1974333802105760ca2067c7c70836033c1f0801b00420aec10140cf9a8a106c2d385a314da17b431385eb0036004c01082bd0576033c0779132883735144e0862310be008400984d701920af426c85a714da106c4d8896c938327044dac9b50816435a4e0d5c50036008407349b59ff20c9c26490ea9363102c2048d971bc248024d6cd45004a004c2d38599027d26264e089b50ec226b242fc2bd1a8a07344c492010c46519c00980210196217c33182bb04ea006c1de83f5004a1034ac494f7048e27e41fc8d450036004c2d193c31e3e37b44d849f9802607346a28025298606d4175859902852626a3380130042172c15e863509ae032a265c7c30c690c9e1938a3f1a8a16342d187c31312102c012801b12ae286451a84cb0c1a26840bd89f8899728641938a3f099617b40e692010c6a102c00d801308121c4404888c48997132c1938a3f09ae1c3c42f49ff8b3235124fcc151086a41623dcd4df0f7218044cd4989864e28fc3e5c5a71a89132e010801301920c9c51f841b144e02cc4bd441b9a8a3e8c31386231b5e1f2a193c3271b9a0c9c7068e230df629142fd89eb11fa18744c489f90996233c20d9747122a034ca4e49dd93ba289c4e9945d134126264f588fd07b626224f5c7bf30d500e6205801b0026102401c86d32786122a265c3cf07aa27aa20dc7a90df6233c4688923122a1ee43da837d079e27e44ff84950836132a4e5c9cb2a7935de2bb8d76864f0c9c7118e0d8cc61974704c2bb0e1919e67a88e0d1ebd0c9e38c87170e1e102425e849d0cc619542059171234a461c33c87132346382434d8e2d281a0c9c9f49579228538b601d93e92125388e52287bf141138362288f769c170f2c1f94e09881610248b8918708a2468a6f0c40b08123782462c8c53205269e2fd85fd134d381e2f08dca9c0762648ea95469c03102c20490c921ae11448734dfd8bc20ec4c754dfbb1925e526fcc2cb2eb937d64bd979513d11ff620487fd21a925ce2f085dd12e537b620584091bda3d8c2288df388b23d1a6f8c40b0812435c86484531e1d37be21a80d91fed37b6205840922be200c8c04debae6604544024de98816102424a84131cfe21aa6f3c6191bcb226c46a4dc58ae23714c4c4de39fc60fc26f0ce231b15376e2bb861924525cca6ebcdc5270137562f089209ba7093c8494dd18572588a6e6c5df144d372e30c92292a79371640b86189b8707342f992009b830f5cc5c4dbf82a663b26ddc3e502c250526dcc7530b4257d26d1c12d0b42368a4dcc40b081e165430789b89b6f0f2c1f64db5810e068a6d9cf0d1e1611447894dad89821c8425d4dab84d2037ca6b4da9a62e5e52433c86705c5369e4e1817e9b4b0ee43e28d949b471024207980a9b370ee46cd4da1a1723c2422c90be9b3b114c7894d9b85960d641824d9985960d641ee83329b2b0f84a6a4a0d86ce53623fec40b21c61ff42289100939748a430f496d92da283405b89ca9b133c7412790b49b0f527448a880a9b0305243ac85629aff5bccc6a488f81ae5f72353c34d06dd13d63d3865d0816006c2048a19141235fc51785770ad2255c51a8369265a4c7c4de89f3068e13d44bd812b1b0240fc820903b0d4e4a44369888f208e23bc9de4d81881615dc4ab8569146a4cb44f989bd068e102427e90b689eb15a451a8a45079e17ec3d4840b0aee255c99689f3137a0d1c2ee8409038a0ec4bc8887310ea248c40687b9237613d427e886b098a453a6bfc40b0812103c3a993c12b5a149c2de897b021e04cc8dd8957101615c44918a350aba29146bec7591af317ecc7c4d77822a632a6bac8070c2d35ce2e68632937f09344df4537892a14da6a2c7c30c6e1e9c26c8a18993f036c7c04c0b8eae1e925fcc0d91fc92dae305855e94db006c009809093870f84a2049bf862626b24dcc1630abd26de30689b38bda18ca48ec3e72a5123e62de83f48f4f004c00d844d01261e9a476d3590a0d2236c2f845708c211748b14887889e11547a547a78812)) (q (ReplayFast.packedGroup 6 0x5124a194df5813a01140094df1a3b237b61c581e89bd319641ae82cb0cb6193c11f4dcda7d660dc25e4dc380de493a6d1c7350a1e1d5a6bdc0f3237a07726a2c4bd2586424a619c5dd0c3530b61d0839300020c043ab42438c16090a615d47b0b3248da39ec5fd222a186233ec67d0802568c10e873d0dbd1ace35982b1064a0912009c01323b515fe009857e956f004cb344a9f802660e253ac013307d29b60098ab68237004c08d4a5b80265a7a522c0132ca528fe009982a946b004cb3a4a2f80265dfa513c0132ea52866009937a9423004cbf246ef80261bba504c0132eb127fe009964293f3004cb3149f380264f1a1d1c013074527a600991f4937b004caee49b98026576211fc013047d1c260098708936b004caf449b1802654e248fc01324791bce00986f28ff7004c91f474d80264a5a335c0130cd5009e00980268d5f1a7402b867504b200b435793530e9a02241a293db288d1d3633a87ea8d5f1a7433a825926c112be9248659093512b692e800b2821018646e8499095250ac9f789b900c2237424c84a928564fbc256812724d6435c46e84a9095e26d2256d42b11ba173c9f787532681018600988dd092e126425484ad095e173ca1584f127de0b540278693041a247c3578095004e585c0c280ff27564fec9a094610e9a3e8486e806121b6409433580310d2a1fec9dc46af80ce01944d88069214e416486e80610d5e436a48fc8dd123e12a486b49b993724c049d5926b00d2435a4dcd42b11ba126425484af27de435cc8693ab24d626d60379132936301a485c84a1813212824d6c67131c24ea24d3c1050352153cac98073257a0f94471899513430d74939499b93363c342278f0a9337117422b90c6932b14640d493cc917f146445f4991808610aa4bdd3c9066e385a4b9c02d00aa02224aec87d2e01255e0008e14928f1a5c9329204906f39343fec7291c611f2e1a097908f730d24bb647b58d5a5b2a3d3c189152e296c0aa8a9e8df301a404946e780864e3a372c69d27b118961c583f48c2313942c1852083b304540ec44f5873a0e3c1804281842e0a02207d0571e12061c810440b8dce1b92204c409081630b42b88c2a881715dc2b68c32881329d453c856914ed0c9e00792ee81cf32242bb8a86804b043c8dd4021ad6a47449c0401b86b6500a009c625147e289c52287bf004a269c01088cf0026178430e40138036189451f80e730b6004c204840f2a0225ea073c021119e189451f8a27148a1efc01289a70c39006e00d8a18804329148e997a3004a268200dc32709ea004c3d38595004a266c205801b0042039c21a8ff689eb009400987a70b4226542ca899b09ba189451f85dd148a289c3df83cf0ace187c46789230f7223443d489a70816184426384c90f6a21aca9b89911af6370c4ae43278f4e159c5138a45079e189451f87bf2a3900960098327004a28fc2cd8d44804b289c37c84f5064e004c01284091c4629146c88db913d20d344de46f98df225ea27ac6f909ea25ea37cc6f9064d13d627a8013137228d227aca27148a1efc2b38a27148a17dc2f0802509ea27a44de834d0fb21316c14887a88370f940b0835b28290c9e00983271372189451f84c502c20f940128e23148a28bc20d8973144e18741b188cf11a2248c40698f90eb250546fa44c5804a388c522841b12e618744678923146a52044f94327802600942058625147e26e43e58e23146a28bc2b490d9002626e420d83270bba15a426e90f71c6a38cc26293ce8f97189451f985b144e004c4dc85a9004a388c50c87fd0f2638043e58a09083661cc52247cb8c4a004c9ea84da8f6b13742058409082610d473e8de88df3368c00944378c021ea426e85dd0c2e233c49188b10f6e1ed429e837d086d18963e58013804a18940098e23147d004e6a2801b00261be42e185cb0b4602444d88a188df3351400d8013106e1be431385a313f202446f848379a8a006c01086230c1a039c4da46f99a8a18943de92010c6a073437c89ff1362168c4d68a11106e55b44a3462592ae28fc3128d4494130eb44f4495792ae28242b3802509e9255e4ab8a271412159c205840f0ae227a45228a35075a0d3c2fd83cf07e221cc4918a6d31f226843ac92a6941300946e68a089bc3373cb804dcd92ae37346e7d81f10f537361b783531379365e49196b49b231784ae88fe30fb136260598f929b0b17ec1e790de9b030ec42f090de974f4eec4684a37875a28da536d1d3124646e46c098f8946f0d3c1f84a27804a28224fccd450b4628623ecc3b10fb127762e185cb0c69274e1ed95c90ae2546a4e0c08101f500e61ee803889830d64939440da166441c14d9002804b0af401242038bf61872084d5170c31033e08781da804b009410180cf147e255c4bd89d30bc2542405888110fe6473c4de405f876e5cca01cc3592829009608482030072017c0678a3f30b6255c01285f31b8613542fa8a190af6020c30c88d50fe61c842068409098226fe05480fc804b1f140678a3f0212080c0098021019600942fc82bb13b900961de8025002636540a198f4821304242f883bd004258ca4c4c3db2b9125b62bd951c82131f14084485f9e76093c12e914c8cc7362485041098be200e491281cd00be480410180cf0cc6006c01084d5057609d442f83bd039a0f8430798af2e0e) (q (ReplayFast.packedGroup 6 0x5af40cf421984320ccc4a9835313750cce10c8977041a140cb6085a7067e0ec41078213146229045158601079e179426e89c5133a0cd449b84c707160efc19989cf029207ccb9e8819103e15ac406892b142a550caa28a230f7a12e2263c3cf0f52140c1d881c504260834180810f03b6202c8e9892310d607d426387ba938b526449bc9ef068e26ea10cc9770432271449b820d0a065b041b483b114622904515899d0c02179419a968d02923a7c0aa89ee9d3f0da41078213257e356c4ec43358c02083c109820d0eb21d844f78339066a05241c581f306022064087978c938b140c1b4865f0cd252643b890c313de28c43b08a408433140c32f8669138a1dc41ae850309a60efc4e789770a06134c1df8011003e02c410c49c58a06008c00c89c502fe27bc5188a4112a61d84b884e9d939e578451149c5841e0d744e283389d371f0caeb4e998ad2437a74bc5fd215d3a561d8973f2e693a4e0a4853e9c3f182c2c1862e819f27bc4bb8a31215e475c2d680ce9c2b1efc5204dd38aee30ca6dfc87b1437232c1fb41f78e0a037c0fb49f38bfa41524f2c4d52c39278e2168522938b083c00c8023042605ecb01817e93371f0c4db4503a596195c00889c5116a16642178023028619a43ab801901222854281808312a5140e1068f0b1dce4b4c78c850313c522d60088019259602443e186650cbe195c334863709ae268c54f8a15133622d24f0c60d0032007c9c989d584020f9c07440cb8786032a4e2c5a7138a1ef431b89bb0022006496580930e4e083c10689c8938b1f0c4e249c9b1de3c1c856824f212d27164dd85a70c6e26be107820d214242d41288727220126ae39387a493531d84a5649a38cbe006426c924892df197c00c926e863b1d8418e4937879a0f3c4d148fb8ada36fa430c3cd07d9106620c90d921f214ec82d46c9a0ce1b2488f45378bc614da3fec169266119de1da97c489a700440118213041a0c0c1808753027d12e626986368863083c109876f06690f1606d80d912fd08660638f9e83930b6c925819710c101e60e4807904323a5c4d442199352083c00882110032083400f807b018e032c2f982191c3e1d1cc6a83c508621c9c9eb871b057e12e41f1871324a20ad210cc011003e031c06589a9041e006410696f3043224044e493d5069a2712218c1cd086101e603c89ba843307341ee83bd07fe1ff4906407980f2072403d8011003e032c1078019041a086484696f30126121626a9092843300441078019041a1214749407b841e08347cd8f9d049a3e7a03cc1c9041e083403d8f9b1f3a01e41288fa70e4e3e8a03cc35d041e072403d8f9d041a3e6c0088019061a26ac10c8363011e24dc767808300f226bc11c86d31f4d01ee4dd8011003e032c24e896f0032083418689d500f62784782407b841a083c845807b04ae425c38d87130f1e426484d909d0cee1a8436a823b11f61b8a4eac011003e031c4ea83c1042e27924f0c36312012756008801f018e0d8406585f3039a197c32b820f003219a4109820d07ea26ec15f83e313e6385470c824f1b1a06c4480496f86c20a5c15f4961879a60324a4c0db1fe507260e489ba92733fbc13e8ffe83933a540e4443187ba0ef490643c5841e004400c8213041a3a620e4c9391d2602c405a80a9041e08344a4835b06be0afc1f181c913aa0f14393872131de43f413e9096878b083c10683a99ba642a20e4c01104220064109820d012606c40db81c909aa4e5c1e28961042e10c470a83a8886355d4ac241c98cae0044334820d12de2784a8382170eae286c21881c921290f169cb83c49293004400c808f016a083c10689d5010a02044a1894909aa1b4cb1e49d5841e08347838f050e36634a49cce9b12fa3a4c74e893901022752748c3fb24192756107820d002200640478f071d221c4c78e87831e2e27543d88f1a9d3b0d6c1af89c513920f341d6956e9d37083c00880190426083474b8e99b1aa56ec0474e9786c6083c0088019041a023c49c80811e0e1c9c7874e9580220064106820f2de6024c74a8011003208341078485ade6024c126825b215a12148544e95a116095484b848521253a4e1078011003208343a398d50126121485d4e91841e08343928f06863b0b0c18e4e8f86825e0a746c34d07d93a2605a80b3161d3a1e7438efd20e2064c80e4e879d0e3bac0c690429d0f06240c38f3c9d0703eca8b861c9d03221c7a240c9802a002c0644e7f9b722374b604e7d8af6372a73dc2cb06b60c1273cc5e70166627a73bc3cb302d39d61e6967120a939ce1f392f49b0f361cadc4e718bfe10d42684e6f8bbe63aa736c1510ae20a12009c3e70025399e24a87f311361f7c07a84a7099a01dc208843309193996bd1881707ed398ea8b80fa9cc315c430d4e5f842e414a29bc1c70a6d39561de85ed28c639541fa4e5da3b25c3c4de4e5b8bee30ca72cc4ed02da158200ec01d002e29d272bc5711b793956c738df52bcd0a0e05882832a4939463df8a369c5f1efc71745098ad2137430c93590a1139361b481bc9c971494ab18520919b18344664e418e0a23f26cbcd9710e538fe8e991b88027183497a8013040138f61e68e37ad9a07ca718c5ed290938be1e795c294cb05445324e2d8656587a3d3c2db0f4d388e046808b004d38363b781692e313806339805704ae) (ReplayFast.packedGroup 6 0x42cc338825726ad477e88790ff0056438403e90f90c8e3c6c230902f0cea09748ef93572165477e88790ff0c8e3c6c12e802b21c2130c861902f21f20654230922b037629cc8edc46521dd01f634e8697216601f488344c38056438488790ff21f2191c78d8461205e097c261909f0d5e4f7c0e490b30d2e0c3488382b10495130e88790ff21f2191c78d825f00564384230902f1c8a3cbc85993af098500ae81790f90c8e3c6c88790ff08c200ac86191a384be4ebc39f402ba21e43fc34d902f21f2191c78d819508c200ac72291a3213e013ca16910b0ce213fc8da93e704ae418c85980711d5d468e0ca95b68c8f43e4323909f0df2438488790ff0d36468c33a902f23a2430c982910f21fe1a6c021934f27c6418a8e8c25b27bd1be6021846b0df1469692090b2a347010c88790ff089a115437c90e08c8f43e488790ff0c8e115487081af21dd191e32390e1035e11ac8d24647ab1a440c34991a3008608ac13b910f21fe1a6c32351a5ab1a010c349822d27d250ac46e85ef097e1d4cc3e51a3893a419c46e518788ca0c2a8b8c5172855450e92090e08c7f18fc24988f7121144562649106a21f1c9c87750d184be3c6a838d071213b120c87750719c5a419e23d90ee9c5b43e422690d320ce438434d80992166448c8838e2d2186096c84f958d2206542c47488e7245a49b443f934f205e0cb48314e2da246441c34d9071007e40bc43f888124da4d3c264906320060abc7165071a7ba4f8c0c281b120c64f9427e902e81331a6c1288255213e430c020958d01324f8c881910b20c613ec9a793e51116062c916902f006a0bd47d5828d27c1419e23890eea0af1a6c907937911ce40bc936832d269e418a169c76905a60cda829c00b249d410e26b92ba9bdb07fc0fe85bd1bd940ee216842f096212a428585d8a05b17642a486230b554076007800b02fd0c5608083150312055a7f1c7bf15713e06a9e92291cad3d1e3a9830f1cfd3d161d8887310ea474c40691b90316076a764c3ad1d913b1e1d68ec69d8b01747624a0986ba2822798c3d12cf527962f789e4985b1eb46164f2f80024fc20ecc5e503b136561dc8d94910f115c4434f2b8cde4c9a793c3452f793c6634b92049e0f17f4a2e4e1f8bd2387a3fec3630ff90cb601f832c8487160c1214e598c1e396200ec00f003913061ee84c08c2317a4308421f85c2087a1d1c39707451bc6378960c86f30de4b694ecb87a25a1211fc3e3047d3b261a097d89d8f0f249014ec584aa5692761d6212d9d28261f18a089d831a2cb134ebf841a55a275ec3ad2f2d3aee2ff968e9d730004a074eb7816a5452759c3d92c3127a61ae89e89d630f648ef4eaf8002504a755c5a1295d3aa6a1798509d4f00047934ea5867e443a751c3692ff93a861b197c087470e941d14e9f919e474c9864e9d85a61ce2437c12d018918561e6970080b30ebcb574003987a000c60a886f16e618540108e9c800721bc5b986150bba16b42d883cd187a5474bd180d9000620748e9948b0fbe21ccae5836f099a115cad9400390de2dcc8dc91d310e6185497483cd0bba16b42d8951d01b207c4ae5836f2d92000c22b805890df1854c3485e115ee30f474f886f18293a7e8e58bdf23c63a7615d8bec90df30f430a85dd185e61a42f08af7079e21bc1f99701075a2f7cafb8bfc90df30f42f08af730d218542ee8c2f137621cc43c887b12461fcc4658d790eb2187c2b3886f183e15ec2b78a7b2f1e30d2437c4d50da61074248848900ee01a407e80a92f3642c424c87fa8c2b185496c8c148c2b18543de85dd185e61a42f08af70b6a16bc2d985ad2bca0ef453d8c3d10de2dcc74e8bfd31ee58545f680a912a53a7674f8c350b0e139474e8c090ebe053c1a298e51036043c002976330ce307a74ec3db07ba0d843b782bd05762f7c5f683b31d3a58a274fc3db02a2572455487590ec230241ee8361057a0aec5ef8bed07663a7613480d70dfd21be1de89bb07c262bc8e5942f05760d8472e8bdf17fa2fb4604860f076609a461a870510dd36e6b6093eb1b71378e6f1861a9b7b0f34beb95fa9ae70d0416182e69483482c8594a31901a28ae46883f6944702cc4a949c781b637524b2c9650162271a4e6c3cf139928561da95b8939b1efcc4149c589de51c24cec50b250925be1fc8ff292a727cc06b9456926f3cbc1288f568eef0d8cbce44d38762179c0ed44c78ad20a12218c9c90f2a35fa10cc3fd216908462b78dbc819f08642c680cf0422086430589770a06134c1c583bf0eee131c4e789370f7a575c511843113de0d24af04937939e131c30598171d36288a3bbc21112a5084e0ba97f4819f084c06744c7879e2902067c33f12ee0ec4281835d13de0f241f685030422254c10c852d12ee0ec4439887523a620343bb85e90ea6184412180cf12de4a7c4ce4213867e140c1ae877f0ef227bc1e482110432182c4bb80110046575c2638e9d027e084a3bbca2b2e6a254a263c6650cbe195c33485e90c22387c26c8a9e842308642818369041a163c0c2860b0a5a25dc10887c30c6e18ccaeb89a30bb65cc426383bf052b1c8414a44c7ae620ec4107820d098e1ddc7cd8fa51f3a3e8403d802d28a51dde263973903b9131e05880b31399084e109820d267512e62e28d7286130c243c88300866b1e143bb83068667)))) (q (q (ReplayFast.packedGroup 6 0x63c125906280d712c425a809508f2107c20e802d216601dc015804d034e37fc00b80710382249409f402d812a01ac20f822f005600b46ff909e805b00b43f488ef04ae1a7404a844d27a101ae01687e911de095c04a844d00564194c8d910a805b015c12b8095089a00ac11c909f0cea00b4044818521de11e423290f921c2063c83181050496419488588e511ce1f548f4806b2e264c8a125c105009a107425a84b1124a488211cc22f00c200aa117c257012a113486186af213e08bc11c8fab051a4b0c87784b5286a50bc066422f8d3a0254226802b0fca1fa48f488ef26524ea4831910b020a419411791cb2ac108e6014844d27ee43bc23c90f8834f00ac0268e45034e097c12e90c31d5e427a0d3c1a72426441a0d3c1b521c21a6c04a844d00560134722824b21f208e48618eaf213e069c831818f269e49fc4b941a7841e00ac0268105034e0cac70b89f90992400a125c513012908e601581992b6e427c34993e92b2e3eac8818029324106d68ed8095805601349c6910b0ce2092c0da8239012a3c6c139909f005a506493188e9056252cc8818f19220e0bcc96390e100ea20ba179c46108b243e48708e0521dd0ac6139909f036a00ac9c6910b0496025478d802d2832498c474882912160b742788519135a118487c427380564e340da833f0d7a50ac28c87a0812b08e4015804d00ce09cc84f8693285608b4099809484e70ac487c8239036a092c015938d22160bcc015938d2216506401982731f550bce93188e911ca450a158c23926d200aa11cc02b271a442c0da867121660ac428c942b213e0bcc76286af20c63c6c0d2823885e700ac15885192856427c85981b504964e3488582f31e36116401690e12832269c4119063067747a499442f3a16600ac1588519036a06cc11c9063265220c493182f2847301342178657020a019411c802685e700ac15885192856427c02694b322061f44125821b081a3eaa158c1b5067e1af4015938d0f4106d601590c3036a018484f41b5836a430a11cc04d0fa24b2491041b585623c6c0da90b3047211648a142398496307a0dac2b11e3600b4125802b271a442c3388057047206140da90f908c24954a23423985623c6c02b802d049600ac9c6910b0ce21af417990f908c2511c11c88e9061a1e6c93183fd277e0872179c33b05623c6c015804d1c8a392428c87d1085e193c179845921c243bca13844885e700ac02685192966440c3e882b11e36015c34e824b1c8a392453990ef05e612d425484b1020e3eac816821b21c2208c343810520c50cee1588f1b049600ac00b833b21c201cc83184ab21f20bcc87744ab88c2063c53942f3809a146445f87d1027e0bcc25a84b103d10cee00b80570d3a00b4125802b271a442c338845914e643bc19d900300d6418c0c7868721f2208ca2288be8677132438c9106856300ac0d88096849700ac12590c300c2427c12e82511e361ae485940618d2637fa015d10f21fe018486184ab0056092e12f82550a2d00ae12590e109560ac4831833b00c2430c88790ff205e00ac885965d25e2145e78d86e7216500ae255824b21c20184861802b221e43fc817927d0a2e3c6ca1584590e7e209484f44ab8496438403090c30056443c87f902f089a11fc8d18f1a85630ac419dc02b221e43fc33a8671213e45c488542b180c2430c88790ff205e092c870802b2cba3c6c021833a84970184861802b221e43fc8178e4508ce092c84f8f2f285642cc28b910b25e209f6c8690628497092c03090c3221e43fc81786752496096c9ec424b80c2430c015910f21fe40bc722869b0d3a1a5c87090b3220e119c79788e323e6448c158909f20c614b478d824b249601540c38101061a5682030d10f21fe0184072c69b00fa4382030ce451c92018485980e5213e013c349828b1e5e3abc11590e100da0a1c80181f98d664452072c061216600ac0fc8f1b221e43fc12e80e483f3010c23f81b726c5039601580e50f22442a072c061216600ac88790ff205e529441187ff01ca09f4226845921c248ac99991f32a96418a072d02f294a498c474910f27a243fa030d10f21fe40bc030909f04a207e478d805701ca003400580491f5612ac88594a5104647a411b80f1052e03a480144ab8f2200aa072c061213e039401584ab22161a3c28b842f0a2711e487744aba21e43fc1288675205e499ca52440d896a43ba0fcc1f900550396030909f0056039413ec4c31e350396226910f21fe0944118802b00ae116487090ef01ca003400580492aa23eac13e882323d208dc14b80e9081909f6015902f294a086c8859565220503960158e451c92556488180e504ee09f47d58903096a193ca1b8a210956144c2a4844881cb5564881910f21fe09448178037046220b4411882723d223dc11b8719220e10347959187093a193c21640618056443c87f8e451c921a4c9f48fab01ca1134a15851309863c6c22c90e100c215246e180f12005130e226930a81cb00ac88790ff01ca095c26140e5809e1a4c1158e45045a3ae49f48fab285a442c015910f21fe40bc07284c39e3607e623f930a81cb19c402b80310d8a08e447388ef061a47a43f48237011203c414b8185030e400c83181f901c900ae88790ff205e391487c86471e36118401590e10986430c03e91df213e013ca168f2f2216) (q (ReplayFast.packedGroup 6 0x57820dad37703c504feb749137223a093c7a140e58b4618da067c24d2299032e8ae913704a2447203ec85f1e76446412b912e80f710c433140798c16163474d40238e2e0ad200fc0811dc9006621a8f22802300643e28019057a0aec332865f0cae083c0088669003e01f4b7e89bb00f2032c063802300f62594b17895e80f736bc0da83f900f5008e03c820f12fa25fc4ac80231305032e00c807d0cd2195c33282bb0cbe5bf44dd83bd078a083c1068ff11fde0394126896e80fb00641f081cf041e00444dd807d077a62bc90685cb12ae3864100824f27c6363203ec01905760af4008801f018e01e410789d91376273c4bb89ef004702c41198f9c8033008c00c8a3b00fa43c44d789ba80471ca4392820f041a58f44dd4019847222d42c682390196183400c8023003e27840bf807907ca3742065c0cb019e17b411c865f0022006401192cb0b1a1664048817b0892249494c813f045e265c4c58083049310d4786422f845e284c04180d91dc508be0a88bf8827f006432f84491266250c6f7894e819708e412480cb130e2504008801900464b2c2c6809113ea27f40bd80832e41032e124813f0bda08e430684cb0c1a17b40e686650cbe195c0088019004619a426b87271346136411789e101962a7c04889f5118a17642a3850d09dd092611c88b4827f08e44b489410022006401192cb116a02444fa8599010604fc3a189fa8473140ca7f80cf12d2195c008820d0f86169cb6092cb0c6e27ec21789f509ae1c9c4d189f72e62104c0598fc91f9611547e341f98bd207e2065c5ed0022007c1fa80cb252908be00880190046007c26b950283f31834aef859b0e5218c20dacdb11d2201ea0d7c0b11f59069e94285d881cb371c6e4920c8133183426b84ca812b0f2c6cb9700811313942c1856080fb38545024075a7d6012c293406b9aca56e45b2405387b60f4c692403ba666622201ac7c3290900be2c592e4805b083401382710e9a4ff4237402b8056434c88790ff005a1134228845f21c243bc78d802f248206bc520402fa21e43fc01590d3005a117c78d90ef08a2438401781af213d00be01790c3005a113401590d3221e43fc22890e10112117c78d806908b643e492090b3267240bc925882323d2502413e402fa21e43fc01590d3005a117c78d845b098643e2016d0ef0056434c01a910f21fe19cc02990e10d36486c01d8f1b00a6438401a802b21a600bc88790ff06421a6c016848d0ce6390c723992b2b3a178c36288e7092a49b421c84dd0bfe21ac46786190b4630e2029d10f21fe01f401590d3006a443c87f867326c200b423690f9221e43fc01a802b21a600ec78d802f093e442c029900300de01d404a8fab26a206140cc818f032a430c831902f00d60be4915810521664c8c9a98297061a03a40759271001a07ec2aa8143014a4b3204ac03b1e36443c87f942525661d7485940758056434c01a910f269243fa029c02d08da43e488790ff006a00ac869803b1e3600bc24f910b0ce601d4c9584f10fd600ec78d8035221e43fc01590d300a6220c81780f128663eac0c28199031e0114861930720c501d601a910f21fe00ac9bf90d280a323e4100403ba1de00d4016910f21fe00ac869848308e243e482b90e0806b00d4881803b00a23c6a01dc03b2166443c87f8e451c92097c12e90c3012a427a028c02d221e41c487f403ba21e43fc12b825100a23c6a01ac02d0056443c87f80352166095c01d4035805a00ac88790ff006a427c12e803b9e3642747164035805a00ec01590d3221e43fc3398e45006a484c88386971d5e011c2a58faa8077443c87f90c320e2434201ad10f21fe39147248015001601b4033807520063c6c870825f21860a2c01a828703f100d6145822704560ba43278651055a091413a8324805b00ac869910f21fe19cc7228e49005a3c6c0178c1f04be095c12e90c32166427c01d809522061afc474922d2b3a00d424e8fab008e0a345108eae812b1a3414795890452003400582f105d20924156865904ea0c9470b4089a21e43fc34e91a480d7015c02a90b32456418a01dd10f01ca43fa016c06b0076438401690f9221e43fc015905721a500b688790ff005a42cc01d90e12236427c34d8067267240bc98591d1218501ae88790ff00d6427c12d90c301124c2c87c4089805a42cc88790ff00d6427c12d90c30d7240bc01d90e10d3600ac869887f110249b49a78a6b20c501ae016911b216500ee8d2802d805a427c88790ff00760954861802b21a6449498590e1013243e201dc03b220600b4028d58d213d00ee016909f00764494870403b8056434c88790ff0d3a19cc36188e9245a00d47d588e723d2512c8359712805b443c87f8251007623a4016403ba21e43fc128802b21a600ec931882d0ce6087491695b12b3a1a7410480770802014488186df094619f426f82c70e621fdc07e40518e4243ba016c02b2b3e434a015c02d00563c6c8338094805700ac016d10f21fd00ae0158095089a00b485981b521c21a6c0359065221643bc23c90f900a2427c12e95b711ca06640c788e72186418c93680710656559c9384051805601ac04a90ef08f243e401690b3036a438434d844d0d26069c6ff943500e2430c278805120c501ae8778095089a00ac23c84b5096643e47d5910300d6427c12e882b030a) (ReplayFast.packedGroup 6 0x18043d4809109624b2c46288970a7a25ac2b5860503da1d74436c4d725551816965896b012210144ad890b2bce22dc06987df1d7514f644b85eb118a03d43008881012212c49658401080e140c9ce810f0c0a26342b5853d0a0e24d443688ae8c0b23140e38604912f231444b80f49217024425892cb080e100c4b5895b0ad63a4cc734897812210042028a2512f2519c28180a9133e129c0e38823112d231625885e3144a02442ed80f50c02101426b89792b8a472c15d899f13a2276c1ed80d90e0a09a4267489d92f2532c4f840f581ea28ca440c7c7012114f604884b10802101c201939d077a043ca2f8507115222c4411853d038e1d844c2475d92b624c40e3875c90bb02442588931127e046401c893c9047101c20287a90c0221aa258c4b114851d760a881468aff101c20188808963024425887c70afe1834281947b12e115fe3ae84b10afe1f1c96584070806242c4c6899312b650bc1de95e51302525449a89850ae6054c1ea831d10ba14fa3aec4b101ea25d4281890b133115fe07a86010c1225d42818998896303d404884b10bea1804a3f8a28896315fc048875d25561ea448584d70962263a2bfc0910c1a1d743d480f50f8e51fc2bf8a290bd618042588a1c8ebb02440e287a901ea4b2c44e8a29141e253446286010eba264cc7381491046051a3aec60107b61d74ae4489d8f8e51ec3068893933e0f6c471485f8f8615fa3f4c7a90c02051a07ac58d01e91cfe30587c90c53135c31a4605880e100c20287e901b2181c1bf873e8963179c4a040f581ea02460488a0681eb100496584b1093a03d442f87c721f64354a3c851b0856440402184611e3903d630587bd13661ef4258849d2596100420286052bce578c06994790c52224c05984a7113a1fdc40a80f52e4e247c4aa48938802100c4b589711262020c2bc88928c0b12743148a430f5218144a0890b12b525062008407080a071405987d48963182c25887bd0c6617ac5124933862e4baa48fc08312d6045450744b18f8e182c965840121f6435431994790c6e12c421487d1143a1a3c81884ff2219242e1ed87e88fff17b4a7c462992f2179c5124147880e100c3ff40898c16022204cc2f9004e109c29140918c5228942f580990122163404885670b4e051a3f3c04923d50246048891f0f861f9c26b86368fcf18a49658a0b1296287c3f385e9143a15ac48547e78c521f0c2bf87e7131d247e314860b123d024604886290c1a247e74d8a24812318a496580912086282a048c1850c524b2c04187e7131e135c74d80910c1615cc4cc40918802100c0484895906e1762436c89510d902467b0917f012245a2485c4010806436486588f98886493c327800b085923962168610918b23142bc8573145123164a6856b12a118a631488c5079e238e3f4899e918b26943f3c3cd0fd1004e1e191c901720fd405f80128c531f9c3e189b70c5225e245ac42b0852002c9ff48939e22432c04890d891074b8c2af876b06151fa606c87e88fcf1f9c52148818d0e50e2436c401080660720a3c9551466051c4cf482fa80e141a3f3c5990b1a169c3d48567093a4b2c200840708061014417885f12aa28b43f38a3313a2020c2f186012392118ca1b88911c4221aa42fd2cb142d20be05a92cb12aa285c0418401080603f423188930fe1024602180690121051e3018709028e6262416d053085520ae1d8834f26aa4fca3f3c979145a255420084070bca04543f39734904f043c08b95b513cd2096165963e9047179451647ff8d0e22cc29f47fb8bd602623f5c60d0bda18d2314c401080a5ae42f386288fd3100c2028607249a07d23f2c403080a13323ead41f094d150e20384030ec2150a3aec81b0fba1c223a1c49905f11cfea35886c8e63085c1304709880e100c0a8853e8de7183ca5146ef81020d440d146e787724a3236fc09f00062f9432b8c168d9b112410246c58cae2a2a361c08103421ae6b8180fc8d671acc8be8453232d1ace22f845922cd1abe32b85b106511a6e323868da4522852345c3d129991a1e202840710d119f620e859f0bde04b4a80828f272a13a427382f30176145c36684908ce71b4c26a84908cd712540fa8819103a22643f987df094e03d422984cc8cd342dc85f845121711996306865f890e0802259c4b30d15195e1ec8e408c8f177c1014631875e27322e8c5e71241173e299852f20dd172e04f8ce68b170f0c0f4457f8b4e17422a5c54b0afe293408c8abc8aff044c08b8b468a972c7c54d811519c9151e17085468a931cb49e24547a51e0872008c0111be9145e0088e22802700440094513802237a2286c0111cb9140e0088e5489bf00442bf44cb80222ada261c0112f6112ae0088a6c8947004451a449f802228ba243c011144d120e0088a1888e30044508446f80221bba236c0111411119600889fe889300444fc4439802227a2218c0111379103600889b8847f004411f43fd80221c221fcc01113690f160088e28864300444d842f98022247a179c0110de50bc600887fa858f004433540278022009a02ec05d2625013e027942c856304cc2cf828f93ca173cbb1428b83c607941c582878b7a080213ec4d90c6d09d61d689cc84e7445c139914b049e3dca139c25d04a23cda125c4870c6d08e685791d5236d08be1d68dbc841f085c804420d869a))) (q (ReplayFast.packedGroup 6 0x2442f08407080a54dc515457f8ea6366a2a1ca43028e150c048857f102a549415e89d08aff02440a385e1038a101c20287a90bf616ea282c79d0da23a7416344cb893e1e74368979f058d12c63b58767058d11de1f0835f2a5e0584a2f81b9071a0aec031897b2b7503161e596c4812302440628a3c88cf035c239443187c2183c32589c288035fa405d843d090615fa07ac34f12c100460f0813701ea0044218806f0de50816307832104090ca63a99644818b25e40628401148628b42ee85770ad225545198329079e0f6c371432986521efc50395e311c50ca62fd87a9080e101419489db08ee21a40e3846688ef22843f280d301b254b44cf4467923a267a21ec0bb0182009a200ca43018a224c21e8a330ae215bc4aa8a172a0e02a4af28a070f7e17ec2008375144a177c30e8de5243910f62b380a1142e15ec4aa840383ce0e2ca94437589aa19f2052c09d03765acc01e80268143183ca1784e50be2073405294c107ea148c0f2874f07160e4c2118da30402028419040a58c1e1394092813701ea02941908027087a1bca07ac60f09ca17c40e681ff23b237c4190839b2695031607a8a3312f2031452181470bf61ea444984010806183c1f084cb08d6270c100810f145a004425892271c4238cc2338e26818b1afc52181470bf61ea44bc8a0712aa1efc0628a250bbe11dc2828375133e279c19f8349104a27c2062c3cf0f7e17ec3438a2d018a04e44f38dcf1ca103160628de113a11c264ae88da8d0f17cc41386868d7f051c35f897901ea28cc3848a072bc64e7415d899f0be60af44ed8a251e0e2742384c6bf140e25e4096810f01ea290c0a38a330bf61ea4af18a2d133e071c25846e3933e578c50346bf9486051c3df85fb0f5225e407a8a330d7e1b8c51685dd08ee0dd44cf833f20191b8e2c49689292650bc921902921f64b0c4f390950f160b6c85e46bf8f7e17ec087812d145a1a1e20084070bba23b461944cb8c1e100420189c307c263d404e820109960124865854f218d119e23387d08c970044100464582c616540958e4c8a1b13b40b6812327350dfe2fc84cc81eb25e407a837f0a1919061b5853d8b521952286c0910802101c5128a3d0bee177c286810f025a28b4c6085068a1b024451e85df0bee1004202850d0c32234444c84a7016a27441e181e28a1b024451e85df0bee1004202853c86ff03d428681ed06fe579450383cd11c514361bf95e5028e267c50381e72fd2541c1c680bb2d22120c26f8a430a1a1abc4ed4463825a079cbf4864086ff051c2fb837f133e28b49ea85dd2396279c4e883b308c627c43228a070792143486f4645afd217742f98401080e100c202939d244a043c05d8507090622a4894891501a61332231c5dd08061014a9780d308c50dfe0a38a2d0bba071c2fb864506fe1864324d6ab119d19162ee85f7080e101443488d10c3101661e680588c83541c1c680bb2d22120c013838b0b4215feb5981fc89bf0f9c22481fc8963100420384050bba20ba07ac0f512a911de2038405038e4f3a1bec3bd298d03d607a897886eb101c202861b06fa233c1bb837510d503d60a3847701ea137c5038a2d0a1a12c45218565879e373c51b4505875a0d3c1bec407080a378c1be837f279d137e0a481510802100c4cf83e103fa08042de939d145a137c03790c70a32436223bc0f50a0a15944bc87bd148628b444e942f08ee279a2b2c5050a87051c503850d8f7e290a282c1470806101c2fb853f0fba234c30f44b1a85e279a23ec2f1265511de30083d50ec2054c2a18345058652c2239c2690d1511ae1de83e10a1911a624395ae81eb03d40a3c091147903d652180f5028e13c429684b0828f177430087a909e214b43258401080e1914320864908061014411857f028e22a42838505022e06240c393cf0f621d04484890711ee23a4371847308ee113435f847d08ce11ac2348f6888fb15947aa847d1ead159623f8481231111de04884030b5611dc8c58f55008652ca23bc4771eda3dac98d800b296511de034987f0ac911ce0488401080611cc2d5917722c23d24034931a88e7100432286410806113435f847322c23d2423b917288e710042018473229e1e648b1447388ea11cc7a544b1812210042018e331c4e12c471040f581ea290a302c3e1050e4e7207ac5dd0c02100420280f50a7b02a46f384a681eb03d42ee86010802101c2018619119e234446d88b1104622ac43e853f06fa0dd42838189140e1efc1f840f58bba180407a86190bba180420084070806233c46888b11156606c29f85070a0a1d840a4810f022e1cec14589671b36258a07ac0f5133d12c623385aa88c7186444f84cc863f08cc18f40f58122101c20281c70c06054438488bb0fba20840f9837f1186177451e4091948602442588401080e1ea407a86010a7a07142f288231152118c302856b0fd215fc283850502921d8408781190e76639c4c28d9b1301181630087a90d0e22cc04884b125962634c7381490fd2150c2b689ed29322512231c0f50c021ea4258853d0bca071434388191046202c440809125960f6cae48463128a57ecbca89ed2992277a231c53d07b603d430087a9096217940e286871032572441188a9112207540488401080e100c2b584630fd215fc2838077029205543ac810f10ba0dac0dc453d81ea) (q (ReplayFast.packedGroup 6 0x53fc67e97a323a621cc4a795d48803224c645837901221d045af853510be331c2ed96d51ce50de64498d6d08020de415d889086f3100415d8401012235b44498c8b198e35bc3d483d9048e2f1c0e38f0701ae27cc6ae8819103a4f542f99227109a33f49ce97e1023a0b0c21e83791a3d238e3e294e6880335b44498c8b012234ec6b787bf079e5c0443991d311c61004b0d8bc688031efc1e7970110f6232c3238d5d10ea2034a928b5f07ce18c42ee84011acd238e69d8d6f0f7e478c6634893857a25340488d3b11c635bc29a8bc72c52206440e880d0fe625545af96b91aba135c37b85a71d36224ca5a49559126472229acd6f0c1a169c3e18e9b136e35745af96b90a6a202a4a8c3b503b9253615e82b9129a34ea4a7c34d186925366638d6d11ee35ba4a5c065030524fe02181c2918f08ccb7348af8826129a098c131037922a626f85c7023a4e62411c3c3301110062d081e7025a541c1c6969108010de61ee835f02ca0de2123c36b048d1f5e3eb88c6902f0fdc40b97508feb091432d864f0eae5d022dcc5b925f518be30e913f2262235412f96d08b2f41541ddd3172a490dc62de9630856f0adc05a80b316110ade63d80b1169d02463988ad1056e0eec2cb8d3b09ae35bc1e78371178e18bc3de80d92c3620743f9809101ca353a317cd6f079e5ab4b8088ae86e3165c69d873115a20eec15b84d70bd618341f388230f7a1fac3178b5f0ace168c2cc88a90fea353c6b3880f0106024408a800501a60dc40ce48238e622b4415b85971a76208c6b783cf07e621d440688a98c1a135c3e186f30fd6359cb9a8b5e90470ec41d78b5f2396322a2cbc2bb0777331c568873107760f2c4118bc701ae165c6b79629103a474c3f9884d10e6356c59880910eb20dcc6a783ed0b461b4c19f87a29047331c1dd82b715a21cc4306859709ae575c3f58b5f01b61fd404885a31a9d1fd63f7880d2e6a1bcc6b345978f861cc21ddccc71a760eec5e38d6f2e920af464543bb8e621b8c15bcd5d056e2f1c1dd8cc71ade22cc05a88ae87770adc5e383bb1ab90ade56882b71a7635742cb8b5f07625ae440688751ade0f3c4544597927e0f9c398860d15a20adc69d87f50f7a357400989b71ce6080464588230ace034c0a480b519fa03e41a787f1000a619c0cf8d4f022e165c6b3493f856e34ec6ae8cc7127e2d7cb5c80b32fa124fe6638ad10fea1ef46ae87310fd635bc26c8d4f01b65d6cadf8090856f357415b8bc70776248615d8cc69167036413143bb9ade58a440e87df2eb50ade6ae87310a06579c5af80d30bce0eec15b892119150eee6ae87310a062d7c2f380b32bce034c3fa8ad10776322c1db8d7b010230d21ddc73131ce579c1f087bd077622cc1ff47f5927e34ec3fa8bc71ade2b4461a835301b20a923fac93f1a7635743fa8b5f2d8a0f3c6b747f58e622b446ae893f1a76252c66380131ce6322c41180d3016a33f41a787f49297228c6b7493f927e35bc15d8bc70042331a49fcad10e62140c49f8b5e928b025c78f494381b219aa009c5ed0025024604180fa8013024400448c78122231a46fc09111bd1936048864c8faf02443eb47cf81221f3a4a0c3c3105d05ee9b6817a8593168c164493f8c1a1f1c6ca947b028240c4089811519e924f604180fc926b025c7884263a8ae098a498c4890d6a4bb248fd4370fa24a52485c3c1105d19ce20e859d0ce51cc63988d6c921354441e082cb06ba52dcbb0801d0946241e22496c691db15ecc33473191da1cc469d8ad11ade23dc66388af079e1efc2fd97010c6221cc43c887b0b62176c2ee85df122a1fcc4658d671aba187c2b3857b1a9e1354369841d25da12242488433087e01dc26680fd01a602a4b6382f1272923de3df86ae91db1cc469d8b5f118a35ba471c2b9198d23162f088c387622732398c7311ad922de16194a091475d6c45196b4913b5bb4a504731857635bc3988cc70d5e1ef46ca889d19f922ce6638ad106c2347cc0294e32e0a30d244ec2bd19160ecc663826907b217ec3d488910e0a036c1de84cf292a16e468f949718691cc63988d6c91030d24abb4731978e220444e8d6f0e6222be15c8c8a8e6334ec3df83cd0bfa2b441d787b92e02347c439887510f221ec8e98923101a20f4465873304c635e4a6f95251ba6052406987590df62d7c6b39211285e30d41188cfd01020d4c39848a987da0d4c61a489d978e34ec6638d6f0f7e0082440c8811ad9225ebe7952491030aec440489381525cea448cb5f198e271c645488195a22f1c44082bd1126332461b8c8d13e6035c7838081103a22446af4893857a2f1c4408cc7186a322cb1480d71e0e020440e8d5d11231fccae7922691032b4415e8bc716be331c61a8c8b0bc2035c04080b1076e35ea3f0c0d70fc121aea718e1700e244a232ec3bd0cb9217601c9897098120be2f6946307ea011433248278f8651ea411c3c128c617b4ada81350cca58c476193928ccb0f94332809d25e92056382948e8fd3037c7f247e58bf61d9e24a938101be1c148f0475d86d25a523a0c5ed10bd1bce2cc8e9a8dc717ac26b95c48d7f1c144f54687879a612c9c04075844e51cc03a467d8bbe1872092c1252ec5192e3e394948b7713ac16340918122290a2a1c68f0851101e3ac8654880b1dbc01c41478ea65d5a048c1470a86) (ReplayFast.packedGroup 6 0xcec6a185bb0bf61874467892311e63a844d388fd0f6e1bec3ac86f125c6158c3d1879b09d649044fd806908823afc03e86af17c923ce39482de86770ae40b186f7093a27c439485bb1d420cea2ddc6d10d96637438892e30de216ea19dc2770e325adc4bf85750c3e46b484291ab235e452446d8f2b10fa23cc19d836e89db0b7c10184ed1566152e39490fa89db54c40a096610e5243ec818854b07ee15ec2ba88db149e2aac5668a9d10fa0d043ec42df840613b44b08595028243c481387890f2e43b485d82df19ba2c7408a8a9892c313b46a18961130527be2ba8d36930713b4a94898292c30f9c4b0498395664392276c20309da16540a090f12a62409c3c4879721da42ec16f86b32a62260a276c20313de54b448e888309da034c10189f102c658240a2897f0aea187c46d887d2bfa06fc03b89b092ff25fc6b549f1acc227c46a949ef8282439481389ef0a95220e0b1860f110527f6217862093cf279c3578ca693f7492492d865b0c9e1dac4fcc7570f3527d669a8ce3142a2d0a4f8c9cd04ea0ec458f489d9766256465840c5b06a031444e89cb8bf627c244ecd3519c62d0c6878cb1182e2854161834311390316c1a8971315227d44fc89cb1cf203141a68bee939732fc68d89cb185127e667980c5193527d658d8b2915f22cd44e5c2331d9123b6c1a84e50b0e55044fa89cb0bf634ac4d3861d119e234c49180050f6e1d64bfa814911da2ae473e8ce091db2c745958a4b068a23b24e5cd2d1576338c5a1857b139527d6c54983513ea17ec30e88db10fa230c5298e51164d27d6c5489e70d6627d41f889f787622d924fac87510f62034465861f0af62b1c5528a1514a927c630e89a72b8127be2ba857b159527b64f689ef08a236724f7d0db08be3c324f6d0c7219a116478549e9875a5e541a0979293cf34b465b8d49018a2d2a4f0c9a70f6d19a66d080430cd1263e4c780bd004d277e89e831122a9276e06f950c93b3053c71e47fd9c1a49043fe482586ba20924e7c9cf292527462df9400939f52acb4449bd85960cf24c7c98f004d26ee15c80ea93730f3c72849b589320bc24d9c0db196126c6731861e935f0004b7748039ec6200c6f9915e935b0f3c4d3c3d9193926969b3839d308213d2359c6b315620d045524981b1522b5c51b8980934715ec2bb8d4c8d9b0f9c36646b386920d3c66c46798d6619e24cfc64f0ead26661b6879e8daf1b5c378499789ca127c2588993884a633a4c7c74d270d26362b397f4931757b45fe49618d5e32ba00dc16900351f2e1d687ca82bb059c0ae486581722192496c5dd12c1080e10191cb125a350cc7489878bbe35924c2c4330ac524b64c38203239624b44c2942f07b663a42ef8ac519e25f3451b4985925a080c8e58984930f080c4c3898b0786079c10185fd2396617430e88cf23a627cc15c8cb09317080c4968987a3960f0c0f38985b04263a2496c92d040519262fe86490c3924b61ed91cb2c36474c46786471a65080e4968203179e0ae43578b94902b15dc87d4203902a080c00895312396608456b8d2507ee25de1a4987084072054008953104065c344c191cb12ed080e101881493072a8c67c85fb1ba6236c43e8981a36e335a4bfc6af1985080e8e580113042080c46d887d02da54c44bf86af236e328a4bfc6af152525dec10827492bf0d3c2bb8de2902b350c40a91cb12ee5c3415c895e92ef20544bb497d80c607fa4bbc16d23960044c10895f0d8a25dc4bcc657195525de8e589790aee25cc4bb49798cae32a24b9c59112e643ea4bbc6131d52136c86484130cae329a4b9c5910e5243920b6c60f07ce4764100816d0891205600895310c1e472cc10897311a6001455c8d371a6634342bb8117068a0f540cf8149040207fc1f380d3102a32ba4b9c5fb0c8e186c69785771569164e2c996b092c3177c6ac492da396259c4968bb1177e177c5e789cd075a2e72496c9670786079c8e595312a52077ca96809d078e2584069875912e625dc6818d79125624b4465887d0c8e573466949778eb20eb41a683f110e6248c6bc8975999e3cc46924973b10e30f44b8cd79143624aa4b7c2332ef925ae27285ef1d5505760ae802692d3057408e81bc92cf5c3409593fb29ba02e4013816712cb16547264011878617c42c3858b00220fd24b1c0b9014e17042c548c7995e231c686409d8b2a208ca9681632e323964971806f0b7e009c04e858a92c3350c8e5952d2a62034c4b08d071952303c119895c92c3228c657495f99b6228c64a495d8e0a4774b5a495b876a5b0a4acc5fd0fc71f8c4f94143802e002c0a1495793e6035ca2a47cd8f9a1bba4aacfd91faa1ec47eb494f816a22ca279c34f022613ca375c6eb2c5125361e696c8924359bc4f2828f31261d0a449c57721bd224639090f085b321041d683cb04d20b64bf04865817e009a39bc0db076a361a004c8010011049627481248a6b1cdc08584ee88030d74a0142b7810209ae1a881a083bf0f9c13583c31046014426f844909065c948ec405182b2047402840919126322c2008091178e2484ba48d6e81230de420087c90122224c645850307c2526437195df16be539468f82b71ace33f40ef82c3101624841db81c504d20f4443287a91add10061bc88931916024469d8401178e35bc29a8b5f016222ca29ac3cd1916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2584369879b0eb20ae44e5897282370ae41019661000e1614061811b0b2a164436284ed1325046e025800704061614b30861306760fa41b482ed0236209405e8759096253c436f86f106ee45648a482550e2646aa1bbd66106ee1b4c26a862e87d32054362433b9956195c69c411b8b0a080c19d8d42818703ac4be9004800f0ae4003804b018604cc2c48585077e080c309896b0ea63a8c1b4875d306a39fc73d965730fa0e74369875908de12c4a7886df0db61c5427540c38c26012c003811b0186080cb30859506d216141f486d309aa1b7c3bb96b70eaa1d6427547558b2a4fec05e96b101d6263a317d66109d7272c65889b31a1e17e4119862e87d3046c101804b2cc2001c2ca858513261ff41bb83e9017a24d21f4c61f119e248c30987590dbe02141f485fb13c10fa64d989b086ef264c2ba897930f1046e1019661000e16542c2833b113a046c3698972867759842fd861d119e234440688990cae0dda08dc00702c6012c41285850b2a0da4101861312fe136c4f389ef22d241ec4c196b713bd001e02583e90c26161419d84e5077e1d4c2c380c5028e4d04c6788e10eaa03ac41b8127131e1b7c04b800702350cee2c283e9040660d430985870d8a0cec26d89e70af6439219dc58500960fa410198350d8a161c30986d312e60cec36f84eb01021ca478749739a6a61244d985f907ee399c46a46c58d8a2aea49ac0eb12fa3fea1bbccab16220ddc65443e98c261614025897307d2164436984d521ce2604a9884eb2d6e1b7c787825721510fa64b986f7093a080c02596610c26161413b8ab3132624d43cb879307d21b7cb7892d5010a1114a158db29327329c32b8d2c926b439487a87150e4643dc87986971e5619bc47a88e92a161b04042893492e7080c2c2899312e662b4b308d370aee1b124c9c2030c2616140258ab312fe136c4f390e521921e4c873845f012e3c3a4c0c0eb1301260e6848d07082634124c0cff912fb036406d8b8c860b0b2c3b783e306ba006ca0a83051e5a4882292c5bf2bf10fa62ca8591012d0bb63a886d10f49001e165876f06ba05dc1818563000e4cc208dc4e507d25adc2928d7f05da046c3bd96f082375c7403985cd24ee1b2c08d45258ea61e544e482f51d72171429244eb8c1e13ac0b9897c89d70efc0478901300600fc4d24441a1e6432c34090d8817b4b8c27581630ac6274437b8369017a1e7c3d187510da61b2c92d82c700161bc421787110c4102f60b185632a1e274497186f727f6030c05e84d52d6212fc4c0898e817b13ac37b93fb1306193c220842f131e03a405e96a293070da4185898301a20e5411140c3877e0884061812f1349260e37b82c724921bc4005871513f9260605e80e892ff10a43478ec08eab1d544c9407389ca157403992fc92c3184c26d90f0818b183c0e785870ea613949a085ef319e238441b85110dae03122c2c2b90b0923f62f083f691870f3c1e48baa8b0b16144618dfd076223f47058b9491fb230c2f08dbe8b0b230c2f083f711aa1fcc46d887d11a220348dd88fd07ce183c1d885e1009620942c291d901a60fcc1b789cd01f60f240c98ab091fb230c2f083f711b621f41d8804b104a62a41f948c384060ae45b286af163116161f393fb06d216540b180d10892034c09781bf00ee03ea27cc2cb0ede0f8c1ae969c899b17e424a84cc872f037cc13404b8096080c1cb84f911fa16145a085e107ee23444068a153166043cbb28bad1cca34d22c2c04b11fa161427284f9072e080c2fc88c30bc20fdc46788d11246203450a98b32a7a043cbb28ab525c61d64aa08d07297e27d247ec39709f2230c2f083f711a22034bca8d369187080c1cb8b4089f30e5c67043778bc207142fc95b901661254b93837709f2487229cc6f70c1e073c2c884e52c9610742f786d72a26127a1cbc04b0b22080c47e8539118617846fe83f711a2236c406887d2d7246ecbca953d0f96043c4b0976514c20e5c5d1496194c60e5c5d248c38bf20eb45708e75118514e647e804b040614e42f0859107ee234446d880d10fa5ae48dd87cb021e258427297652a8234624b0c5e107ee2344406827505bd176e1e486768a73012c10189610bb6183c0e785912cc260d427297570dae16ec29c849e92c3080c47e827516c923f610188fd164e37f45ce48fd91fa17841fb88d1101a46ec08796b9119e248c307804b0b22080c4b0816312fe139497f97630eb235e4679497f8bc20fdc468880d0762273416f49618bc20fdc46d887d076254c466b948d154523f61018b2691e713942c3954091db1b5c03e439786c65642025c20300960e5c6a1833b86761ede2f08b40872f0e5c3db85e10d5e230e15c8b188f6f63a4461827515b50e5e5e798e90bc22d9219dce651761031624c832100fb161c2dd97f48097080c03e84e50c1e073c2c395410096220c97180d10eb20f9c19d80c4809701f415c804a867717bc36b85ba8097080c2c384e50c1e073c41b88ed0bde1bdc36b85d90932588c1c583970b765fd4190842701860cec291804b052916ee2c3876b132d0cee21380c309790b7e6818d6b2f2a2d9203ec2df0406598403e833b1a56350c15c85950e521b14276c083012e3c7219dc2b90ace187c46d887d2a621654b308981139a09d41d88b2680fb080cb30861305be136c27681630572) (ReplayFast.packedGroup 6 0x2548b5861d119e248cb5a8bb28e8f177c4ac40a19a66350c5a08d3718da17ec05047158bbe177456140a18bbe1d1a04ac7cd012a1efc66787cd012a1efc1e58d6515ae177c2fc800719260ebc38a8b651056340c1a783ed10f6232c30c85670af615dc6a980a11ad520ae3df83cb05aa22741a487552c82575238ad5e11056231a04ac7cd0e2a32f40038c7f012a359238ac7cd000e1c5454985df0bf2187446d887d199e23841e78e51104a3262470cc4519460ebca4648c78692227668188251a49205630c95170ea91c561e585df0bf21afc30e88d511b61fcc43e8815146e222c62b88250e29222e1e59700902b1d5454347cd9a66001c6578d430ebb5f8c6364755816a5cea3a3c0b71aed1cde3df8ad68e6b35d4b5a4715950e46dc631421b9f4643a487590e72126251c10d46f18efe1e5c2b146df88be380236dd2dd1399195ea7186568daf1ddcb7546cf933e1e7232bd7472e52195a21dc43b0d9e1dac35d44218842122a362c26d31561cf21d4c3a91e1d1ace3338f768cd716f49814657ae8e5aec102462f808600fc291458580ca01a4a51453981b2036c5cb44fb89621582067c489019e123a276c74709da0954b7244eda12e093485640cf80866272065c0cb019e095412d911889d7036c75840cf819e44ba258d41b0ab912860c68ee6830306047738f09032e3c42237c74f13c50e26064966a86ef177c56242df857a001a150c5770af6352a136c5fd1bad077697b8c0a82ef1cd4bcc411b847a05dc99840a7804e219405340bd8bbe32f2057c26d12c500463828736800f02bc003801105be077405e8587028e25ac695809706ee3f8a05ec0af05be17ec0088d370bba02f45d897a323a6233c30c85751a56135415c8980817b001c16f80af0022077469b846f1682046c55c85950c26209415c80bd0eb2231c487411b8bba17ec08d857706e6186446782b910922cc465741dd815e001c16f87a900221bdc3098ce10542472c5a081c50bc20ed42758ab909da2ec41ed80d92f4612c440c881f0ffa203468698b303ba0b0c08780a90712099c25044ed8bde13940e7860f02c623b2275c5e10bf6372c9f9857b101634ac8e984d52f4614e45d842a1800e02bc67082df0bf600443de86131a6e11bc5a083e92f2a0ed4695880b02361b4cb3f884915723a8415c86fb121e3434657823301b60a82250c9bb0b0e139491d842726821d3c9c3815d037606f43c784a1271e58ec48744b189aa1b4cb37841d2afa3fe2237d1cb00210fa62f085751bf5004605780111a660b7c5d887e5057232ba008c0af1a66004416f8b4105720cce0598caf2eb6229c3fb973a85bf02bc6a14011815e001c008876d0572259cc1082df0bf63f8c69b8d33195e15dc38e42dfb042184c69c8abb136617e42bb861911aa1fcc4e0890e80230044c10860f015e350c60a85fb1a6e33840628ab903be02748f68759118d031608b85770f9a1862057c0070f7e17e41998b650bc20ec40578bcf2d4e20648e9880d119e076c30c810f0ace0ae46678c3d111e012c3f08077067e070c56b40af800e1ef43df80af0666031416f8587028e25ac6a9809715ae0dde2bd976e85bf001c3df87bd015e0ccc06282b9199e036c41298a91a4a2d941d885f91ad6046c56b8595017a30f43ac834712ea581208dc5e11bb503165b283b10bc217e437b8d0305be03145e783cd2d4e20648e9880d10e60774a9e80a915ae59bc3fe811a818b161c2f784e51a06073c30786d700fa16ec0b180c5243e2b5a16fcd0316ca0ec42f08d6b05be203443a88d10c3215d42bb8d5315ae1b4c75082b9187a62a47464333a39602be00387bf0f7a35942ef80af179e17f41e683331a060efcb5380d9103220748e9880d0fbe233cb5c949d0c322d9437d85670eda0ddc6b580a90aee15d456b8d5306d204ac36982ed03d61e8c25885c108de5802199c0070f7e02bc5e783cd1aca0eb419996c316c90cce00387bf015e2f3c1e685fd1aca177c1e196a7103a474c46786190ace0ccc6b585f12be20dde06c866b1aa60cee3698e668667177c2fe96a723a6233c30c80d9103a1f7c266843310e60eb41e687bf0aee2b5c706811b82363492101c57b0e79012e1e6804a815f001c3df8d65015e080c5b296b9016620443f9973b05cf0ae466742038bf2177c3df86130eda0ae44b38d6b199e2b5c2bb861911aa1fcc061d61101024b6a057c0070f7e17e46b285df0f7a340c1d680af16ca01ac0598811101a226c43a88d1243a18642b380c31ad61394aa08d250792046e1a083ec818b340c27295411a4a0b0c4428ad70d662664089873b05cd030e2bb84fb08262b5c7478d531a4a1b4c75040af800e1efc68183ad0bf235942ef827701860f1c1f283e71a4a333c06283410586036c3ac83ed013a21cc43a887910f62b5c48a88530fe6232c266973b2c22186499080af0102065444582e31ae6498c92c40c3800e1efc6818d6501861d643b782b9018b3494161834107920eb42fc85df199e036c1f68ebd10e621e443d891510ae25d43f988cb099a6094b9d96110c3202bcab840c38bf2004400387bf1a06027456b834f0c1e177c6b58577022e186446980050665012eb0389f2800f001c2c280c30406046c062804a8407001c2c2820301870ae406142038406001c025811b306a16143a98587104a)) (q (ReplayFast.packedGroup 6 0xc408485f90c32159c2bb890f0e161fcc43c8d431ad60d4c27297a72a823492084c613014323543f9870b121d00c61f7897d05be1b6c05a861312c2177c3df85fb01422d04084890f1a561c2c2c887ef0fe6214c44c88d5243a186420885771a6e13942f895ad2a8254d42908ce11a1a043c39d83b3006102864be83ef0f7e17ec00382df0db602d430989610c1e0f9c2ef81d52a860334050881123b23e8c2c380d30676136a36dc99f19250fbe4d183ef0bbe264c4d783af0bf218c436d8ab0935f0b7c1f78a8493270fbc4be8ab88db70f2480043ef935e0b7c4b086db1362264c1d783ee9327264c4d8c9af0bbe18c44d7896105be1b6c32388db10fa0b7c8db8c608db7177cba380d30db60fdc46a87f32c1e324a36dc5df104a1b6a4d7c007057626bc6a182bb0bbe17ec30e88d5016a1fcc8e78c14935f0aec16f8c6c934754c44b043ef8bf219f469288db07920d241f7496192c2268c53349a79fc62aea4d1c96113460b7c54380b512fa253455d49a3934625844be8fe2934b0ebc73749a392c225f416f85df0bfa187455c88db10fa18545424961934625844be8196934725f44b089a3134a184c487870b0fe621e46a183cd06a657524d2c94f13470b7c64982df133f1efc6364997818a2f824c0ccd71812031468e497d8576001a4b0c5df07ee258416f800711b621f415d8bcf170e2ec44b1c3cf2e0125862fe867d05be001c46788db23a621f415d97a3192618546a147d98e163052362c3af1925065e5d887bf179d06461d881970fb2551c40581911c7d065e8dd83b10fb2065caa34203a7e6550c62a4011a45207ca003c011197a004466782df0022001c4b0820312c62e52101c01112fa328c1ea82df188a02d42fd8a930bbe1d7c0a7881d04061b1465a85670da60364733497d80220b7c62280b52a6222cc5ca496185be31145498b192a8620443f9870b17d9004600885ad000e0ddcc1a8981305e1f8400148158bf22052008c2df0022001c4b08ac7132e2f044be896316a9265e2fe87e118512586003801112c20b7c4cb8963179d265e008897d16c9264e16f8c9292fb271c16f80111925258600882df1e0e324a3b3cf07161d1c0eaa18c92835f16444be401185be00441ec81af0f521ef40038ac518fe09a43818d190ece2efc1f0896119e20d9cc578c270cae03345a9834b046602c47dd4961800e0b7c63f83b30586204c4b18b529027071440995088ecf004416f974918fd1c0e3b783610dfe54c45df46ff87ba09a41ec87a9038e58a406b881d0dfe21341d9829d19e208c42604011800e0b7c00889630bf65f8c3b38b86821315ec084893c880f1d9c52b40119326001c4cb82df1332267c16f899907c200441b388250cae0b7c4d189990bf6258430c8591080e1c0a4d1c5772fc6321a381c3d90e06233a4b0c5fb0542025c30c88d1101a550c4b0401185be17ec00849978bf606bc3de80070b0e0b7c4cc801106ce1d4c3d286d3132e267e4e38a8493335f8c5864011afc6004462a499785be161c30984db21ca15ec5a489c718ed264e16f87e5131f2b844e38b86863f0d2c18f498387b21ea4c074973842e09fa0d7c983017a25cc4c18cbf12e6260c0d782df000e258c7328b90835f001c3e2897305be260c61f80cd035e2c4a4c1c9730d5e35924c0c60f08d660824bec76f12f925fe06b87c5200925f61b0865492f3036ca8c497392e6333c00382df12e6177c4bc89631cca2e524b1c3bd12c525e62fd8c452a3e2c624bacd530af62b5a4b9c6af000e0b7c4b883bd12e6258e1f0860f12c525ce2ef8959179d25c66498967938e2d924b1c46b161658249578da504024adc0f1496192c202cc0ec8c8692c32c0c57f8ae501065b824a3c0b53075152e2a590e4927729a42bd8bb8926b550c57049138826432a476c9a3158215d456648e1816602d457d48c78bf219f2461c3af18fd20ae0c48ba6814f1d3405347e38f7e25c23ecc5e11e8910de2fb843685f70bec4d747d78bda52f23e6c5691cb50b263e182c88dcf0f74373431d87aa0c723b2c7bf1b211cbe1e688c28d3f0b7c048451380c62402284c3e30a2512961d797a8886f177428444178ad210da18ec1530639072612d81c8882b17a46154283876e0a0a205c18508150d5e12d944c862b180c6e241f38bc2186204ac25b06ad016e1d88b52800f001c02d809502971efc6674095995e016e003809500b61efc6b28bcf15ae17f42ef83cb0f7e4e0440c91d3101a21cc46786190aee35acb5c8b650eda340c06ec34f075a0fb2055c5f90c31016e04a8bb11a661f946a14031868a47fa004c5770e79001e04a852d082e1f5c05e800915262e542fe83cd0c3a236c43e8a37199e326465e876d017a25c44f583cd0bfa187446791d303e6052cc13805b215e234429689d71986001c622869f0f5222640e3849501ba1bf4434872f0eca105448984a50dc2237a004c0bd00122e542fe83cd0c3a233c46888db23a6203443e81f30f9a2c62004ca9514b20f342fe8a8d127629242ef89710c3a609c46788d111b6474c406887d03e646ecc3287d90202016c18a8031015600223ebccaf082f025420b85df305e1afe0108d64882f105c35f8417012a0e5c5e747cd876246ec0c49546882f025420b85df175a008469a44178f9a02548b587e2882b105c20a87d68f9b) (q (ReplayFast.packedGroup 6 0xfbc4c48cf291fb2d5413c8ade9187001c0168d5c90570d244ec40c3869202861d78db6805b00b405083eb000e1efc6b780c30db615c42ef85f70c3223543f986130e164b6a173c7f30ea9030e3df82e70f7e35bc2b885df0bee186446a87f30c26030a135c3492c8d080e089966c833f0ee4a4a40a1805a001c415820304d6067c69e8d3b0c261b6c2ef85710141087e0a9876123f902860508618833f00b43de8007315e0ef46ca9495067e024446188fd0ae217dc2ef861911aa234c3f980051302087c4c58117033e054c692498b8e162ffa10fccfb043e30c24c0cc57132e322247ec5df11f924d610b8233211523f62b885f70c32233c42b88b1126a23f44c0493599f20c7468e48c3877a0f842f897852c623b0c0fe426b9056080c1358007005a177c0488571032e1f6e0a8873d0fa70f6c6a1426b800e00b40488bc904d61f6c1de87bd06c24ed42b885df0c32233c46a91d30fe61f4c38580b516e6254c5f747d39712604c623426b81222f242b885df0c32233c46a91d30fe626243e94203905600b4003826b0406230a47ec76102a65572461cd3d1185080e00380910ae217dc6d285df04062c3430c88d50fe61c2c57b42038bbe6324101426b905600b4003826b1792230e2ef86db168234ecaa18571319109ae01687bd000e230c7448091019a23f41dc949502fa09ac7cc48fd812215c45e488fd1f3205445718e07173d23f60be832706c24b347cf8f9303265bd476748c39792177c04885710c32233c46891d3101a262449a8b86905700b400382bd1a7a34ec41582b90ae2177c30c88d50fe6184c6588893ac6a243a415c007057a34ec69e85710bbe1864467891505725d6c65747db8ae2177c5e78d2502a20f4c39e47d98ea659323adc88b18c11d362fb8e60840f17e410346d591b621f4af68b728cfb0f2c51b464d86b24f2a21cc5710bee3a7c30c41d98f2e1e54799402d83b2001c04895c711b621f4af6802d18790bee1d783ad18ad0b9630d88db10fa333c4458c92805b07642ef800705ca02443f186310ec20bec21c8c61000e076417282fb0872191c46d887d2bda02442ef863111ee0b2c1e081cd0bbe1f8c3ac831506ba2d9c1f2851524e605ac0b8802d188910e632388db10fa57b42ef80910fc61d8421c88f705722f8a21cc0910bbe0c5432388db10fa57b432681cd08722fb2326c64711b621f446788490bbe1f8c3ac83cf1c160dcc1b7833f16e60b2cb7183c107ca1454939816b02e208c43a6829d1922034c2ea80a685f7076432388d1101a5ae446d887d2bda2bda016d28308da0c0ca5b8f2d005a0bea172c1d90c8e236c43e89b9131508962b88d84840f21ec465867c83b307646a181d9040e191c46a87f30fb231b2103c00703b234f415c8caf000e081c048422187ca0d741658223077e073c13783f9282a05ac0b8814924e602040ce810f296e0c043a98c2d044200b464842078ae20b920ecc1d9040d087e2ef870b018a3222103c5df000e081c04885710bee18644698005077a1f141128d95292a087c61e4225800e024415d822484d7054c0a88baa843f02042da826b043e0d4466c426b810216d45d58cd902a209aa2dac1531325081e15e80cd1d121f147d641d9840e07622a0c7610a81081e0038091057a20ac2ef85fb0ae2186c469800511aa1fcc103421f8b6a068a103c3bd0f8a3694c5790f121f660043cc833f0f221c643908785214244048869109220a00ac10386750d2e1b543ad864d11be1f6c47486c10e16020410f81a29057177c003809104f217ec2b8861b057a23543f987d396e61c2c5c345b58342043c0a4860483b3148415e81d9057a0aec4cc8b1883b3177c2fd85710c36233c491948111a2203405982032e4e547c0ec810f18c215fc6434521800e0242262c5712f6908962ef8225179d0b962ef873484f30f6c7364225826e333a0b7c6cb2ced04de1eb8e6c800f00c45628031000e2584415400780620b7c41588c3000e04dcc10822502de35642fc889282df13141a4863118b504de0b780311056001c09b8225879e0f2468d41378062001c6b2882b006223f43b6822505be230c1f8887b119621e43f9887510a621cc491897d0f5235e43ac81370e76346463f8cf1058635cc1fb82e50c3e16d40ca87d304f203f20b7c03105be20ac46189a3000f05bc018882b05be001c47e811b0a4260846b283cf135e13120b7c03110560b7c00388fd0236148427285872a8205bc4dd982f18fe03d467849bb898a0d3cc748b98898b17e426283f0935f0d4c1a78bf6844b0d3c4d7416f879e0f345e0411b8ede0f8c0e683c106ba1424165971d0802046c94182c702de11b4b128225004e0c0c13882fa934734645df87b91ac914861d783ad189904de30784e50be21db42c394c10aba148409b941106da1e8247ec031105623f44d187bf16a9268e415803111fa0b7c58289a300b22b7ca988b2d079217e4c1a9000936721cc4d8d1d32d4d23f6018882b11fa25863df8d6491fb00c416f8961006220ac16f89a3136223f2415c97d006234ca0c8c3b10bc217f41e681910c36378c415828493630f3c7fa49af8692334a4d1c3af07622c124cfc3cd075e22024c9c081069606824b0d52119010fbe56f93f3173100c61f7803112fa04267f18737157500c64be82df07de25842ef86130db6) (ReplayFast.packedGroup 6 0x17843df83bf06d20f2c1f586130dee036c05588cf11a2235446d8849101a1fcc43e9865237603ec1f680a9021e57ac000890f0fee094c692829d04ce3242354c3690b421d4c751949b0f3e1e9416786a88563030c1088369017e0ac434f40bf82565374ada80bf017216f424181ff2f0e06e2158c3cb05621abc5b296c51ac90ac62fb83cb0dee1abc5b28d810ade15a46a982b11ad50846108889394361d6e3df8d028d8b02ac44f8e708d73213c322c8cb01550846061836907d623dc36282110db609a435c8d650bbe02d43ad812b0c8a0f0404881e723ee17dc6b585bd0ad2186446888d510821fcc13f80f9042a034cc3b83008eb70fac4b386da8d734f544b3421191ee1b141e582110d7219141e0809103ce60842fb90008d7345147058875101a01aa108c8f727aa4514705887510f6203446586b901221f345b285e1238e46ec1088c89021e584c63c46b9a28a382c43d88cb12d659841fb45b58ea65d3a061c0c30e6e2a4c3578ad68187030c18683eb0c2616d43df8ccf113a340c39886b911aa1fcc44946b98ae217dc3df80ab03e617745b2956b1ad516d62da8a1b193116d60168613104a1cc42da86b911b621f4af68bec8d73285c3e68e57196a330caf98b188b6b571c46d887d2bda1abc61e40c38186052c0618c99194625dc0168a17196a333c2fd82251ba602440a38cc281871d6c3df8d030d72234c46d800510fa030c2b887bf07d6184c69285b5121d030e3df83eb0d3e1b6c0618d248d7300b41e58a250ae21efc692834902a60c7c2f085dd16ca35ac50e96150106619c05486b8944b1efc1f580910d3e1b6c69283af06920fb443a880d2a4a2d943b68d6b143f15dc2ee80aa8eb700b43ad8a1b8d5e340a3adc75b1436236c43e91b72bda302250dc5710e9a1f3450b8e57143646dc43b80050b6a000a50ecd531ad657cc5b24a1b9666344caf98d1c8eb7024434f8a1b11b621f48db875a9437285c35785f91aa6374c0a38d6a94330524c334a178af6187a46fcaad15aa1d845674867881a1e72380c2c307a2219a04cc5ef01311bf637e870111bd284e84994d31a8928460ad97ba941f0b0c11995fb02aa5d7a505c5a106c606fa32fc3e50cbd28261c6810c940f003c0058182940b2814503825504be3cda503d14b04a63dca502d15b1e82095c89a418fa052406c0c78ee693ff013421649d9970a27645cd49fd820a4a2245cc21f11725fda4fdc5e70ced27d644c8406843f180410f49f186c65b7a168c2d1024252a24f7c3d929f927ae6668d23046630ea4f3c22b25a90c8e0aa83232bf5278e1a1921493c3005c005984293b3085c5b842d9901a628c0eb85b305b1275ea6792c493970f94b6f49bb879e479a4d7c59503811bfe1d886fe935320640f749a38eb20524b9e4999823e04bc01349978f9238c24c5c0db01b229624a6c5ed006922be2ff9504880f178c24a88ae819f033c15e8406919b2abc3b08ad0880f033c56982bb080d1506306947e880f2b1420380cd0a824b2c04b8ecf0a432afc0428a7a880f1f242f68503290a024456b86010a42101a461d54314a5101e2038a7e8a435f8c54940cf819e0ae4290434791860d1c93048c394de0d3454b45218a422b123fbc3cb0591148656980cf15262b5cbad88a70fee1484b9d42c9868e0fb2124c3cf2ce5033e56988c3158a2ae454287c3049202d456b83cf14f6262c52995e12a86083419f834710222a8c55787f3104a0b2c2848eb72ec22afc2d184d90da61f641649239019d09262f687c3016a253453d898b259652144668249157d262e4598a66929b17b43e18a7d129a4b2ca4288cd1582092604b8091249e0214124494d816a25345344981858626a2461cac515262a141348d5515ad1bfebca834d26a902de05b90092a85151ec30888d1d01150605a80b3148d148605480b32392294a1f7cad115ae5a94557431f8ae217dc30c420382a2080c9f9431d8cfe151a14fc15302a22e8a13cc2791642045c5a642798226045467642258ae217ec1ea8761063e16bcae1402d805a3594003802d04f235742b898210b5e16b4112829f1a661efc18e8cf12ad6346418fd48102a6150218ec7bf000e00b46ae85710ac90a7e13c8225304250bc14f4279805a359413c87bf044a00b40038d331aba15c414f8da50f560d9c5df831f197a05441ed82bd2ad631fc6ab86ff0eb25cf214fc007005a35742b88cf106fa34646138153063a0a7c4c9427984f200b40038d5d0e9a236c43e95ed184d09e60168d65044a0fbc0168007012209e44c08bbe87df00b400380910e9a233c491948107de336c1be8cd287df1d34467892329020fbc68383bd057a1f14c008c052fe2316a1f7c37d1a650896c1a83ef005a25841f7802d000e35743a688db10fa08941b783531851089602d822487df60d446183ef005a148469987bd1b291486290802d16a615c4678953d0226203c00286ef184d230e1f7802d118626066d28d3291fb542463f48c38a421d34468880d005a2d4c9f98cf087df60d40168bbf11fa230c1f787bd005a34cc3d5819f1aca0c7e0a88989103632f468c885b0ec20c7c61348fd805a2efc461802d1a662d4c47e8cf31b820aec65f48fd87b662e467843ef918600b4c1a874d11fa233c46891d3101a4fcc1f78bbf0e9a233c8e98989026e34d43d58cbe87df)))) (q (q (ReplayFast.packedGroup 6 0x8420ccc1990d0d08866b5822116c90666194814b017e24ec3de800705be06641b387530b0e16d417696593199066607582df033209b42ee8c87087635aa0ccc367000e17f40cc82a111da5d2454241998ace035c1eb84d50caa402c3ac95cb1ab6066456b447188e21caa49dc0bf029603ac4bf46878652052c05f893b0d0d289e36587130e3625c6a0b82c692770b7c4b88b81059a24ea4b8c2df27aa263a49dc9c715bd0e5e1cb8b868d0f052c05f86868edb1b2c179468785be299c5e78b870d0e271c57046878eda2f0c267c57708770f6438284ce872f5484570432981220ca40a580bf087624ec343843b0bbe0e5c16f8a2d30451a1e21d86871277065c16f8f070db51a1e21d8747176110ee69989610d7e1abc5e04329812224ec0a5868708760ca43df869f12e10ca621d869f06522d0221dc76d0d3e289c3df971d0f7a0f5c2fe86db1ad609a406f93810bba36ac40e91d30df62134467829d046218642ba8d530da6135421d82f30e55289e36d97491a851a1e513893b02961a7c0108687192528ae0108d6a944f052c49d80211a8524ee05f8197017e2f1c05f814b14561a7c0a3876d12d62ec451398231b2e24ea515c0bf1456052a516c87312465ad45e74a2b9762277c16f8dbf304528a62f08ae0944f0f2c57085f91b0128962ee89da943b02c45c349df8bba2f0a4a5c1550e79052e64c8009801202fc0a582bd1295264e2ba861892972e544a585e1188a333cbe7950892972c64166c3b906d204ac47198f5072a510a0a5c00906d202fc0a583bf05be264c09985a10ea63a8c73d82cd037a252c8f7414b80120da405f89932d8216843a98b95029647bca2887a50f7a277a0a5d56b0eda02446578ca3199e052cb5249df995e37f458c4993817e2e54657814b12f663a2202c9990385002664c8a9313be02fc5ca8ccf0012331c0a889891032206c4068005005a101458c9525057a3112202c57106ce0ee4a88840519460b2c15e975d17da043c040819c880b15c44c98bec801310146678733103220341ed82df188a549458c876d198625ec00444058292053c2028ca293bf277c50dc14b195d277e54980bf13be2e5465781911631277ea1789df005a472c5ca85fd285e25ec30d8caf11b621f41e697011889277e2bb8cc292f7177466147bb92f636621d4c761082d030e9149524817f02fc0618da51931030e05f80c3195d02fe05f82bd13bd02fe1d480bf0f750ea61d4824713bf02fc0618ce0938302cc0588c4c934f4adc0a197068883110484a4967ac12636a234c46912535bdc89443a9818602fc67082bd018602fc670892906c221ac4b38bfd0752269c11389c8934f003c00596091b4e44a21d4cbfd28d21c9c1d44967a6be5e0489489c30c8524a606180bf19c21f14c5787ba900f01b4a9347bb98aa271c59346e794b65d7236cc6d90dcd19160698204899f09a42fc80db258a133c42785b10c89088e040816a817f369405f40e78ad2548a05fc0c31a86039c0618223017d1dd64ef907a84470f642fd86af0f7a1dd40488929077e088c3548d0d1a6e1d8438285690f76201c0f94929938e31b23bac2df0653271c36d40bf9b4a0ca45a08369017e350c36d93d50d735f8c699451582e2185a194c51516861ae416f8223167a2caca4089290fbe0ca4bad8b388653088c595948112521f7c3b0870501b6105c7388b3b06522cda35cd1e31601145609595b50b7a0f041b480bf2cfa0e54bb84171919e248ca408d0c81cf030c4b387bd1b2a039a0b5c0db1cc602aa073c0c312ce269c06180e712ce2d046a1802d0d7202441ec87bd0e0a036ca1785710bf617cc1e0984d1a6e186445c88cf11a23434491891511560d743dd8e710eb234ac28a86d302e205ac3ba843d2ed11ae616f876d0db6613469b82690aee1ae459849678d5e259a4bec79d27f261d24bbc5dd285e34da4b3cda51a8523de4be84318be64e7421881e88eeb22e48968d0d0e760d743ce47318ea6051c2ce841d12621e6a0b9c60f039e05cc3d7849724d117562ea8774858315dc2b8857b1a6e34ac0a38d3a8443017c64940e78186270416089c1138e039c47b8705138e17e42f086130e6231b434f85710156233c4698923000a5fdc6868221121d1cc638283d901b60f8415e836717be020407d87ed124621243dd8eb30eb208c4119927318c1039e4e3896701b6271c2fc861312ee07cc2b8857b0d3e1cc463c814701cd25de46a87f312ed27062f089c701b61abc1fb88d50fe6259c4bbcc93057a270460b4967950e0af455d42c1800e02442fb802d000e17842dd87a907b23f8c56283b9057a0d9c0598a8531460edc1348813101a02dc16088d1042a07cc1818753308d23de55c82bd150923162199718913f0efc354410ba756049c0859340913b2b1473b8a848b7700b456b455d87964e420b9c60f0ea6161c03e84e5028e16ec3cd817324b61572449c56931911fdeb0492ae856317843df83cf23890a0e134828284df3114a908b1884232d94a928c928187030c1088c9905620da405f87f684470efc1b481cf07ca0b2c6dd822304de0fe23fbcb19118a333a158c14b188a333c1e7970110ea21ec40688cb2a4a191c58c93d51979084644980c304220ac43df87bd06d202fc1df869f0bee0b7c5b285e107621aa46b585690fee632403547f78762) (q (ReplayFast.packedGroup 6 0x1eac78e8241027e0f9c0e791d904020abc15481d91d4e198a120c13f06ba0cfc00e82d5004a1eac369824101220a9c20442ab87ce073c75394db05550a9e1f381cf1e3a440412b825d216a42841538ea684831b4c373816c843709243cd41d9b14e43c430f90fb24be23443cc90e3101a10e4880413f803a0b5401282b903b20f04baa82d5004a0ae400e81d92a2218fcb6386bf026e02441e083e7039e184c10d88370b560bb4115842f056604fc153962d148a289c12088508567184c2d58421314e463ca3096dd14f5086e00e821a846f0f043ce8a75049208acb2d9665059e0ff4b97877083b343140ec80972e2a113436984d51f5a373488090a104b619d4019940483b3184c0ec8091043616ac25d90fa8437135487841d99e3a43141f382970c1e476415782b3216a442412980570d4208dc8f488e721e2224439391051e32440200ec2d5004a0ae43d5821b078204dc04886bf0e521c9438f801d067e1024c2397550f2e0b5401286bf2a2204dc1f3841f106e123c0ec80e101c60aa451f448f88864ccc327822b1e65076616a80252d8e1dfc3c58797026e0244a8883e70a1a4fac0ec84ab00e21b2421f825d2352462429d9080887f3dbc77f853b1ea9107e3cb8491091e4fac99981d8881317dc30980030812186c112c8db10fa0dbc6008c17044a29c200ec2d5004a086c1e0975505aa009410d9511057218fc38f87170e4a1ca435f813701220f9c309801d083e10fc25e87a10492279a25ed5110ea2279a21fc613081210847b0919901065184999877514dd107eb63848f09224ccc9f5841f056a13d4b3284a30e9610fc1d1401daa2218fcb6386bf026e0f043c485ab003a29d425e848b0cd6564c36644bd87ce073c9f5841f2cca0ad4b1694172ef510866018c21044a29ca10dc72505aa009410d882505960d74bb0850924720ae41f387290e3e5de421084bd2de24b5415793eb0a1b19ac8ec44218a1a10849108766897b184c20485ab0a9512ee2b884ba84371c9416a802505721c0c19483e704361ca438f874d0ece588406384bd296a4fac8ec82af1391086e16a802505721c0c1f387290e2e1c7c3a687672c42031c25e93eb04351d9e0fe8201258252d23a6d01d040252d4024866a86530f9c04b97812e2a601426a820109be16f42e483288e070b5401283e7039e0a5c307816d23b21ca439287170e3e0abc15487370e065bc475389c88e6f144cbbb47039e1e439c87590e921524a0478c46e78b2254ea35fc2cb07ce073c1e089090d074a0c236463f8782038407184a30dcd0e761ce838f09431a0cb2d4189831212822d7cf2d1f2d1436247848b0f2e1e24b6c44bb8ad215bc55e443988b210e2233c3b70bc2076a21cca73181a3064b9a8aec840b12641024329808612ea0ccc427247504de1f3850d2a221124b638204804b037c0a580bf004a0ee409b81990f7a52545338aaf02aa14b44f9881d1036213442d82bd14f608cc19488cd01ae3b2a194c467150d066609b802501be052c05f87c506ce0ee4296949507fe0af40cc83950ea63cb4b2d897d0493194c3278770833306643e688cf23a6248c4f98a5d290229a2111c5e114a506661948a62826f00941dc81370f7a525405f80250296037c0cc81510a5a05f407587e8833314b42b882bd044610e451481988447277c0ccc22316e504de06f8571004a052c05f8249026e17742d783dd033215fc51545af826e17742f0852d093a0af421c8b33044a2d9224ecd6b2d4a3472124c0250772531c05f824901bd10e63a987c506ce585409c92b5060e0b3c9f496370c9e1dc43ce4249975208945e74025804a10e439b8439004a037c0a585af093a1d4c56b96a5155e0d74ab58a530bc20ec496782490ade46ec55f810f2bde52dc1df889c893b14b4c23849c8b5f009405f8a66893b289456544399572009606f852d029602fc016849d0b5e10e41e587bf0d7e13c4a1787530e0609dc1df86f7032e0544ae48819101a18fcacc817d296e00945b2463fa0c218fc82f4703817e052c06f85af08721afca1787bf0796065c36ac2a12b911afe3df83cb032e572440c880d0d7e2d94b9a8d6a8d7f0f2c0cb87bf005a1ef49e9810f1ad61a1e2ee8655ab92206c00288191156195221ccbb1087250bc2b887b704d910e621c8bb08cab2994262c7590a5a184c262912d067e1cec3ce879f0da616aa21cd84d087116be2d783cb0caa04dcae491d310e657b400146558b5e1954a178a290daa1d3232ac5af005a277c3a688d111b6203443e865523962f0cb9a8ae08cab608c2d7cbb1026e25dc3db432995565a945664199821e0f5c2fb852d026e05442d78e3715520cfc3ac9415312e49ca06fc09100630ca406f80bf029600c40cc82df0bfa415440c880d0fca1c0c3b34031893a00c416f82cd131d066616f849d059a00c206fc1990d0e17f4194814b017e1afc16f80df059a60d45a990550b2f4c5c47e41f596aa17f42cb8c8081bf0b7c1b283d70bfa4f544b588ed0caa037c0fa881923a6203446796610bfa54946438d5b13261d6429e8c768cab4f5416f83d70ca923b616f87bd07ae17f482a80d7103a474c42688cf11da24eeba48b0c91db59845ae8b0f13264b145a586fb0da61354238853c8d7f06640a58687017e1afc9ea82df07ae008432ac5fd0a7207d4150c819101a) (ReplayFast.packedGroup 6 0xbcc1d194168273042c08d82d5004a1eac00e8a6731d22ae208dc5dd1595042e16a802502161ef408d85770af61eac09c807b0da6135439841398f5604de09c8d368237042c3de801d05aa00943d58137285e4f4c08781970236051c3df83cd1ad61a1c048414785aa009400e87ab285e4f4c08787bd032e046c69b8d3b309a1f4c32a411b8bfa046c0a387bf105634920a3c5fd0f56184c68683d3029e38dc1a5890e826f0b5401287ab021604dc2fe814702e605fc3df83cd0daa02420bfc2d5004a1eac08587b7026e17f40a3817302fd064636987d882ff1f6c69d41738b6a049c36d810f0bc263242334147826e042c16a80252cc2051c0b98315012105ce16a8025021604dc0a387ab02e60544b3085fd0f7a049c36d8d37022a017c405880f1162001445684c523f905ce16a80250f5634ea0a3c7ab0db6051c3df82211016474c74b91b909f234920a3c7bd0f56049cb8e8d3700be202c8e98e971a1a0d74011876f060a1e741c7813f8da2289a09bc01d05aa00943d5819702170b5401281370ae215dc0858147285e04fc2fe83cd190e359c1d7811b110234720a3c10b026e15ec2bb8571027e06445ad8b49028e2d7a09fc57b0aee15c400e8bc3176e051c5e3410b82160b0409bc1730346064416a8025026e2d94a1793d3027e17746b5413f83222d941e698bf2a1a0a1406981492d8e128c69282cb06ba1bd209bc1a302e6042c16a802503b250bc09b85dd027e321c08d83af0006359c1a98e02826f0b540128173034607649e983cd0bfa186c717950d050a236c3ac80d3029221f4b6384a302fe5c0409b41d9879a06448a287b916660f8c165835d15ee51b41a993708347042c6a181730216068ca17984d1cc9068e08587b702e60f6c08582d5004a62fcae182850eb205242008d0c82ff0f8c11e89bc82e700745e7801d02e650bc4ef85fb003a042c5d88b87079e0ebc86f4173803a0e5a09fc5fd0bba6134643899f1a3904ee5ae96a5165d04de63098bf1509023e193975c803b0b5401282b9003901ee69587bf1aa5007600e807b005a023a063c7ab021101ee00e87bd00f60b5401287ab02121b6c0b985f9012215c4061942f024d030e06181f280f700743de80c700f5023e0478108818f0b5401280c701c6119400e80c701a6042c36d8dd5024f2d943df8b4082170b543d58024818f00743de80c700f7365403d40c7803a1ef416a80250c26031c1e085f30d7e04dc04885f71b2a243c085833f021215c40408127015207ac08781a3000a234c30c85dd309a04e63df8d6a824f15c42fb91cf024e1fcc0a988d50c32177468e41278ae21b0a085d6c72a2204dc35f83c107ce042c11b82050da21b2c38d8713073a0b3c4b8410baa2204dc35f83c107ce1d443a5822b03fa0ff4c028e1b02fe01c415a8f1f0d960e8a063c01d0f7a0b5401283e70c261eac48781fd23b216f4307810b06ba0ca480e9621018e0ba489984d50e4e16ac8f5821b085d042e1f391d903fa042c165802306ee16bc1c782b30cd64fac4fe830682170f9c8ec860f0b7a07f4194901d2c42031c174913327d61c9c96a408f803a1ef416a802507ce283203dc02d1fc616ea011c5090ea21d2c23683a305e60ff4a0b401d85aa009415c801d005a0b5401287ab011d007600e82d5004a1eac3a983e7039e008c19f835d027607642fc810b11fe0abc15486731d4e50bc03d410b85aa00941f381fd05aa009400e83e70ea61eac011835d027607642fc833f27c658843398127021605fc038813f27d6109403d81392b5a60cc27383fd056901ee03d8224827f17bc293813905d1049e00e82d5004a0f9c3a987ab00460d7409d93e30ce60764b1085f9067e1e5c3c28799253a049c9f584250a3260cc1fe82b500e212ac1538224824f0b54012801d00461e643cb856707ce1d4c1ae813b03b24f8c33994612c42052419f85ef05d219e4b0a824101521b0c55f40238ea60f9c093820b05961424bb0813f004e11240fe91d904e20acc1bb866b055610940118725144e1da43cf40238ea614043d2924700450dde38f871b10cd0ace39487270e3259543ce420b8ea6049c1f3813b03b2112410541278bde13a4093810b056614a2105c3e703fa0f9c3a9813b2c420ddc9f582b32cca042c0138071056a1c5c1054377ac420f9c09d85ef285e0ba606391d90b9236b209dc5ef084e04ec9198529203a5c22155c5c90cd61fe4b6c413f8bde109c09d813f0a52139c1794225848208942b782aa844b000c120861b044a0aaa159d3eb0a320c1a156d8610a8e223444388ea855729dc6088c3715e615ec3b242418842306a102d65b09420924b2741d98ea60f9c0e7860f0b0e042c41b8449040a49a209fc42702765d2cb6b401d803a00b416a80250f560ae4047c5bb06ee2a143188ab8803b0b5401282b90f56007409f833f06ba076404b97810da6135412081372a22024432193dd011e0aac20498470d9a424c03482ad235609448a442ad8b8e135436987910f0a11fcb2f866b0e1e1aec1794241812e135415c83e70652183cb8e859102da476402187372a260bca0ecc13f06ba0cfc00e82d5004a1eac0e78613048220dc0ec83c1026e02442d58409308e3dc4156919d23550ab612b825d229244ac17482ac83b3090400e861303b2183c2d5984721f5076600e82d5004a))) (q (ReplayFast.packedGroup 6 0x96612c809084e31abc62042598bee04ec2f080e7048209361e7988084835484644413b81ce2c1c5ae813b2bc62cec1e7970110e621ec4918915119635e43ac824d02c60f9c06880d307ee187c2d88567047f26141bf413b81ce2d74583813b047e2cea09dc0e716ae2d74583800916460f3c1299701165e21cc43d83631246232c6bc81610eb20ce45ab851d15e20d342e7861e81cf177409d824101ce082e518979481cf082c2fd80bf050e039c12c81612a5e09c43ac841701210a1e00495e3050b5484625425980120964a908c5084b317ec00485692a460ea462440e7801202440738c4a848304ec10583cf0bf61774c40420b8bba002451897952ba6315a09dc13b16ca0904586413b923a02442ee891d0bf2082c30d88cf124604eca97816104b20a140b0952f16ca09c43ac841684e30d7c13842859686105c3ac836304e30abc19c4259801209641d68271139a2c3a138c00904b217e430d88db10fa258c3538af884b32bf43188b2884a752048e687ca849b478c58a4241a3c62c6211fd1e305762c5210dc7c508ed04ee09d8b32841715a404841d99306343209dcb5f29022d92099c0492969047e15d80be808f27d4468400985aa011c05f811f027604cc00e80df001207643e68db91785076646d887d11162ec209dc01d1b720b5402380df027615a408f80bf178504ee00e82cd05aa011c06f85f70266047c05f952315c104ce08f82d5008e02fc5c3411f803a047cb4d82d5008e2564004411f85aa011c004801d01be17dc09d85e12cc204cc08f821b0f6d047e2bf811f16c904ee09d81d905aa011c004801d01be55346dc856907ae582c0c191d32fd62cea09dc1d905aa007402380df00120ee409d82cb1d46082c2b4818316b5082e16a823e8277076416a804701be002400e82410ad236e40c1813a83b30b54023800901be17dc10d82d5008e037c129820b049a00742968db903b1094e105824d05aa011c00489db18d9093616582d5003a0da402380df07723a8c12687cd190d09361ee82cb119e51b4649421ba28a39d2105c2d5008e002406f801d1b725534296821b0415090616a8047047f55340044237ad365982115c5d70ba9060e1dd960a808f00746dc8046823f5a945994047803a011c0c1811f044a08ac11b823f13be0fda11fc72f0e1108de023811f170d08ae023811f003a060c1668bb0823f060c00e969b047e00740c182250456024411b811e847f060c00e82cd044a08ac11f8090846f08dc2b4849c847f34341e996a502aa131c69c422b8306047c115801d0256185443991d3237205244b24237875e4b3a115c01d03060894166822b07b60f4c687422b803a060cb4d8648823f0884c748183003a0b341128221023d089609583c1039a0b2c1f186831cf508862ee8c86843715a4b528c5c841732242b48c8c83b3319c2b48c688307060cb3081d904163994587420b9bfa1eac102ce6518dd0766a9081830f5659840d9d8e91cca2d0a0c1c1830f565984023952115c618c456e401b8ede006a0d1c5f92a45060e0238b8682ff17845864139928e444c5c0412faa422caa08fc81718b1042e08586b31e85042e085978b2239042e12c8667225d03b6a6e93d530de28840c140c781c2038c202404787ce0b5400e80c727aa537409591f72a5216f414391d9255e4bcc023984506d2615c0e187890f1a16a486a90a122024b54a30868121c5031e00e80c70596058420d835b2e5a47b4a9785c701c226640de81b9021a137c0208334818f0074076811f02720f9ca9482bb01220da46dc966103461d44063944f218a43ec85085690216096c12691010f6a42d208fc11f025e06ca063c2d5003a0f9ca948db9027203b41b487510f0e513c0bf80c7023e06ce0d284de818f0b5400e83e72a520aec048836901da04e46dc87870ea2513c0bf877300561d2c1fe96610bf206f427a815908921ca415a90932666031c2b4852f0216436c12d90b8818f42f430d90f304b6031a0bfc043011a4e2cc5090bd21e6425412d8440827303b400e83e72a520aec2fc85670b5216840d6938b2cc207f430d80e311a2203400e85a12cc206cc2d4836927863cfc063830702721e243c696510cd103b600e83e72a520aec1b485f91b7259840ec82050386070408f812f02be1124013817f04e203b48628f1d21f642841878259310908162b385a90c362344063880d027208143c990c51e3a094c12c86cb0da242d4850943f263d081696a96f127d64ccc4f641d9803a0f9c15d8db92cc20da42fc81cf03b2070c0e0811f025e0bf4177815f0892009c8ec8271255907662b387890f1a186c8628f1d2202097c06340ed8e2e1c9407682b483470c1c020817f84564fe412487a08273084463b86311a55031e46d887d11a220340638bde82170fdc46d887d11a220345ec80c7aa4a2ba45758ae515f20f54b80401d803a0b5415c8024803b0074085802d05aa031c012401d821616ec085813902fe55ac00e802d14ce0d7416582d5004a0f8ca36880b158a230c542417f821600b4003801d07de299a09cc10b005a2b5c0858007005a1c54c2382d5004a042c003801d179200b430d88cf1246299c1ed82852a8a05243ac840107dd042e16a802502161eac084810b027250bc16a80250f5600745338ab91bfa294a0b9c3fd05960d74284823f028f) (q (ReplayFast.packedGroup 6 0xb4436b80b100a63f047f08ec51f8909ee36987c509aa382439541f187661f141b590c52202441485082bb05ae096c13d81f117da0e9c61e42dd973a2c9c681950929e65512159c5f70ad20aca138c569217a09c416e82db086d09c6138909485a3256458d83db31a10b3e15d814a8583029416085750bba354c7328bb685830164052800905820ef43e282bb30020b3c1b585dd09ba0b443e690c52142234416e82db2e850b462ee814b2a9a2e72160c0590f8a0b04167c0910b2a43ea160c5f70567548c02c85dd014a2b84aa6828585762c62138d46f27c2070a12cd3e128d25bc2029c0530bfa62ecbca423f86d626ba0bfc8af119d016602c8c6d02fe177c02c80a5176217f430e88d50fe602d4bfc417f80b205fc69942078766085c138405980b205fc63f88c700124b7410383cd1fe9081e0528b8700b301644d28059014a08fc10386a716e508fe2ef80a500120a12102c5fb05650166052817f00b22efa0f8c2cf173905fe052820522d605fc12c8bb105820b441ba8d4307b6187430f85b11a56036411f814903e2115cae542d1814a081412c984d07ed0b06048817f040a029412c83f70c3e61342b783751a55096646791d31a865e8c5d8423f87b60364b0d83f72a3a522c40e85b10ace1d643ef823e840b096400492dd040a0f3462a82c110e60fc41a6825917bd0b068e98259014a5a9c5c3425980b20962159c3cf1bc5096600480a502fe2e7415985f30bf2096404882c113be04b41ba94c10ffa1cec5d48ec7059f085c5b942c18bf20ebc3189001178a1cbc1ba87fc84b30ebc05282c113be2f3c1ba83cf176e09641f942c1814a18c430e88db10fa1a9c5ba42b38bba18c45e742858c622e7a138c3432f91086e1ed83d7196108160528b8682b7056c16841b380120a120bfc0a502fe06cc10d85e12a4208120d9cadd0f6e06ca0bfc0a502fe17841d882711bfa27345c44271aa4205fe052827115b22c3c0bf8e6484e301640528ae3145218c210dd52116f9076e16186e92bf505961b18165037d04be03b81c081cf085c50940a5814a09c407380a50122183c0b192ff0806076c10d98350eb21dbc3f198d107aa04bc62c413b8b12139430781630abe0f9c068888300de038409d4271abc6024210dc1db014a02440738403043617e41678b0e8437029404880e7080654845b241db81ce0294048817182c6073c2f784e50c1e01f43768497122d02960b8827103b6086c15980e703ce0e34b48838b025a541caf285a1055602940a482c118b20b0cbd2834317a50b061298c608567039caf28009017e313462585df0fc61d841208c4882e3076c10d82710012039caf282b3025a168415585f7058260b40b8861c858318c412985df1a310ace67086310bbe33c2052c0a503f90aa62d0812d0be24b84291874f311509c60ed80e70436541c0f380a9075657942fb89871a86187480088d507921fcc07c80d32a5e349210dc0e708c6076e15485f705660b042f08271059e047c1da869b0c3a233c4688923101a52040ed8c5b021e086a138c2c105660aa42fb82cf0bc2002462a83b5139a09c2167c5e10012320462b868d0c390b0658682b38bee547c15982a9306a2d043188b6485530aa4167852d01ce1684160854b0ade31da167c2cf0bc20aa40048c9318aa09d463642cf961a0aa62fb951f05520ace1f0836b0f8a0aecb9580bf071a27c443582b285830dac2d0841d09aa1b4c498853c85672ccc58c896f15ed0aa600482a90566039c2fb951f16820f3c1299701166621cc43d816107ca0d8c49188cb05a635e430f87590ade14bc299833916921354153985520e90ace2fb951f16c90aa62fb951f164d0a9e2cf892084e30024632869b1895096643d856f303d026610081fd0b8e038c07082f9013206ecbb1800f012504ee17c97628243137c09081bc81df0d0c95140e7854e039c09d80ef048e096413886af12f618c2153c0ef1ad5096665591e318cd04ee07780e71ad62474048824d3042090468e83d50ec26342077c0e701de0aa412c813b0122039ca969529071658c42df95312bc626b42fd85dd110a1d64c3d428b801e04a4052828a827715a42fd85dd0c2e233c4919481027647b40b083e52a5e0d8c2de87f72c6248941c682a71afa0cda09dc13b1945096607780e7123a02442b483e70bba090412c88e30bf61452120d1ed02c20d8c12085bd02525fec0f242ab86c65f9a154c0e7049a0aa4af182be8553039c077809104b2091c0488569049a0a9e2fd85dd0e6a32ba12cc5690bf6177400483cf25ba437a126d7e900a20564483848280a30f9c26f8201023a01442e38a0881df03bc12695e31a85093612c80910ad217dc2ee8617119e2344420824d192635941d980b5092a30f410b827f070a0e1c457424d8012340a077c25900120bec07780912a5a54a406983c707e621e43f980f9192602d46b240ef84b215a42fb824d19263594a9780b501dd096607382592bc60a1e48e82be84b309641238d4284b302442b485f92fd21774126824105c909362ee800905f660f46924241a3da0584454413b8bba1cd469240e784b2578c09d80e704820a1c2fd85e10499096612c813b01ce0a1c2fc82410bc20024a9083f71906313c46788d1076a248c406948103b63174087816106be54bc0dc80d300ee3a0a143d52118cd) (ReplayFast.packedGroup 6 0x6bc048820303b62a1411f85fb170e1f845ef423f97120ea45f041db8336080c11f81db074e5d245b9423f987a066c101821705d22b5a101c36b2fd21ddc36b9227015202ec0ae823f00ee255c5b99683175106be0cd87bd04061ea41ec81af05422a145c3832317bd0a860ed85710875076eba48a66835f0b541de85f3056e0dacaf294950fea06bc1d18b86835f0ecc13481af16e6076c604420383361ef41018ad70ae20a821d3c21705d302047828485012d0ade968946f03d50a865e782b71879080e1de82d506d65794a4a87f5050506be27682170e4e424a0cdc19b1632080c1d3809103361a7c0d742998af610ea0d7d5e314a60f8416a8af705d20d4404081af0cae2ccc119826105320a8441d42999b1e4f8472741afabc605d4ba38361035e4cc44b394651e41066e10183a70122578c34f819b053220443f98c4515262fb405891ce8337578c14c8811108a0f841d581130336271c5ef419b901e001440887f306a202040cd81490cf603ea1d5c3b5150a5a6453d43a7874e2c6415e820304b20e9c529857116ca10ec58643a7857a0e9c2f0820304b20a6440688d1063e2a4a1d3c20304b20af414c880f000a271c5428bdf022615c4377425985aa1ef41b582bd2e560e341d589cb10d60e9c57b82e916660d0c12c908c874f0b541d38c4517da328c058834307df085cbf643a785061ea41d383bb98c25a0c5ef43a7838a549413480b110162044a3e884512e63022141cd252d0630f2101c28304061a7c1d38b9516320a6440591d32f46333a1d3c3a714a62b8457b83a98bfa1f821d3c299101620448e987f313e6299c5b98081143a03f214cc5e12a1254f4542420385322e5458c85e104060f6cc5c8a928407178454a8bef0ae2080a14cc29914a62b8457b83238ae20ade0a8960b2ece0ada14cc323057a0a62191ca67022615c4a9e880f08122dca14cc5e10306370454242838506024434f8299172a2c641918777188e0ea465242998eee0a645708b33038e27cc40c82a196ca260c58642998eee07142f083b505320a843d483a71016474c4f98ba9083e2e1a1d3d5092f2a321a150c5e10542202c8e989f3179d0a86a84979519110a661da85e10eee0a643d483d905422ea45c382c307dd0a862fd84e50bde0ed42f085950eee27cc06b8819103a20343ef950912a262cc63080a9021e0b0c29183a7084e099c07593871ab61c140ae8759118a134214ccbcf054227ca141c28316320a0c2f082bd05320eec661429985062e541b582990647225c62242998b4217843de8c472a4a202c40691d311a257ec21b8ca5196a106c15342838506598414c8ae12c1620648e988cf086e0af40e387bd16ca2c345a484011306190436984d50df62ccc206872a85330af42fb852d05322e1cc4680c28533060cb058da9190d0a0e15e828315c224ec5b24283857a0ed421887a907b20a0c5c3960b23a6207c467892b08423184bfb81db0ec20a6419144218bc216841b587bd08360a9c21b8c76850717dc0c182830dba0a9c2108bb6886317842188b892c1620648e9880d119e2544054843918c60be45f044398bc216841b587bd083659bc63c84378ade02aa218c5f703060a0c36e82a7177210862b780c2883f09a4a3e43f986c60fe43d1441b8dda1034b8f84ca860b178418244178be25f52204c0050ddd10162b480c2880327cc06b83d713ad0fc68df895087df09a440943bb8bee224cbca41db838e076a1d7c5710bee381a1d4c3bb2ea10c8e16183d306450e8e5ef82f918c10e5e1d68396873b036c13485b90b6d0e5e1a7804a870f15bc362437f875a3a321bbc4432922196c367435b869a2fb219ac3ad069a36da194c3ad2c8d0c76968946f03c90c560ae94ef004d0836106821706f602da183c613121e049c37f813684070d4410143059a6e623c6fd42fd95ee2b8417c8b328567085c161834305650be61a182f885f709a405b42f987ae283a037d24f28c201bc0fe42f38eb63382177c3691e8d0ba65868b27042e2bda0eccd4303b232ba172c3d312950b762e3850482ff17dc2b486191c6a05fa154c2a92a0d0b5e15c805285a326b465883d11a1d03be16180ee858317744c942b3876a5e2205bc3b7016d0a161de88f684370f3410d40318a5a00c213dc3bd086108860a58c9683e3061400e402585aa009206fc2d501bd00b60c2802c818b177406240cb88f240ea01bc037063901665868a1518a9014e0658053044217840f8405380b2014caf28b0d0443548402c836b00a6088406595e50a7a1d64bd68b648443548411042458ffa0242110c05900a657945a4805900a6032c2fe95e515ee021444782848197016405280532bca0e5a029c0a500a6032c5c182211cca3222105d4690f49032e02980cb0bba07c67328c9283bb27cc167410b8bba1922065c053014a00245bc805906d61f1406583bd057652545bb8b7b30022d9c1198343226e587c12286cb0215032e052800916f217741058ad880a7014c02c800901960ef43e29801214233e410b8c2e8197014ca908b5a80a70b0402c80a500120dac29e98bd0b521f1436981dd0d121a4402983bd0576517c12486d7019607c45fe405385820164c5e85a90f8a00241b586d303ba1a24328864f0cda14f43ac85dd014a0acc04881af05ba0e5c13d82bb019a01641b5844d0bba))))) (q (q (q (ReplayFast.packedGroup 6 0x16409b819b0b521b4c0ec812702fe02ac0cb417f8bba0f9c1269529035e024424a85691c6605fa0edc217076617e42ee87bd0156024475080b705860d0cba8881923a6214c467820705c613fc30c40ab8bba15a405588cf23a65a9cbd18d4283b317e42ee87bd2f2a203446886190ad2024434f8ea10db60acc05b419b82d601ec025816b00b204dc0cd85750bba184c15c86db121e021405588d50fe603ec75b80d9035e09340cb419b824e17e41f440b79a1a1efc692405982d601640848613016e00b4050807b0106012c15c86db0be20b544878097042e04ea071cf251e42424c791878506da1c6492f9241249e038c908413b863a3c1202cc04b057205ac36d86130b4202dc16a87bd121e01d410b813b0122100c0cb85f901b2424c3938ea10336021403d8375035e177c05a8e6704c6207402c419bab965cdc1e68d0c827705ac36d86130096243c10b82d50b4201d405b812d052e17dc09d819b089a1b4c0d785df016a424c38c8721092a383c84a901f1c26425c84c909b0cde542c34b88e911ce48b4486887f0e0e1f543df84e114061bf20d7c9611a65066e0b5807b0ade425209dc52d014201ec2b780851e4a4e2cc6140b780960ae405b83eb024e17841d687bf0422203443a88d1035e349409d8109069e218418f81972a62024209dc0b70f7e0fac108880d10ea06bc69288d1024e178409d807b086e091209dc0b70f7e0fac36d82111022211409380b10c2607646b2820d121d02de05b82b9009502de309816b024e1b6ca9280b110221fcc05b8109239e243a05bc16b024e1b6ca9288111016474c05887b70096168405b809109ca17e409d8d331a865e8c0cb83e701a2034c19d8882827705ac309804b016e024409386db2a4a2044422880b23a602c409d81d9032e1ff4ba88d0c816f05ac09386db2a4a20344688811108a1fcc405885701621edc309804b086e01ec36981d9019a34cc2d080b1052e0b5407e890f00ea085c0cd8281016e3ecc19f83630dc20dec1c084f71a8634343b0831a83b30a9c36e8281121d05ae15d804a80b32f3cba88d248097016450d804b00b205ac084802d2396012c34f8059075e049a0b5c1d900961a7c2fb80590c2605ac92181370bba15a430c88db10fa0cd4487416b83b20f2c02c812703b605ac18341db824e17843df81db1ac905ae2f0861300b2012c34f86f701b605aa0ecc04b0d3e17dc16f805903b207d4921984d311e472c38e8d3283b3016409381d91a66285440589152eb6350a0ecc0590f6e049c025869f0bee0b7c0fa830500961bdc02c869f0b42036c382838700f619cc4f2828f01161d0a0b5c3f1015259bc03d856f02d60214487404b80b2012c50d41af86820ca2092c5f70809012e02c86db035e012c09283cb0f7e016408485bb069e03741cb887910ee21ec0cb87f3000a232c0ec8a1f026d076608480a100f6020c2bd9867127a03ec0a480a901a637b2092c04b035e016408481f5024a133c09b4125805a028414c807a81431b4c26a8673083a1674092848900d210f485889b52f35012e0ec87bf035e016402589871aca080c09b83cb04d2036c3aa88150fda1fcc2b485751092245443c829d099a028419a83411069080e78381970f7e04b42d082ab1a4a0d04bd382e710f1012e0ec87bf00b2184c06d804b1a4a0d04bd38873109211cc487404b80b206bc025819708c604dc2ee80db03b20b541b18777012254bc13885690b52370c055807b119e234421a88491c4e38ac252404b83b20ecc02c861300960d3448741d980b207d435c81f507b21ea413483b3035e0164101819708c610ec3828b31311e0e74425877707060762101d74903eb01646a141db8166036c1f841af80b21b6c4e381268337424c7d8872704be3eca02cc059033600b4549836b05aa1ef45f681af077a0af4a4a9801188a278c65141af857a016458c8bed033600b4549836b017a0b543de80cd188a085ca8480b1035e203c04888550eee1654651820706861cec1058fb0835f01645f68c45042e066c0168a93017a0b54a8480b11022203c40687f3108a21544688437196a1b4cc5e873b28e653147d9825f01f901660cd802d05aa01640d783bd057a60040fa8ac5150a29ec05a821706fa3e6c43592d703b507d60d7824700b106be15e819b00b200b412c8ac514a62854b4083aa80b30af40cd802d05aa1ef402c81af150a0daca7395e507ba1fd41dd41af833600b40d78ac51e0e299a0d7c059077a066c16a87bd06d6539caf283dd30021fd40d78b73126a2ea20d7c1c713e63c1c40c82031ac901660cd8059035e0244003819b00b206bc04880cd06d61ddc36b81f516e62ea409c820f84660d0c7dd41f5838e27cc783881903ea080e4c18d1880b32e1c16a89f31032203402c8c7e835f60d41d98269035e2b845b98139041e54220d7c1831e0e2d4a0cdc203035e31140cd85f3077a0b5415b8bed042e08fc13d939d048e489c46c8a93017602042348f04847f080c0d78b9517da0b540cd83bd0be60adc10b823f05d22a4a11fc19b0f7a539c91383c701525b22101d1cb033506be0cd85f3077a0b5415b81af04f64e7491388d9012202a405d8469048e0df443582031392076c3938c61046642a2101ca7b000615c4b9d95170155076e10b89351e0a020455741af85aa066c1de85f3056e) (q (ReplayFast.packedGroup 6 0x186c3b7898d1989014e0858109003600c405c80bf137221ec465802d0022285c02980a11969014e008801b12f60fda018c01100622a4c00d869f00a500c6008801b016e047c0188a492a420af453f411f802202dc5498247017102de08580b7021204942f0811e824b004458c411f817209d405f4109802232ba05bc011021202dc54941098022042c08f8109151d047e008801b00a6472c65c8caf1986006c05c80bf075a00442b4835b0409042e0088cce821302e405f801115160eb454a83cf0bba17ec00d8e988023006c357801081ef058436340df81422afa012d5e30509004600880b9017e006c01280df16ca3e04062c69f0189037e016801b04f6489c04880a90ae225e2062d5211925012e1f085f3077a489c9ce88d9134d009600880b9017e006c0258025002200b40c280b9017e006c6a1867d014b21ec46580a101bd012e6a1867d10ea2034a9e8b64804b004405c80bf0bf2350c6b583cb0bba02f2008c02515ae006c029869f0bee00441e58b650bc26202008c01b00a61a7c2fb80b90022350c5b285e1009605841af952f01a616840978e82809730f405c80bf003621ac692828304660862008c01b00a61a7c2fb80b9017e2d946b585690021009601280b715ad009605c80250036472c0528ad6804b02e405f801b009624b404885f70c3a236c43e8025075a382a012c01b1a86009456b40bd875a042a05cc0b9172a006c35780b9179d02de00d80b6817302e405e80c481a3052c00d8b1b1f022a52062c01b1632333c2f08e64817b006c05c802107ae006c5b285e10c9102e606880b9017a0314048804b01ee0f6c050801b152625b465a40f78172333a062cccf018e2a4a05ec01b018a579405e821b0c9102e6068801b01721a7c0488053009627cc8e988cf0142008406fc01b12ea187a05cc0d1003602e402989f323a6233cc5b802101be02846a940b9857a03448e580b901ee037a05cc01b005a0f0c1eb85fd082e02a44f9874701ae042440e91d329165a9442688cf316e02e473a82a512ae0dcc1d6891b053902e61e18417017216840968d071a4e056c432851702c9042600d87471ac9034600d810901a225ec732410b8036257a068c0d10213333c1eb8d6b0036042a07bc01b0041037e00d802d158e1d1c54a40d180361aba063c01b13a5031600d886f00a501661c68058818733c4b5c8b26816f490c02940ab871e4e1a03dc0a9018202ec32280f88097006c00382df00a5011e00d80532a422a12018c01b004b0af4029401b804a1ef402582f3003a00c41778137035e006c0cb80bf02d617e4012804b05e6007400d8197017e0f9c05a804700f616a40bf81270ba2049406980d1012100c6012804b05e600741b4801b032e02fc1f382b9049a1b6c09385f92a4a02c440880c30fe6159c084809101a2034c07b80c6803717f4012804b0f7a0bcc00e8031035e0bbc2ef813701be02ac048869f0036165436d80b7016a047c2ba807b0da603640629750823f009402582f301be00740558091003602dc1e98031035e1a7c36d80b50b2a177c1b485fd0186186439e812711aa052409587f32bb606fa055c0df004a02ac0b540df804a00c40d785df00960bcc00e83690296037c084826c80630094018811f02d70ae436d411f8062009402582f3003a0da43de80ab01225c744b58595026e0bb41fe811f0aea01ec36984d508e21e8a08fc02500960bcc00e896b026e1774018801b016e0f4c2ca83690bfa030c30c873d024e23540a483c10be604ac3f981bf03d601dc4df40ab804a012c179801d06d202ac084c02500960bcc3de856f0ad201ec0c88136815714b4012804b05e600742fe87bd0186049c1e082250d5202dc11b82e48063009402582f3003a17f43de814b01be00c44f991d3119e042436d91cb113e049c05581368213009402582f301be052c00e818312a65a1c09340c59cce2072055c56903e5009615e804b01560aec05f8025006204243de80c5170e012c05582bb017e04245708025077200c43de86a9046e0d940a580df04d2549405883b7102220343f9884511a209fc21b8215023e2edc32086d329e22dccaed8f1e823f02ac3de819e821302ac00e8109057a0b32084c109057a2c3402587bd01560ee400e8365276a052c4f991d3119e037c01886a9046e10dc084881b0fba31dc3208759023e31840aa955d190d047e055801d00961ef41dc8365276a052c4f991d3119e037c01886a9046e10dc0848c77317a1d442d486d30c820fe4511816b09aa047a0b5c59713e5047e3d7840d0e56561436c410980961ef405583b9003a0d949da814b13e6207442680d707ae00c406f81ed04ee09a40c1829d046203143548b5b0ad20424599868b15ed04261ee8d9913462682062c365077204aca72945f01da06e41ca97728157012c062804b059e17f402580ab15461f845fe40ab809602ac062c11f00962e72055c04b015607b4025836b0f7a09dc0628b27077a238caf282bb07ba1fd40a58bfd3002035c6bf84ed00ee1b4c38d89572df624e2062c04b2a4a202c8e981dc81570af462a401180225e52028c3e700a20a2c0fe4059887a07a2023c0470581012e02c816b026e012c08486130bf20314487404b8c2605ac487816b033616a43698059026e012c0ec812702fe065c055869f03b61b6a055c16b0096) (ReplayFast.packedGroup 6 0x1e6c0d592b908963ccc15a848d09fe11242118d68816f4b0c11493e128d24b44c5882491f9a3b847df86df1fbd02961a08980813f000c1e782411796004600180112d4d01f615c800880f7000c6b8400980f653fc0048c99004b01eca7f8009004a140c1de94e907ba340c5ce81f719ad009603d874100f653fc0048b9d004a338203dc00900e7014c02cc003013d014e0018cfe808f4e4c1008031871658c2014c0030052348a016c26909d5002600487410006332c0048741000600246b8802d191e09a401885f301b63ac43ac87611a420f940b0836301ee0cdc508880700b100c60018d71005a508c647402d800618043d491cb248635846b484dd0bc65d6c6aa849511420e1443440299146345a012c3cd0c060faca2d80a923920afa004c009004a2e543e185a725961f5c31b8cb50b8e03ac06c84d705523fec2b58cc2804b000c6658009804a00243e185a725961f5c31b8bb70b8e03ac06d84d705522efc0168bc28013002401283cb075a0b5429681850c06035c73a80310f7a0cfc1a680eb0b4e4b2c3eb86370b8e135c3938721055251644478ffd06ee3ffc014866f236a3fda018c3cb2c0e582a016c91f082615ac8074025800600241e58bcb2c1600468e9887306fe30e2004c00300121ea43008011077a57940128ccb19862e543e480d909ba071ca2f8ca303de2084ade92ab09ae32f2012c00900220ef401287c928be00b45d4870501de2dca016c3bd0f92517c15e81f718c25f8c4368d18804b000c1de8bcb01ae071c15e8c8f0f8a517c69089831351004600480112396007426b8c6d29761ef48f18cae803b000c69f401180122ec46578d330022490c3ae401b84d23ac2008cd330a6e34da004c0030012350c4368d708013000c00487bd1a860ef4af2945f1ae22f3c6678d651ad63494a3381c70c06035c26e81ef0152206441088992b7a101c96594d08013000c2ff80eb1a860ef4af28d71179e35946b585390f92071c24a85e309ba3764a2f886913523492003c5a10039000e00d800300620022001c0110576000c0128007006200b41588c54805b000c0188007003606ca001c00700062c9a012c0250006001c00d8b2919c62a942f0807b07ed001e003802d0bc2006c029869f008e28c4a9e4053802215c415c8046805b00b401280070ace000c0088a530ae215dc2bd809116b62d2420e97570e9e1d2426a83fd2a26051c24f402d804a014c039801b005a1a6c5624073805a000c5294053804a001c039801b15ae15c4062401d86c601f2003c01b000e009402985fb003a178430d88d1101a54f42fd801b0bc2186c4678923155e548ca40869f1509007602980110576009400e405380a6001c01280730bc2006c6a18ad70bb63492003c0530036001c2fd8025016e02942f085fb0036186c468880d2a7a2ae205bc025000e0076001801b016e00742b28222816f000c5a040a5879e360203ec16102620482003c01b00e6009403e869f0122001ca988dfd179d01f600d8f8115ad01ce0018b64803b0f3c1d685fb0036437a003c00300362d0c0d18c6e8007000c00381f1005a0294039801d000e07c400882b900fa0f3c001801b0c3e236c43e95ed2e022f42052c07d003a001c00882b9000607c467c8c550bba18c200ec0110576007203ec007000607c4681407b91b621f4af68bfe80e715ec0508ce8803b000c00381f119c1000e00d801d00fa17ec00389b910e6248ca5c875910f6232c008802d00f602dc00195c70c3e02442b384e50c1e4bf4039832105e2066203ec007005a000c00e834f030a006c052836e80f7006c003802d003a01ec4dc887b1196285c001807d01422eda03dc003000e00b403e801d069e006c1b7887b1196285c0508bb88007001c0168011017202fc048801b003a0ae405e85fb137221ec4658a171ba621e43f983e703e2321c6a583f709aa01ec0738002817f007400380bd137221ec465801b2b8d02f61a785f9003635acc388dd281730074003807d179e277c2fd83cf017a2f0a05bc0e12d8d01f600e801b000e0d3c1d689b32a8d007600882bb003a001c01681cd003602e405088371a5615ec05b8d3b09ca161c30f88cf11a6474c00297a31762183caa092691a1a125c1a28a1900f902de00380b9005a0284695857b00220ae4636801d03e206142968083018e2ec405b8c148173001c00e85fb003634dc2bb81171ba6234c00286ef182902debf98097086a0d4410b80e2803b014c6a14007804a0074551801b017202dc2fd80bf004a2abc3e58873124652e43ac825310f6232c43c87f323a6024400381cd0022187430f811b0ace20dcbd18a6707ce183c03d926900e6126423e40bf806202e405b83cf0bf6009400d8a852e0221cc43d91d31246232ca5c8025016e006c3ac85fb0c3a187c08d8567017e0244bd1821314cd02fe01280b70036191c56298b701bd02e60128053157102de0128ad680a70aec008403185720042012c01100360b5a008c01b017202fc0088031004a014c7c0869f04dd014e09280258172014c018802d002202fc00d83bd0be64e74912802511b202ec048846902163c9c3e2837d1e3a02045f140538062004405c80bf00a602dc08489b910ea2034a9e8b18816f014c0188185002202e405f801b01a232c46648b1b0bc254f433b85f9101a62a446881751ba6))) (q (ReplayFast.packedGroup 6 0x588415e82bb2c4616f4b19939d020a564c145922508d2140c11b8d9500960884a3780a1042e006408540ab877a0f842818091013e0df40369621057a0aecb1185bd2c6607ec9ce8105051602ac03882451fe1007e048809f06fa01b4b1082bd05160aec1f08503077a588c2de81fb244a4e74b19811b08d2041405580db00e2099c00f813080db44a406982bd05760df4048809f0a0607d403682290366000c00d824083eb0ef489482bd07c208042de963101a60aec1be8091013e140c0fa821103361c1412691e304d20a8c3de884f114a3654738804b0142081a036d12907c20aec10085bd244a4acc036892906fa02442818153053a1ef414782a10122054c1f082010bea0af428187611e4e520449387dd23fa060ca1791e303b9060e8f18182854302440a983e1040217d415d8503023607c63b08f2729020884493942f0fba47f40f8429d8122054c89483e1057608042de9225256601b449480d30c0a0af41be8503315e0cfc147829902d602041b3816b046e51bc11082171de90a3e133828f02610a663b087051d620e04952428f81023bda145c37d0122027c1f083bd203a2364894837104010a1e09688a302d50a1615e801c85070ec40e280b105b2014a140c4d3044509f62408043085d09d622d922310fd09c6879853121b509be0c281d52f7d000e00188de84db000c5ac4267800627aa067c003019d098e00185ca8397000c0e5425f80065eda12cc0031e69093600196fe848f000cb1c424580061eca120c003150508fe0018a38846f000c621422f80062e4a114c003152108960018cca8447000c6b0421b80062d8210cc0030af9085600185808427000c3e0421180063282105c00319a9081e0018d10840b000c6854203800634820fac0031a4507ce0018ac883e3000c66041ef800635a20f5c0031779079e0018b9a83bf000c69841dd8006314a0edc00319dd07660018aa0837f000c67b41b98006337a0dac0031a0106ce0018ad4835f000c52841a380062b4a0cdc00318bd06660018b84832f000c63e4191800631aa0c1c003190905fe0018a7882eb000c5fd416b80062faa0b4c00317b905960018b7082bf000c609415d800630e20adc003167d052e0018b62828f000c5a8413780062c92098c003187504be0018af4825b000c612412b80063072094c0031975049e0018b16824b000c65641218006350208fc003179904760018d628237000c666410b800632ca084c00318e903de5a080b31a6503b60058017036a162a073c5ed23ee0272071c50708a6067206fc7ad0f5e0b1a068c3b126aa5cd205dc0bb15ca02d457740bb816202cc5eb4029800600a465040a78bda56d204ec09f0122165404e800300fa34fa018c09f012254b4018952880fb027c0488595013a027c048807d050e01f404f80910b2a029c096968909ca079ca83949301ee5d8c1c680490176037c18a815d00d203443bc9718814f000c5e58003302a4b7407387bd01c61b4407680a72add039e00180e681ef03bc0018c8f1ae2253c6b040ef80062f2a076c5950ede0d8c0b4877707c61e7c169875681cf5a9c8e988732e02323a071c003302a1ef475080a701c2575443991d32d4e2f2a070c003191d037ebf481bb272e02ec0ae40ab8be610f401380ab03d103462f8812d09ca541c2c4862f139e25a40de81670879031e25a9436817b000c63597ff19bd02be00189d880fb0af401ac2b9013e024401a87590ede01f43a08003199635c43d996e680fb027c048859500fa027630587fe80fb027c04880350ede208c2ca80eb015e01f419f80c680fb000c04f809102ba03ac0e0961f180e029405e4035813e024404e80eb013e02444118595015e05744e88035013e024404e8823015e0574b8c859513a2543c1e183f500fa164c03481c1067e1ff4063c01d014b000c05240c58006354205ec003195a2ebc6858c1301ae401a053c0032f8d02960288bca80fb04a408e80a680a3000c67f8d2113660ca2004c07d00a253749ea986f14420da40048225025614b40769745037a00f49e1409f80a253fc02c405180120144a7580510b4e410c02880a50bda027c03e885f0f864b2c3eb85c70bea0aa46788d0318aa2e746748cf9079e02d405e40a580a20024a7580510b4e17b442f87c301721f5c31b85c70bea135c154891f00fa027c06280c701a2037c5e180a51a39037e3d484dd0ad6037c5c38bbf092a104c05a85e31d0a1f5206fc56b014a244c68c40d1976e08bc68940c580fa027c02887c301721f5c2e385a70c6e135c154891f0bea17b442f8363018a355c6438bc3129e35aa062c4dd018a15ac85e90cb069a104c61340c5a9a22edc6a38d532f46071caff409f80a21f0c05c87d70b8e169c31b84d7055217b442f809f1a1a34cc69b8bb11a56031424a815501b254aa04fc0510f8602e43eb85c70b4e18dc26b82a9123e14b41b1809f1a6634dc69580c5086a104c8b040c79a4a08bc5e740c59a5615ac69b40bf8ed23a7205ec5e3128502e62d2827c80a3000c67f80090576014205bc9b306fd027e22186ab06ed014600180090a5a061403d801d075a027c69082c306821d840528bcb03be09341f38c8f1ac202d44dd87bd1872085c05b909309b616a436980510292057c0ac88d710b2216c4208853124e531413f82e32fee1cec13386fb061e) (q (ReplayFast.packedGroup 6 0x2eda103c3cf018a183412987bd157e0d3c14c8b49040e03461e780c50de603446a542079a8e02cc1034299818a17b40098941290a32d4689809101b60a62129c0c5157e0acc5a489411a26094c4a6809085670f3c1a780c50c1a27ec74a82b19a8e1bcc6a541778b1a27e20b9c79f02ee1e8a011c9b1101621cc55f83cd04c6344ca7f8b4907620fccb5c87bd0a12169c1768d4702e6575c01186610ed20b72155d6b91a8d0aa60cf8d1302fa5daa061c3b107da21d440680c32b725e546ab4133885210bc09995d6854f2c6417e8b2684db110c32d8659249e005400b89c48313062c067402d881e062401641f3869633420ecc1cb053e2f54ba48be6822b03341188141022906be0d7835306a206e20d7c15f069e05d208acf93022a06bc0ec811903e504561368115026d0a7e5c78bb517725f8c5bf429d854e555201ad4ff00690a3e21698fd08550996994825511e1098616583dd0f7508be11796b5023d091e1dc864c848b04bc0ba895b0259080e15e80cd1f25071e3e480b882e3163c0dd414f829e06e41d88136829f0eb41da815a814b076c0da81dc813303341188f9e80fb1044bba4051829e068c0ae80a50576080c03e80ef00b2014c1a1805080fb0164029807b07aa0aec00e807d075a07ec10d887310ea1bfc42b880d03de5ae4111817106f25ee40a48098814b053c0d1815d044a0914052836b040601640298343038e03bc43590a2838f05741128245014a0dac10183d100b2014c1a182c3038e0be406b83790dae0af472980e12fc2212c23940a584060f4402c805306860b0c00e807d075a086c37f81fb051e07bc43985a110ae0c640a480a50eb25fd41bc876100f5049606d812484630a841548196829f053c118801d057208fe0708239815a0572118c07b003a016402983ad04060d241e4822507da21cc42482451d65053e0a7823101dd07160e280b104d25eba118c20300b2014c1a2800304360ed408981c5057a038414e82bb044a09a4380821702b9081615480b5000607aa0a7c20500f60aec101814f07a6016402982c3068a1d7c40d885b048a0c62105c79d0aa21e92102c205003a01641a4805180a20072071c0e303b9081610281ed00b2082c12389b301b908863048238832b016450a81b8813316841f38098829b5824b244103a0b2061c81240f5832a0a7c68a40d581020354b688878815b035443c87f30e1602b411140d580b2053402940ad80b2014c07a80ef042e09dc040834f07d6473c07d80a9013602c405680d301b60354509821b020620f443c814d81ba04461e7807a820708941f385f301020614029826504c21af434e823102060db438c84d5056a25141c782b6820708fc1869747047613540488831018a01ec30087cf086a15cc1628111029a138c29f81031175004600e807b079e01640088052841b0ae400e8059013a086c07080b101c2014c1b1815d069a0fba0dac221013a08340dc81372bc20f3c0da420d813a007410d820d02b9088600e8073069a05720b5c16b04420d3409242a9816a02c40a342a784ee0a840588b44854b2394308804d23ad0a8e4448632837f45448a984531e7904860df812507b204820dfc3cf0796046a06fc6cb0da2037a08ac115037d0a8605980b516190a763d4807a84eb13f413a428f916e54fc19a428b825e02cc0964287850e44ec1279120850f097412b911084ff11d49c5427b8b7e4fd2133c51913f900be973802f085d09361a38aa7153109062978531211108de1c596be8467521c0144229a0ba061c8154195853e053c5dd418f831e0d4c1a58d06831f303c1a48c048317063c0c58187032a416a0c5cf1103163bca108c5c1273d081e1d884f283f70f2416441f5877a192a0f8c5a70f49038e0f880e1170e4b2c3e182d5030a038c2cc85e928f651e431b85c709ae02440a881f5064e392c966846e83eb0334586905b1f3215ccaa940e3961a0b540c28141190e044c96585e52f2a202c40791d31162001445681fb2052163410381f517b6180c0a884dd01c614fa103cc79131231ca0fdd2cb0af25e8c63c41f586a236d20f8c0e10c1a209c30681f125960b540c281410ace2c340898e9b019a07d42bc8c8683eb362463841f1961a07c4070858d0b4616640fa8c6d0122579c06998e702921fec63b8c7f2d52321a0fac5990b460d3c64383b51bd6020c63b41f1961a044c16a818520520504070860d104d06ce3e38d94811f0f741b083b90596217404794148307182c3e485eb0c5105bea2f835f071a272a09ecd7f24f24b52082d7a102de35fa055c0fd237a075a051c12702d608a404080590442044c1a890211e125e0409e40a191c202c4589406d87ae035c4eb960a805b103c7798193203500a66ee8d8b030e37da00fc3b304d2085c421827e8007000c281807a8007000c281801985760892001c2970006270c06983e10c1e0804235827b2a62578c28183bd039a5824b1196790146078c0f492b70b860bac1ff87bd0052257411982868007140c048809f06fa0aec15e8019045206cc001802d0481006600f83e10576024404f837d00da5884b1185f50292140c00c87bd014207c410840a180321ef400f82bd06fa0244281870523c6066c79388b903ba50bc0c140198a060aec055804b01020062025c0db02d5006606d83bd07c2024404f837d00da) (ReplayFast.packedGroup 6 0x1f241b592ab0b4e1c9c7d287a31f4e08840c48fa1088e3b3a0f6c185012e020c767419f84ca262440d800502a207b4082c185057a0aec3e492cb012e020c1268ef31e2206840ce817d064e166419f819f0816089c08292d484cb027c0858151259604ec04b80831de5098e3589894836f007c86441b19afe51dc96a41ab84c606ac0db81b120864b2c132429993a2527a138c27121b643cc10290cc84cb1f0c137938b012210643bc8783082a09944c8827084fb010c147427184e2088412990c684e3436410390ca84df527c2df89d1088e2daa133c60b0abe1bc42df863284cb09c482e426386c6014210ac44d0429002622e800884c3117c004425388b60022042c085001101fe03f8008849b15cc004424188b20022117c4570011088622a8008843f114c004420788a20022102c44f00110626230800882e706240b9406d859601b2101c69d04c907ee1ac8260832b5ae40ca40ed878603b20d4c1a904cd009614b802483ef62a416841e78aae14d20ecc68504f9072e1a9834f06922fc20dfc347049a29c20ddc68513fd06ce059822283334bf427284b083130904840853b235105ce83c91890a66465209dc003132e07d40be413381b2036c5b4412b8c160a8a041c0830011047e0488003061a05f4085815100060aecb91410b819e135c08f810b061a033c8e580030bda0aec39f80eb131602440be8fe90ec2055452b801b14b1047e067800314d2042c18685ed0f8e5214048817d02aa0aec26b80d901d63fa2085c0cf2396000c2f682bb0f921cfc26b898b012207d45588a8115122974134870513de213c07288a5021339c400440a181420a8461f402f8c7200ba073c1c30302033a062c1bb0311030e0df80088113000446e942b095249a2043c435001101b61ae98a480bf021c00440398916200c0044023855a002200fc4130011004e0cc8013033e1ef400c91e3023d004e00c819903ce02bc1d983bd002653ec41f8923292a0a5c3de822e802702a491382048013004c062801f004600245a481b30a8233a4bca8d4a803f00e4674801f004600245a483b50226075c15e80b118ed007e00f8abe807300e46a5802300122d2400f8abf00be0af463b40398072067c3e380c4807303143e380c528f2344c5db8d530772353c3b083671ab64ed465a40238046202c8e9801f00722a6c00f80c50366039a01cc02319d2202c8e9803902120d9c06281b30a5a1f1c00f8b6d033e2e8415440398072024403680c50f8e008c40887f300122d24a4285eb057a27048e78bf480db0314405891503662ee403c87ab176a5d6c5c740399016474c048803900da344a01cc0c50b1a1f1c1b0876f0f46022426080390d5a0aecb3b40898ede03143e380231016474c67587330292022406141099312354a073ca5f2f462b02068c4fb0f45030e30583610b1a1dbc2b0950f13a2174c0b9402380122d2406180231a96007c55f82d506c209bc1a88c1e8187202c8e980c50a82094c6a940239016474c062801f1a262afc0118541176e01b63af8d528047007c55f834500122d2408983b505aa03146a5814111f6353c03c8d4700122d24059820280431baca7d401f818a169c95587c506d626ac00f80c525560dac00482bd05761c6426b872728e60a740668f9b1f4e3e7c7d4825b03961c145f3401f8f8a03142d392ab06d60ee40d994e5033e0e541ef82bd09ae1c9c176965b03b21e8ca7884ed2de20bfc020968a8013004c01085f3273a043c91280a90012472c0848263077a1f1415d9495021604ac68983430586007a004c013000600842f9948303ea1f1c8e58d13290a02446a980090ec200ac12480230c6e1e143c094c307be025cb2c92d517ce2f545b6870500d9008e26b80208027004c6954021802634ac062800328ce02a415d82bd053e00844598cb68043354c06282bd00060aec14f87c90bda07d4a428d1303ee0242009cd53183e004c63b9207018a0fac01080e71692008c5db860d2932030cab98d12804700840c2801318ee481c1e796a72e92474c65a88732baa0dfc0fd833f004633a2010c01318ee0f3c55f83532baa21cc8e98253002631dc1e78abf06a6575443a880d10e622c40408097018a18340618b490bda008490b813a81870314aa195d30561008606287c30bda50bc4858d4b290a344c10f8090802703141f580130f7a00845db8c1f01862d2401a8abf06a60a62061c3b1018a00845db860d079e04cc55f835301a2030c1f64133876203140108bb70c1a52642d38d131d3607ec061d20905550086061801319d20efc3de83cf018a0ae465a96291032474c406887300422d248fd96b907da351c19f86f709ae307c1a981fb157e344c2d3877705da631c354813280430ae465a860907d6031401a8abf0fc2307a009c013176e182401091fb056900860098bb7018633a441b80c507d6073401a8abf004232d48fc82211a2500860098021176d004e06282071a8e0acc5a48013114632d2159c2071a8e0f3cb624207a3960ae48fd855d1969030e06183eb018a081c0738b4905662edc3e182b6856b39d415a42b7818a5264aef8d1313d2352a061c3eb018a081c0738b4905aa0f3c3de82b3176e5264aef87fb1a260d0406142b385660ad615c8cb4856758a48e98873066a307a103c207176e0f3cb5391d310e60dfc60f4253af46)))) (q (q (ReplayFast.packedGroup 6 0x4c00c81830122099400dc0b50026006437182bb0036262c0998081012a060c04892cb012e07d409d8ef302a6023a04ac01b0026006437180b50576135c3e482bd0c6e08440578095012e5c5423f9234812b04cc0699133312604f41fd8799292a385c4e4408f81b62e2a00dc0130032025400980190dc60aec05a8021057a14b45ce8bcf172a2e1c00d87590ec2023c5d440bb82fa0c9c95e8df881730ee405a80130032135c37185eb057a0aec1ee82cb011e08ac20684be816b004c4368018815f4fac9d88293245d02560c180908043004c00c86e3057a0aec057802103ea31845d48ca32e923492010c2bb057a004c00c86e309ae4aac057802100f2024416a9811016a02540cf8cce816b0b545708b73170e28745d48113042e0d441b0903326de3ec204ac2bb057a004c00c86e309ae4aac01080790122054404a98128043299c0858a7b150a2a4c5298217076602c40108ad6815f004c00c80790122135c95586e3057602bc00980190dc601e426b92ab057a0b54c0882bb061a05f40488153017602d416a80b9054e035c08f40bb97da397c62240b5815e0d140a981130172180c1e980b5218202045f640b996e6397c5c340b587a2044c1da82c305f237045ef85b3038902be5338a7b05f22a4a04ac81b000a0412012c085010605fa00cc073057a004c07083b302ba085c00c82bb004a0b5404a94fb108e470c41f91d300a202bc10d98a30b5a4154077952f2e3604e2057c65d00a1025605480b1244e086a012c0e102ba00640d18081004a000c07780d700b2014c10b83b329ea03ccb4994fa804b068c10d80b10231004e0578059015e006404a82bd004a004c15080cd05761f1405c80b502b902e60b480e303ba033c1b5816f10d6083c0cd40b580a6085c09c40af812a0af40128013019a02bc05a80b92596020c95580ce81730a8476c40b5812a136401282bd0026033415081ed019e579c15d96092fa607e43e483e129ca051426c85a706d65a2a057d5e7057602bc26c814c815f639caf387c9057618dc0d6935e812b0af40128013019a0aec04a811d0f9202d405d80b9028e0a8409980af1f065634a28872a828f047405d80b9016a025415e802500260a8406682bb0e4e136409980971f06513c3488164817702d408e82bd004a004c15080cd057603ac09980bb1d9902d608e82bd004a004c15080cd016a3b3c15e8147023a5144a27869102b205963e481ab03e105669658096828f047405a8095057a009400982a1019a3b4405c81471f6206ac04b84d9212502e63e482bb2df202e4b7d4147812a0af401280130542033408e80b51da21f247dc82bb1f06424c38c87271f6a3ecc29c82550f623ebcb4b8fb6823b025415e802500260a8406682bb0032047402c81399f365194a3493e11f3a3e9c12b8ece823b04bc17d8168815f04cc15087191f15025605782bd004a004c15080cd057603ac099811d01763b347c582bd019a1f241f5872709b23e3c04b81ab030a3e1404a8f7f0b4e1e947c6938d04a63e1a05dc13301d60a840668f8b0e4e136405d8f8e823b006402c816504b2091205dc08309b606241208261019e3e347c48f870b36163c41640af857a009400982a1019a0aec05780b5017604e40a38097023a3b7438c825101d63b7c7698ecd0992111476b4147804a0aec15e8013019a0a8405787c9016a02ec09c84d91db23f4cb7c825104b63e2c7de8fc310e2448c4aa8538827302d43e482bd004a004c15080cd0e4e04741258ed8823b025c76c40bb804a02bc00982bd05420af40668226816b1f2404080850172033a057c2bd00b202bc009801901ae009415080cd05765eca009c0bb00b200641de8003004a0af415d980101b6004c07583d70c0e3fbc7fc888f28b21c9c05a8ffd04ba05a205dc0bb0f92028406782bd0576000ca3392b101b6051c7fc84d9010502ee3e480a1019e0af4a3382bb00064ac45ca80a91166036414e8bee814317b415440138006004c0284025857602ec00180eb0142036c01280cf057a04e40408147032e04740f5414783aa519a08ec025019e0af405080bb000604e404080db27025d2440e87f301e602a4a33811c82732f5c0a38b6e8177009406782bd019a04e405d829f0259051eba48c2882730af40508025019e051c0ac81390c0e1f820acc147057603ac15e80cd193e02820a3c147057a31fa0a3c02505760af405080cf028e579c9af80cd01023b3c06d8269016203ec3f6884916622d520a3c1970462051c08cc3b700e6044c10b8a00804b0af4012819700b2076c096821701420aec06d811900060ef4c0080eb1fdd046605082bd004a065c02c81db076604b410b8269046253ec41f884916620472012c0a1057a0aec3e48025019a0a8c05d80db2f662bbc15e80cd038e1f2415d81f92bce639caf1815907c201bc611960901225394c7d808717ee04647ca42a3838e0aec04282a32bce578c1f0806f2c120244b2480871e190a8e15e80a10f92009406682bb01d60a8c09c80db1f161c647c8870517810a8e0508607111d00962f680250545028615e82bb00322fa43e480a11626000ca3385ed172203ac06c829d02160aa604f82a3a93e024214ec1850102075696b8ee28143075414e80cf057a0aec05080cd00320a7e0f684d91f450a7615e82bb0142033400c8227838e) (q (ReplayFast.packedGroup 6 0x57437f801c80230044077400380620164001401fad420572001c03d009600f4023801f0be6472c18e8003006200d404b80251e0a02f43948f1d0132243a01ec047006200d401e8063812e0094787403d803e00d403e800306da0f9401e85f30da656a49648063272e0fd4060838d090e197c0c585c70f0a043419e88070879018e00f803500fa000c1b683e5007a1b4cad4806303fa44cc06092b680c7007c018803500fa000c1b683e5007a1b4c2f991cb063a0afc15789c902b900f600f803d272e0554031852a80fb000c0188047035e42ea023c031034600d6001809c80631fec00fc003003e011c01a85ed0061011e00f80030299007e023805902a6011c4cd801f02721e64965894d1d5202d492f80e2803f183402383c128c6029c0918003026a242c0a282bf10ca5c3c1468153285e01f406781b130ea4b2c9508083003e30ba03ec0d300fa033c00180471216063c0a992cb01063c22069c07d02a6011c05382f5121604d409183c128c617b430687c3028a18cc3cc8c270296272203ec059008f033c023807d01d2054c30680030152047c1f2882f0cca4bd4100838d03c2266c02480d30292159c07987f1000a068419f80ec823f0db478480818396047a03ec051019e000c0d7804700fa0564784808102b905662899527120101f61f28047019e00f40ae808100fa3c3a01ec513007a4f8c0fe40ed830254c42f686250b461f0c69487eb00eb1c9c05a404780ea4a548e480470c1a17b46f880d30292043c06780e91336159c0ce96d1101103a6965808280eb01d41e181e30b1617c4bed80ed2e1601f489982b901d101d600180cf057e0f9c03e815501a601d20aad1d903fa16f40f2832d2265011e2f6860d008d054e0a98065065a240494a41538c1a4e4c100806307165c2a0a5d4252b0607fa052c0a5043504be09790c8828f0c4c015408f8d4a023a098c13122d904f62a99490826f1ef431588948263460c10f8f64825f3c3c10f90d681bb27fc28880158c9e037400a9248825b43d478a8189001208bc87e90cf095a4372094d1511e7a09848ab40e581ca110a093c21f20e904968348f01049e41b208dc2611ec9044e089811b044209047b5411b9eb206248c541158f36105412489fe82273dcc8d3822f2321042e0858f6b1e9a094c7b9410b821645d40c4917a8217098400491a681f303e47ac8f6b040a3d3207cc0f922ea08bc8b240f98012087c8c540e39b864e4a06ec651084a126a06cc0d91e1d0356214868f030a020c4c894370d2609e40a08ecf25a602cc59340d19e22088478640ad9e26042c78840ab8b7a16fc06840a5822601ca051d0d72192081c873407d8096136a03bc0130146012c36980590436053c11184950bce02ccadc88110fe6226c07e84a700ee01f2051c013019e01640a7815d0436088c0298081022602cc0554075803a03540ae404b8026136402c84d50096007403a82b9013a08fc0674099815a038203ac4d900b21354025809d019e0074090809900ea088a04cc0dd00a501d64398879122a1fcc03a975b044901d608d96350261012e26c84d50446136426a80750096026402c80a3025e04dc0528127066a21cc48a975b0295029626c805909aa01d40258099014606d415c8b0c8147016419f814f2b72203443a83ed06c6097a04cc05902be077c0ad80a501660ae4051404b89b21354025809903be02cc0ad409989b2135411184d909aa012c02c828b016608c409b834d029e052c1e783ed10e62454bad82b9024d012e03a84d900b2135402580a5013204b40da8168814b06440da81de8133136402c84d500ea012c052834d0131012e26c805909aa012c15c80a302b604dc093973b2c820cd2051c0590146077c0dc81250bce0fc2051c059029e028c3f980f90242038c43a880d032a036c09440e387da5cec0b540a3902221e40ca81db066a04a2025c059025a05d409785e707e20ae4025407589b2016426a80cf035e01d404c82b901463e7c41c80c9051a4acc09e804b1fe5028e05180cf05160204784935f129101d626c84d50da601d407181b30435038e02c836d019e053c071883902ba02046c68d8b051a0a4414483251391038e3948fad121e086c040814700e501d626c805909aa033c0668231022a038c2ce872900ea3eb47cd890f015a02f20a6c0590139051e08980aa828b0ae426f816d1d8504ee09d81450a6614ec80841459fd63f9a09dd013202e14c47f64139a7061e5c3f5401f803e3c2a099c739058d047e0df811f18020d145f9411f954e07ca08ecf7704a63d4208ccf7504a63d3a085c2531e1504167b88f7704423d7a04fc09f012103ae8b79185043e3d9a06cd0e704c2432205ac0b51e163c4c1038f0c81af09c4026893e81773bcc05cc53b1e1902d605a90cd043e436a05ac24104c2431a057c60b24d102562ca882c811f017418b89188043002c217401b8b32168ca5940138036036400980190306004c04780b50042006426b86e3057a0aec06b80eb07ba2a8c16583b906b208ac05c80bb015e02544f082470606147c91740b9811e0af415d81fb312602e2075c0d70036004c04880b500321b8c15d817d2e46055455740d78026024400d815100321b8c15d97230026023c05a801909ae1b8c3e482bd0576025431b821101d648bc9809132812b0c9cc49817a811f) (ReplayFast.packedGroup 6 0x1af400a8f4d1b3e01547b58f65006e3dec9c68ef1000e01cc254808f2482440c79b80930a5a037c04485d904e615544998f02800f1a3c2a1842d001a002c47c84af000d00de7b28d9f1c7600dc8818559011e1ad4a4880472492002c0a1408f80e612a409e403780aa3dac7b28d9f0d7a38ec396803700e612a49208f37012614b406f80890bb209cc2aa808f1e05024e04894610a663c0a01bcd9f0d7a38ec46e8f29116a13c49208273006e3bc447c80df008d015605480bc802b433c0418014808f03743e84015831201548cd801511f2370c25a901501e23f6a00ac18900aa466c7568e3b01be0224893825d008e029c27285d909520054216800d001612ba023c8b52482451c0638fdb01be14b47568e3b00e612a42ec85530aaa440c841831700ba20cc400932501e2413c80a804d008e0c2a02ace3b0126005c04a80bd0a5a03042a6854f2856440c83f909329c2490402a867504ba450418b805d106220cc9318801043a4c940ab82d5209a03fc45f40bd80b2008692780210885025605b80bd0212493c010c64f0041024e06780bd0129005e03d80d30952024c0468545249e110c00b9830808b01148c240ad815a3d741108f74815b08bc0c49194811f1cb40474093814e034c285808c80834a14046401f815a0104130818921950046008801f235609848bc408d826e1764040800187260002045c78d0da204ca033c233019d010602080ac80cb0c9c0624041a1e60024866403f81a2062412090d880674e340e14031a296406414d91b0805f00bc018815c805f00bc05b80df00ca01a4045814d0b7e02040b08270806300bc0d580b7030a00c4046803f00660104820903f208a4cd41299046808314b402090b704ea42f2020d0bf266a42e2019c0b7035600c401f81bd011a1ff4020802f0a5a061401993330ab64cd4033809301ae043c276940b1052494c87984fd0431043e16d827504b6492c41488632156057c01540d78126433486581c9028e4292049d02b2052094c811406780ce40d481c8253206d019e847909704ea4252019c7270356023405b80d68063012c049402f81be02dc01780e30b0a4fb2017c04300621a4c17b802e80631be484880310df206ac85c403183b21be486d803303b2037c05b86f9008606ac29681850cea096c033968b2b2206f423d8215026a230401d88ef006205a2033c675016e1be40d2814d026a4fb403390590406429a019c1d9016e1be402181852312043c82481a5029a41dc09a847b27da031c8f580671f9e46340199138821f02dc37c81d92312096c02181ab021e492cb4592630c7505a689d903d2222492c45e821482cb1f3c418823a82c31dec2b1403380660c441ab415f86260d520aec0b702b7007404e400781be143a001c007000504de09b8002800b0014001415982e2000a072c0e50005006e00d800282ab09f4001415384ce000a0a7c299000505365b58002815f02bc001414b82ee000a03cc079000505269178002828b12e4001412b8256000a0a1c28f000505061528002805f00bc00141398422000a09ac27b0005048e3eb800282431fac001411f8ff6000a08ec2430005045e7398002822b26dc0014111a3ae000a086d5df00050426abf800281e7521400140efa8f2000a076d47b000503a694a800281c74b9c00140e1a596000a06fc60b0005034e31180028183160c00140bd8b36000a05bc58f000502a62c68002814f17a400140a58c1a000a050c4d70005027631b8002813318d400140818c66000a03ec62d000501ee313800280ef17b400140738bd6000a037c5a70005018e001860b1c3e1dec0cc40598b32000a029d16f1ece09848d040478c9e10ba022c2411ecd00c634e863c8003000c02980450062169c2cc814100a200041d284d7019e0e2414a8ddf008e09e2029c0030b4e014426b80cf01063632028c5a30005011e1508db0808b00c400083a10612000c2d3859929da000cbef85a30b1a135c06f9421008d00c600185c303d200c4a1785a3018e037c0224047a49e02d2022c00329fe025c7128d8d04c238e201ac035000500c600185990006168c00185c307ea18b405081430b1a493c00185c303d2031c1fa80450c5a028495b81432fbe004c01880b4806b135c067403187360e843c08799066e00c401a403d800620dc3de89dc806b39ac6c9821f1cd100c604081be80471234011401d8f86000a00cc7692f95000e00c801d00a2044402c800300a6057405b80ee804b6064924401f831200248be4011823a3dc2003c58f04dd001608a98c48007004c00e8003000e038411c81a28007001c001800511e602441f28011009601bc0438097004a3c32008c6f7000a0f9415c966713ca018a001c285000a23cc0488007019e000c10d80a500e601dc140834f010609344024007800e0ae4003800500b223cc04f814f04360244090801f015202cc03d8053003a089411186f72cde1c1406d8109114e21f4008401f8242001402c88f3013e053c10d816100a60074008887510f220343f981d7021e576c505401187e60dfc96d4007800e0014479809f0436016403d80e1003a089413482832f55001e003800580320164029801d0062068c0f7805100220d3c08b803504365e54a98880f012200142b6801e806b000c008403180a201640f78053041a016404e821b0242))) (q (ReplayFast.packedGroup 6 0x7340e8806729da009a004c00d0f3201440378019005a02d49848008803301440378097003200343c2802b0f320144054806f012202ec01a8103048208a200cc00d0f320144054806f00b200b405a801900f6034c80e817d085e10ac0e786530952010200cc0a901220164028800d0f3200b405a80c701d250ac037835d0656272404380892049003600d80a101520244006803101520144c5a806f012e29ec04380851ea5003600d807300621e4c054803900de0034027817c801b00e400c8071001a00c43c0878d003649e438d937d0a4a02fc09f4019801a00c43c980390f021e3400d8059007a006494280730d961db43108504807b003401887810f1a006c02c8395007a4a140188781003601cc00686cb0eda1884045403d9d3a1c6c2924039805a014400680a9006262d40618061031a1e0407580b9012100c60068051006200e4c86805d00fa0144054800d006200e48f9806f15ae52440298339119900c601e8069006100f603780512cd6006c0068149003a04e200dc00d00a202a403780cf003601dc02b803d00f601d413f807d82520634787403d803602a413f807d01a600f403b8057003601bc0678051015201641368e1d031a362a03ec01d009e01dc02b80510152006c03780cf001a0164a4891f3067203d40488151036e2f0a01ec001007901de028990d003501d602880a9003647c49c4806f019e016403b807b29da3a1a02bc0a900ae0144c5a801a80af006c00680510152016402b805d01a601ec0008df704d9015e00d80a904fd00c600680510145006e0068051003601d4016c06f00a2025a00dc06f00a2025c00d4029a03a05f4090922080370144006812e802f015c83a400d80520144054806f00b2006c004800d002e028406789910059005e000807b01a60c9c217842b0ca612a40d3400d8036000403d80d300fa00a402880a900b200341f282010062005c254807e80630144018400d8036034c02880a900de0164006808d309d003603780510036034c02c80c7096650ac00980a9011e024c006800b203a2752049c01b00fa01440548059085e47ac124879c811f476408b8237057d023680e81ff04020f9cb04401b80de014404b801b1e1d00a60288059285602a403793090052073c0be8391073e0c046fb8ddd1c221e9c70e4089881600d2014c1cf00a20164054806f00520c9cc27842b01420052014c06f261217341cc85c5073e014402c98e3066e1e043be86b701120f1404c802900690226005823d085e52cc21586510e1a0284395406381520164028802080c341cc0938efc80bf3bb477782211dd1015677f8ef904a63c0200dc0830a410056054806f00c2015400a801b019d005602c806100c601b402a80e900de00541ae93010112017c775801b01a9022602c806100c601b402a80e9002a4c041ae840b01063baa02ac061260201541318063002a0cbc022805900de0cac3c8806d061a50ac024842f0cda193c328870d052e02244e4808321ce424c77586990d8223a4473926323d2529411a8f388113272453d401580b201bc030806300da4c04a15808900921f9c21786530c9e1944942801d0a0a0cc44a2801514f5022602c806f00c2018c03680e90036033cc2980d5204d006e00e813900e6047c25f832700350156037801d00a9005600a8f0e80ab0164030872b003612dc02a406da85606a44ca83c100d901fe2ec91c103ce1e72022c0452341018e054806100b201bc80e817d023e10aa030d28b321a00e202ecefd20fa09848394057848241f202ac327009f029404c40378a763d4a00ad027032642ea003c037000e005409880550a3601ccc278049296a013c02b8098809f013c00a8007230608bc8cd40578f2600da02ac015009e015411780592335015600380152305013e00a8f64806f00540038f65233e09048c14015800e005439380368013000403d80d32842013428c84b50952032c04686530012041c05b84ee806f437412090fc80631a1402c80a1085100560038f59002a03e40898f6b00621e543c787831efa3dec88180370e5a1a8c297942b309e3ca4026867f1de213fc1708745120a1c4448887631ef100de881811d0a5e0242018c015000e03e408980a10376039a00ac0071eb202a400a401780f6034c2158429001a194c328899d0936023200ac087012100260268107124a61b2003ce3b000e1044004810b002a034c03e807b002e367c05080a901da09b200bc26121f9005600480070236467a004c007316a00540548f650012466a00ac723316a037c00a8017010201cc0964017815262d200ad8b501520272003c055000e00dc00a924100c602248a5820900ae005c03f8273140a50ac027806131b204448288fdd088651846e1938529221a5484390190062440c18b81010136059200bc05d1c76005c8cf405da482452c0398e3b234e467c254808f22060174a3080910a66421a02ec6a51c7614b406f85d90aaa421c18b805d1066200446493250a9241449c691b28113018c02a8007006e38ecc5a925b0016613c05784a901c5018e02a800722f601e4c5a4055800e00dc71d90cf008f23e406f8047028600340059249095e193c214850f028100de75a8e8b0d0a130a00ac0071e9a3dcc34286ab002a56ac21640158d0a367c71d98b524b6002c21780c1015e12a403140079c76) (q (ReplayFast.packedGroup 5 0x1ca400487190e4e073c05080050022002c00782b90026036c07d87ef1e2e203438289f700d5004e65e80b31631002e02580a10012073c3938721000e000c0678f110e5200140088013049a024400580c9019a0a3414882b925525d1cb5b81f701fa1fcc43c8017002a27da00bc3ed04d63a94604401586e6016c1d88d55163100460098213125e23d407b800b019a09dc15c84931a860ccc5a04005906e0014008400f801e0a840588b52801f0a8463f400b9dba3b6c6c1822104a63b5c0238ed480130004005800900961c9c00f400b8006012c0508009019e0054005842b00b2003c39480ee801f024447c824d007e43ca005c00900020134005800f00060284067804b018a06041938179065e1ca406f8145025602042e18046802b028402580030e46146c0dd93a100b203bc03240098006012c04b4005808e0412001c0e1000200243938003003a006400287a30f4a52440198022800b006400180090122007404f80a106d60da41b18005004647cc927949108865184005879b0cb6193c1168757021a005c79980150a66021408c40159e6601540c48124800b0d8c00c80030012024400e809f014223e400d8015000a10aa00ac79b11ba0da40058049009a4ae40438015004a00840c4918d223e412489c86710dca5292010cf2300be3b5c0108f5a804b412c8908fd1232600861708bf701662b9a00ac2870029006e47c87790d1e150c481842d021a601c503813b02e6006c1208221087d006e0b9801b1eaa03c47e7401b815a06242998efa803306ac00e800901421e9400c804329550066001938b04e1000e00e80f301be03b4001816701c202dc00d801924924d0c32d864f01560da40a540198032006c00180df016e03843fe801d01e616fc01d80ed02c6048c03c80230a86004c1058369002e008ca1589c8803702dc00e872701390066001801d00f2038405b802f265e02740aa8727086609c2001c01d01c2000c05b81c1003a038400c4017982a1cbc00b401986d2037c09180b701da054c0a781590ed6009200bcc2715ee2dcc4ad8bfc801b000404e400982b600060288009000200343cc930b01b1005649b8f2280130164028800d0f320004985942b0f0a02a40379093002e018c0228091002a29ec004853b1ea609748c0401780b20144006879700024c2c054806f002e0134217864f00360394000800d0f32014400c8008803701b40144019800200340288785005602a4048853b01063d4a00bc001204e000400687850f320144054805901220054010802b0012061c01b4009802e3bf2000c051015201bc02c80d300f60004004827f0142493c005826d03a6) (ReplayFast.packedGroup 1 0x74006804b000602840678083000a0004004801d022900160258003012e00040258721000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39428 : (runProg 6 (evenMask 217) (s39428,get4 s39428 0) p39428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h62 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R (R Z7078 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4535,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),(R Z6264 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3632,Z7377,(R u8 Z158 8)⟩,⟨(R Z1118 u24 24),Z4954,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R Z5480 u127 127),Z1860,Z1860⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R (R Z7478 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨Z2153,(R Z5646 u127 127),Z2153,Z2153⟩,⟨(R u39 Z2804 39),Z6773,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z563,Z4203,(R Z7770 u40 40),Z563⟩,⟨(R u29 Z1477 29),Z5213,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2267 u60 60),Z5946,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R Z7191 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z926,Z4604,Z926,Z926⟩,⟨Z1751,(R (R Z5381 u84 84) u127 127),Z1751,Z1751⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6309 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R Z7410 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1171 u24 24),Z4986,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1941,Z5527,Z1941,Z1941⟩,⟨(R u49 Z2588 49),(R Z6608 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z3875,Z7533,Z489⟩,⟨Z1385,Z5118,Z1385,Z1385⟩,⟨Z2183,(R (R Z5700 u62 62) u126 126),Z2183,Z2183⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6795,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4248 u62 62) u126 126),(R Z7806 u40 40),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),Z5248,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2284 124),Z6016,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3102 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z7239,(R u65 Z64 65)⟩,⟨Z981,(R (R (R Z4730 u62 62) u126 126) u127 127),Z981,Z981⟩,⟨Z1811,Z5424,Z1811,Z1811⟩,⟨(R u49 Z2493 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z291,Z3730,(R (R Z7440 u16 16) u80 80),Z291⟩,⟨Z1254,(R Z5020 u127 127),Z1254,Z1254⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R (R Z2650 u56 56) u60 60),Z6680,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z508,Z4078,(R Z7607 u40 40),Z508⟩,⟨Z1414,(R (R Z5146 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2212,(R Z5746 u127 127),Z2212,Z2212⟩,⟨(R (R Z2968 u60 60) u62 62),Z6834,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4312 u84 84) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5284 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z6088,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),Z6970,(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R (R Z7304 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1010 u24 24),Z4928,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1838,(R (R Z5452 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3769,(R (R Z7459 u16 16) u80 80),Z340⟩,⟨Z1327,(R (R Z5071 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u45 Z2095 45),(R (R Z5606 u62 62) u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2753,Z6729,Z2753,Z2753⟩⟩,⟨⟨Z544,Z4138,Z7734,Z544⟩,⟨(R u124 Z1446 124),(R (R Z5185 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2238,(R (R Z5809 u62 62) u126 126),Z2238,Z2238⟩,⟨Z3018,(R Z6856 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z714,Z4434,Z714,Z714⟩,⟨(R u93 Z1582 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z6184,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7101,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4548 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z165,Z3642,Z7386,Z165⟩,⟨(R u88 Z1124 88),Z4967,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1865,(R Z5493 u127 127),Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3845,(R (R Z7485 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1358,Z5096,Z1358,Z1358⟩,⟨Z2159,Z5656,Z2159,Z2159⟩,⟨(R u120 Z2817 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z568,Z4212,Z7776,Z568⟩,⟨(R u29 Z1483 29),(R Z5221 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2272,Z5968,Z2272,Z2272⟩,⟨(R u124 Z3090 124),Z6892,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R (R Z7195 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),Z4651,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,(R (R Z5389 u84 84) u127 127),Z1759,Z1759⟩,⟨Z2473,(R (R Z6314 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z247,Z3707,(R (R (R Z7415 u16 16) u40 40) u80 80),Z247⟩,⟨(R u88 Z1177 88),Z4992,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,Z5533,Z1951,Z1951⟩,⟨(R u113 Z2603 113),(R Z6624 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,Z3884,Z7550,Z496⟩,⟨Z1391,(R Z5126 u127 127),Z1391,Z1391⟩,⟨Z2187,Z5710,Z2187,Z2187⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6801,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z595,(R Z4254 u84 84),Z7821,Z595⟩,⟨(R u93 Z1499 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2288 124),Z6032,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6942 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7258,(R u65 Z68 65)⟩,⟨(R Z986 u84 84),Z4907,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1815,Z5431,Z1815,Z1815⟩,⟨(R u49 Z2500 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3738,(R (R (R Z7445 u16 16) u40 40) u80 80),(R Z295 u72 72)⟩,⟨(R u29 Z1267 29),Z5037,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1996 39),(R Z5576 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6700,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z512,Z4086,Z7617,Z512⟩,⟨Z1419,(R (R Z5155 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2220,(R Z5760 u127 127),Z2220,Z2220⟩,⟨(R u124 Z2975 124),Z6841,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4326,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5302 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3310 120),Z6994,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7314,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z4936 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5458,Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z6496,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R (R (R Z7463 u16 16) u40 40) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R Z5076 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R Z5615 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6755,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z548,Z4146,(R Z7741 u40 40),Z548⟩,⟨(R u124 Z1455 124),(R Z5194 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,(R (R Z5845 u62 62) u126 126),Z2243,Z2243⟩,⟨(R u124 Z3029 124),Z6863,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4464 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u127 127),(R Z5331 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2356 109),(R Z6204 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R Z7060 u40 40),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7138,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5367 u84 84),Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6294 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z189 u72 72),Z3652,(R (R Z7402 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z4974,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1870,(R Z5502 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z462,Z3850,Z7492,Z462⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨Z2171,Z5667,Z2171,Z2171⟩,⟨(R u120 Z2872 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z575,Z4220,Z7782,Z575⟩,⟨(R u93 Z1487 93),Z5226,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2276 124),Z5980,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3094 124),Z6897,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7201 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z936,(R (R Z4686 u62 62) u126 126),Z936,Z936⟩,⟨Z1763,(R (R Z5402 u84 84) u127 127),Z1763,Z1763⟩,⟨(R Z2483 u80 80),(R (R (R Z6320 u16 16) u40 40) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z261 8),Z3716,(R (R Z7419 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1181 88),(R Z5001 u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1961,(R Z5541 u127 127),Z1961,Z1961⟩,⟨(R u113 Z2613 113),Z6644,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z4051,(R Z7580 u40 40),Z500⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨Z2198,Z5720,Z2198,Z2198⟩,⟨Z2916,(R Z6810 u40 40),Z2916,Z2916⟩⟩,⟨⟨Z605,(R Z4276 u84 84),Z7833,Z605⟩,⟨(R u29 Z1503 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3216,Z6948,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7278,Z88⟩,⟨Z993,Z4916,Z993,Z993⟩,⟨Z1821,Z5437,Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z6368,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3759,(R (R Z7450 u16 16) u80 80),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5587,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6717,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z519,Z4099,(R Z7689 u40 40),Z519⟩,⟨Z1427,Z5160,Z1427,Z1427⟩,⟨Z2225,(R (R Z5781 u62 62) u126 126),Z2225,Z2225⟩,⟨(R u124 Z2987 124),Z6847,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4363 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5314 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6136,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z7345 u40 40),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z4941 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5464,Z1851,Z1851⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3800,(R (R (R Z7467 u16 16) u40 40) u80 80),(R u8 Z354 8)⟩,⟨Z1344,(R Z5081 u84 84),Z1344,Z1344⟩,⟨Z2136,(R (R Z5623 u62 62) u126 126),Z2136,Z2136⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨Z555,Z4163,(R Z7747 u40 40),Z555⟩,⟨(R u29 Z1469 29),(R Z5203 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2249,(R (R (R Z5868 u62 62) u126 126) u127 127),Z2249,Z2249⟩,⟨(R Z3051 u127 127),Z6868,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4507 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1629 u16 16),(R Z5340 u84 84),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2362 109),Z6220,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3394,(R (R Z7069 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7158,(R u65 Z26 65)⟩,⟨Z901,(R (R Z4584 u62 62) u126 126),Z901,Z901⟩,⟨Z1735,(R Z5375 u84 84),Z1735,Z1735⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6300 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3672,(R (R Z7406 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1161,Z4980,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R (R Z5519 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6580,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z3857,Z7500,Z478⟩,⟨Z1381,(R (R Z5113 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2177,(R (R Z5678 u62 62) u126 126),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z6790 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z585,Z4231,(R Z7797 u40 40),Z585⟩,⟨(R u93 Z1491 93),Z5238,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2280 124),(R Z6000 u40 40),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3098 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,Z7209,(R u1 Z44 1)⟩,⟨Z960,(R (R Z4701 u62 62) u126 126),Z960,Z960⟩,⟨Z1789,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1789,Z1789⟩,⟨(R Z2487 u80 80),(R (R Z6328 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z281,Z3722,(R (R Z7435 u16 16) u80 80),Z281⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5010 u62 62) u126 126),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1971,Z5552,Z1971,Z1971⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z504,Z4062,Z7598,Z504⟩,⟨Z1410,Z5139,Z1410,Z1410⟩,⟨Z2206,(R Z5737 u127 127),Z2206,Z2206⟩,⟨Z2942,Z6815,Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4305 u62 62) u84 84) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5276 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2310 45),(R Z6072 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3235,Z6958,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R (R Z7298 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1003,Z4923,Z1003,Z1003⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3763,(R (R Z7454 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨(R u120 Z2073 120),(R Z5597 u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2720 113),(R Z6723 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z539,Z4122,Z7717,Z539⟩,⟨Z1440,Z5173,Z1440,Z1440⟩,⟨Z2232,(R Z5801 u127 127),Z2232,Z2232⟩,⟨Z2999,Z6851,Z2999,Z2999⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4414 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5320 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2328 109),Z6167,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R Z7015 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3617,Z7364,(R u8 Z146 8)⟩,⟨Z1101,(R Z4947 u84 84),Z1101,Z1101⟩,⟨Z1855,(R Z5472 u127 127),Z1855,Z1855⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3814,(R (R Z7472 u16 16) u80 80),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1349,(R (R Z5087 u84 84) u127 127),Z1349,Z1349⟩,⟨Z2145,(R (R Z5636 u62 62) u126 126),Z2145,Z2145⟩,⟨(R Z2785 u126 126),Z6769,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4183 u62 62) u126 126),Z7753,Z559⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,Z5910,Z2257,Z2257⟩,⟨(R u124 Z3082 124),Z6874,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z767,Z4520,Z767,Z767⟩,⟨(R u88 Z1637 88),(R Z5345 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3410,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R (R Z7080 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z774 u80 80),(R (R Z4545 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6268,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3633,Z7378,(R u8 Z159 8)⟩,⟨(R Z1119 u24 24),Z4961,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1862,Z5488,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z6540 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z3841,(R (R Z7481 u16 16) u80 80),Z429⟩,⟨Z1355,Z5092,Z1355,Z1355⟩,⟨Z2156,(R (R (R Z5652 u62 62) u126 126) u127 127),Z2156,Z2156⟩,⟨Z2805,Z6774,Z2805,Z2805⟩⟩,⟨⟨Z564,Z4206,(R Z7771 u40 40),Z564⟩,⟨(R u29 Z1478 29),Z5215,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2269,Z5956,Z2269,Z2269⟩,⟨(R u124 Z3087 124),Z6887,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7192 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4614 u62 62) u126 126),Z927,Z927⟩,⟨Z1753,(R Z5383 u84 84),Z1753,Z1753⟩,⟨Z2466,(R (R Z6310 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R (R Z7412 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R Z4989 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R (R Z5530 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u49 Z2589 49),(R Z6612 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3880,Z7537,Z491⟩,⟨Z1386,Z5120,Z1386,Z1386⟩,⟨Z2184,(R Z5701 u127 127),Z2184,Z2184⟩,⟨(R u120 Z2883 120),Z6797,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4250 u127 127),(R Z7807 u40 40),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),Z5249,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2285 124),Z6020,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3103 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R Z7240 u40 40),(R u65 Z65 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4731 u62 62) u126 126) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1812 u103 103),Z5426,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2496 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3733,(R (R Z7442 u16 16) u80 80),Z292⟩,⟨(R u29 Z1255 29),Z5022,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R (R Z5570 u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2651 u56 56),Z6688,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z509,Z4082,(R Z7611 u40 40),Z509⟩,⟨Z1415,(R Z5147 u127 127),Z1415,Z1415⟩,⟨Z2215,(R (R (R Z5752 u62 62) u126 126) u127 127),Z2215,Z2215⟩,⟨(R (R Z2969 u60 60) u62 62),Z6838,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4314,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6984 u40 40),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R (R Z7305 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1014 u24 24),Z4930,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1840 u40 40),(R Z5453 u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3773,(R (R Z7460 u16 16) u80 80),Z343⟩,⟨Z1328,(R Z5072 u127 127),Z1328,Z1328⟩,⟨(R u45 Z2096 45),(R Z5607 u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6733 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z545,Z4139,Z7735,Z545⟩,⟨(R u124 Z1449 124),(R Z5186 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2239,(R Z5810 u127 127),Z2239,Z2239⟩,⟨(R Z3020 u60 60),(R Z6857 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4442,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5328 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6192,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R (R Z7038 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R Z7120 u40 40),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5362 u84 84) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z176,Z3644,(R (R Z7398 u16 16) u80 80),Z176⟩,⟨(R u88 Z1132 88),Z4968,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1867,(R (R Z5497 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R (R Z7486 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨Z2164,Z5658,Z2164,Z2164⟩,⟨(R u120 Z2820 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z569,Z4214,Z7777,Z569⟩,⟨(R u93 Z1484 93),Z5223,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,(R (R Z5970 u16 16) u80 80),Z2273,Z2273⟩,⟨(R u124 Z3091 124),(R Z6893 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R (R Z7196 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R (R Z4666 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,(R Z5397 u84 84),Z1760,Z1760⟩,⟨Z2475,(R (R Z6315 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z256,Z3708,(R (R Z7416 u16 16) u80 80),Z256⟩,⟨(R u88 Z1178 88),Z4995,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1954,Z5535,Z1954,Z1954⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z497,Z3885,Z7551,Z497⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨Z2188,(R (R Z5715 u62 62) u126 126),Z2188,Z2188⟩,⟨(R u120 Z2887 120),Z6805,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z599,(R Z4262 u84 84),Z7822,Z599⟩,⟨Z1500,(R Z5257 u127 127),Z1500,Z1500⟩,⟨Z2290,Z6036,Z2290,Z2290⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6944 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7259,(R u65 Z69 65)⟩,⟨Z988,Z4910,Z988,Z988⟩,⟨(R Z1817 u103 103),Z5432,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2502 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3741,(R (R Z7446 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z5579 u62 62) u126 126),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6708,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z513,Z4087,Z7618,Z513⟩,⟨Z1421,(R Z5156 u127 127),Z1421,Z1421⟩,⟨Z2222,(R (R Z5772 u62 62) u126 126),Z2222,Z2222⟩,⟨(R u124 Z2976 124),Z6842,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4332,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,Z7318,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R Z4938 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5459,Z1848,Z1848⟩,⟨(R u113 Z2521 113),Z6500,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R (R (R Z7464 u16 16) u40 40) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1336,(R Z5077 u84 84),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z5616 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6756 u40 40),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z550,Z4151,(R Z7742 u40 40),Z550⟩,⟨(R u124 Z1458 124),(R Z5196 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2244,(R (R (R Z5852 u62 62) u126 126) u127 127),Z2244,Z2244⟩,⟨(R u124 Z3033 124),Z6864,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z722,Z4472,Z722,Z722⟩,⟨Z1606,(R Z5335 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6208,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,Z7061,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7143,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4566,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5368 u84 84),Z1723,Z1723⟩,⟨Z2435,(R (R Z6295 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3654,(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z1140,(R (R Z4977 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1871,(R (R (R Z5508 u62 62) u126 126) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6568,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z3852,Z7494,Z471⟩,⟨Z1369,Z5106,Z1369,Z1369⟩,⟨Z2173,(R (R Z5670 u62 62) u126 126),Z2173,Z2173⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z6787 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z579,Z4227,Z7784,Z579⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2277,Z5988,Z2277,Z2277⟩,⟨(R u124 Z3095 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7204,(R u1 Z41 1)⟩,⟨Z941,(R (R Z4687 u62 62) u126 126),Z941,Z941⟩,⟨Z1765,(R Z5403 u84 84),Z1765,Z1765⟩,⟨(R Z2484 u80 80),(R (R Z6321 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z262 8),Z3718,(R (R Z7421 u16 16) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1184 88),Z5002,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1962,Z5546,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6648,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z4054,Z7582,Z501⟩,⟨Z1407,(R (R Z5136 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2199,(R (R Z5723 u62 62) u126 126),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,(R Z4289 u84 84),Z7834,Z606⟩,⟨(R u29 Z1505 29),(R Z5267 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),Z6052,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3219,Z6953,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7293 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z997,(R (R Z4919 u62 62) u126 126),Z997,Z997⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z6407,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨(R u93 Z1293 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5589,Z2067,Z2067⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6718,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z522,(R (R Z4114 u62 62) u126 126),(R Z7697 u40 40),Z522⟩,⟨Z1430,(R (R Z5163 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2229,(R (R (R Z5788 u62 62) u126 126) u127 127),Z2229,Z2229⟩,⟨(R u124 Z2988 124),(R Z6848 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4364 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5316 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),(R Z6140 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z7010 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z7354 u40 40),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z4942 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5467,Z1852,Z1852⟩,⟨(R u49 Z2525 49),Z6516,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3810,(R (R Z7468 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1345,(R Z5082 u84 84),Z1345,Z1345⟩,⟨Z2138,(R Z5624 u127 127),Z2138,Z2138⟩,⟨(R u120 Z2772 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z556,Z4164,Z7748,Z556⟩,⟨(R u29 Z1470 29),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2251,Z5886,Z2251,Z2251⟩,⟨(R u124 Z3079 124),Z6869,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4508 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5341 u84 84),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),Z6224,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3395,(R (R Z7071 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R (R Z7173 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z906,Z4594,Z906,Z906⟩,⟨Z1736,(R Z5376 u84 84),Z1736,Z1736⟩,⟨(R Z2458 u16 16),(R (R Z6305 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R (R Z7407 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1167,Z4981,Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5520 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z483,Z3861,Z7516,Z483⟩,⟨Z1382,(R Z5114 u127 127),Z1382,Z1382⟩,⟨Z2179,(R Z5679 u127 127),Z2179,Z2179⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z6791 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z7798 u40 40),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2281,Z6004,Z2281,Z2281⟩,⟨(R u124 Z3099 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,Z7216,(R u1 Z45 1)⟩,⟨Z962,(R (R Z4702 u62 62) u126 126),Z962,Z962⟩,⟨Z1799,(R (R Z5411 u84 84) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z282,Z3724,(R (R (R Z7436 u16 16) u40 40) u80 80),Z282⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5011 u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1972,Z5554,Z1972,Z1972⟩,⟨Z2626,Z6668,Z2626,Z2626⟩⟩,⟨⟨Z505,Z4065,Z7599,Z505⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2209,(R (R Z5741 u62 62) u126 126),Z2209,Z2209⟩,⟨Z2946,Z6817,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5279,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),Z6074,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6960,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R (R Z7300 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1004,Z4924,Z1004,Z1004⟩,⟨Z1832,Z5445,Z1832,Z1832⟩,⟨(R u113 Z2512 113),(R Z6420 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3764,(R (R Z7455 u16 16) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5599,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2731,Z6724,Z2731,Z2731⟩⟩,⟨⟨Z541,Z4123,Z7718,Z541⟩,⟨Z1442,(R (R Z5176 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨Z3011,Z6853,Z3011,Z3011⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4415 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5321 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2329,Z6172,Z2329,Z2329⟩,⟨Z3328,Z7017,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3618,(R Z7370 u40 40),(R u8 Z147 8)⟩,⟨Z1102,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1102,Z1102⟩,⟨Z1857,Z5475,Z1857,Z1857⟩,⟨(R u49 Z2529 49),Z6532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3817,(R (R Z7473 u16 16) u80 80),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2150,(R Z5637 u127 127),Z2150,Z2150⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨Z560,(R (R Z4184 u62 62) u126 126),Z7754,Z560⟩,⟨(R u29 Z1474 29),Z5210,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z5918,Z2260,Z2260⟩,⟨(R u124 Z3083 124),Z6875,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z768,Z4526,Z768,Z768⟩,⟨(R u88 Z1643 88),(R Z5347 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3413,(R (R Z7075 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R (R Z7081 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z776,(R (R Z4546 u62 62) u126 126),Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5354 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6272,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3637,Z7382,(R u8 Z160 8)⟩,⟨(R Z1121 u24 24),(R (R Z4964 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z5489,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6541,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R (R Z7482 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1356,Z5093,Z1356,Z1356⟩,⟨Z2157,Z5653,Z2157,Z2157⟩,⟨(R u39 Z2807 39),(R (R Z6779 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z565,Z4207,(R Z7774 u40 40),Z565⟩,⟨(R u29 Z1480 29),Z5217,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2270,Z5960,Z2270,Z2270⟩,⟨(R u124 Z3088 124),Z6890,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z7193 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z929,(R (R Z4615 u62 62) u126 126),Z929,Z929⟩,⟨Z1755,(R Z5385 u84 84),Z1755,Z1755⟩,⟨Z2467,(R (R Z6312 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R (R Z7413 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1173 u24 24),(R Z4990 u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1945 u40 40),(R Z5531 u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2590 49),(R Z6616 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z3881,Z7546,Z492⟩,⟨Z1388,Z5122,Z1388,Z1388⟩,⟨Z2185,(R (R (R Z5707 u62 62) u126 126) u127 127),Z2185,Z2185⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6799,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z593,(R Z4251 u127 127),(R Z7811 u40 40),Z593⟩,⟨(R u93 Z1497 93),Z5251,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2286,Z6024,Z2286,Z2286⟩,⟨(R u124 Z3104 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7241,(R u65 Z66 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4732 u62 62) u126 126) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5429 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2497 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z293,Z3735,(R (R Z7443 u16 16) u80 80),Z293⟩,⟨(R u29 Z1260 29),(R (R Z5027 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1989 39),(R Z5571 u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2652 u60 60),Z6692,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z510,Z4083,Z7612,Z510⟩,⟨Z1416,Z5148,Z1416,Z1416⟩,⟨Z2217,Z5754,Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z6839,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),(R Z5297 u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2317 109),Z6108,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6991,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7311,(R u65 Z116 65)⟩,⟨(R Z1015 u24 24),Z4932,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1845,Z5455,Z1845,Z1845⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R (R (R Z7461 u16 16) u40 40) u80 80),(R Z347 u72 72)⟩,⟨Z1329,(R Z5073 u84 84),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6735,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z546,Z4142,Z7736,Z546⟩,⟨Z1451,(R (R (R Z5192 u62 62) u126 126) u127 127),Z1451,Z1451⟩,⟨Z2240,(R (R (R Z5816 u62 62) u126 126) u127 127),Z2240,Z2240⟩,⟨(R Z3023 u60 60),(R Z6858 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4462 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5329 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z6196,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,(R (R Z7053 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7127,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5363 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6288,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z182,Z3647,(R (R Z7400 u16 16) u80 80),Z182⟩,⟨(R u88 Z1133 88),Z4970,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1868,(R Z5498 u127 127),Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3848,(R (R Z7487 u16 16) u80 80),Z455⟩,⟨Z1360,(R (R Z5100 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2166,(R (R Z5661 u62 62) u126 126),Z2166,Z2166⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z573,Z4215,Z7779,Z573⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2274 124),(R (R Z5972 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3092 124),Z6894,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7199 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R Z4667 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,(R Z5398 u84 84),Z1761,Z1761⟩,⟨Z2478,(R (R Z6316 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u8 Z259 8),Z3710,(R (R Z7417 u16 16) u80 80),(R u8 Z259 8)⟩,⟨(R u88 Z1179 88),Z4997,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1956,Z5537,Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z498,Z3886,Z7552,Z498⟩,⟨Z1395,Z5129,Z1395,Z1395⟩,⟨Z2189,(R Z5716 u127 127),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6807,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z600,(R Z4268 u84 84),Z7826,Z600⟩,⟨(R u29 Z1501 29),Z5259,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6040,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6945 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R Z7267 u40 40),(R u65 Z70 65)⟩,⟨Z991,Z4911,Z991,Z991⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨(R u49 Z2505 49),(R (R Z6348 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3756,(R (R Z7447 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5041 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z5580 u127 127),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u120 Z2660 120),Z6713,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z516,Z4095,Z7622,Z516⟩,⟨Z1424,Z5158,Z1424,Z1424⟩,⟨Z2223,(R Z5773 u127 127),Z2223,Z2223⟩,⟨Z2982,Z6843,Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5306 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7326,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R Z4939 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,(R (R Z5462 u62 62) u126 126),Z1849,Z1849⟩,⟨Z2522,(R Z6504 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3797,(R (R (R Z7465 u16 16) u40 40) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1341,(R Z5078 u84 84),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5618,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2763 120),Z6757,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z551,Z4152,(R Z7743 u40 40),Z551⟩,⟨(R Z1460 u84 84),(R Z5198 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2246,(R (R Z5855 u62 62) u126 126),Z2246,Z2246⟩,⟨(R u124 Z3034 124),Z6865,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z724,Z4475,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5338 u62 62) u84 84) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2359 109),Z6212,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,Z7066,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7153,(R u65 Z24 65)⟩,⟨Z883,(R (R Z4582 u62 62) u126 126),Z883,Z883⟩,⟨Z1729,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1729,Z1729⟩,⟨Z2447,(R (R Z6296 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨(R Z191 u84 84),Z3656,(R (R Z7404 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1146,(R Z4978 u127 127),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5510,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2575,(R Z6572 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z472,Z3854,Z7495,Z472⟩,⟨Z1370,Z5108,Z1370,Z1370⟩,⟨Z2175,Z5674,Z2175,Z2175⟩,⟨(R u120 Z2874 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z580,Z4228,Z7785,Z580⟩,⟨(R u93 Z1489 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2278 124),Z5992,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3096 124),Z6908,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7205,(R u1 Z42 1)⟩,⟨Z958,(R (R Z4688 u62 62) u126 126),Z958,Z958⟩,⟨(R u39 Z1770 39),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2485 u80 80),(R (R Z6323 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z263 8),Z3719,(R (R Z7422 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨Z1963,(R (R Z5549 u62 62) u126 126),Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6656,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z502,Z4055,Z7583,Z502⟩,⟨Z1408,(R Z5137 u127 127),Z1408,Z1408⟩,⟨Z2203,(R Z5724 u127 127),Z2203,Z2203⟩,⟨(R u113 Z2927 113),Z6812,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z607,(R Z4292 u84 84),Z607,Z607⟩,⟨(R u29 Z1506 29),Z5268,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2301 45),Z6060,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3232,Z6955,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R (R Z7294 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z998,(R Z4920 u127 127),Z998,Z998⟩,⟨Z1826,(R (R Z5441 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3761,(R (R Z7452 u16 16) u80 80),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1307,(R Z5050 u127 127),Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z5593,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2682 49),Z6721,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,(R (R Z4115 u62 62) u126 126),(R Z7705 u40 40),Z531⟩,⟨(R Z1437 u60 60),(R Z5164 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨Z2992,Z6849,Z2992,Z2992⟩⟩,⟨⟨Z671,(R Z4366 u127 127),Z671,Z671⟩,⟨(R u29 Z1566 29),(R Z5317 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,(R Z7012 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z7362 u40 40),(R u65 Z130 65)⟩,⟨Z1091,(R Z4945 u84 84),Z1091,Z1091⟩,⟨Z1853,Z5468,Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3811,(R (R Z7469 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1347,(R Z5083 u84 84),Z1347,Z1347⟩,⟨Z2140,Z5632,Z2140,Z2140⟩,⟨(R u120 Z2773 120),Z6765,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z557,Z4167,Z7749,Z557⟩,⟨(R u29 Z1471 29),(R (R Z5207 u84 84) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,Z5890,Z2253,Z2253⟩,⟨(R u124 Z3080 124),Z6872,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4514,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5342 u84 84),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2382,Z6228,Z2382,Z2382⟩,⟨Z3397,(R (R Z7072 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R Z7180 u40 40),(R u65 Z28 65)⟩,⟨Z907,Z4595,Z907,Z907⟩,⟨Z1749,(R Z5377 u84 84),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z6306 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,(R (R Z7408 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z4984,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,Z3866,Z7521,Z486⟩,⟨Z1383,Z5116,Z1383,Z1383⟩,⟨Z2180,(R (R Z5691 u62 62) u126 126),Z2180,Z2180⟩,⟨(R u120 Z2880 120),(R (R Z6792 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4246 u62 62) u126 126),(R Z7802 u40 40),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),Z6008,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3100 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,Z7218,(R u65 Z62 65)⟩,⟨Z979,(R (R Z4703 u62 62) u126 126),Z979,Z979⟩,⟨Z1800,(R (R (R (R Z5417 u62 62) u84 84) u126 126) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2491 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z283,Z3726,(R (R Z7437 u16 16) u80 80),Z283⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5014,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1973,(R (R Z5557 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2628,Z6672,Z2628,Z2628⟩⟩,⟨⟨Z506,Z4071,(R Z7605 u40 40),Z506⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨Z2210,(R Z5742 u127 127),Z2210,Z2210⟩,⟨Z2956,(R Z6831 u40 40),Z2956,Z2956⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),Z5280,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z6076,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,(R Z6963 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R (R Z7301 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1005,Z4925,Z1005,Z1005⟩,⟨Z1833,Z5447,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3765,(R (R Z7456 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5601,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,Z6725,Z2734,Z2734⟩⟩,⟨⟨Z542,Z4124,Z7722,Z542⟩,⟨(R u124 Z1443 124),(R Z5177 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2236,(R (R Z5805 u62 62) u126 126),Z2236,Z2236⟩,⟨Z3012,Z6854,Z3012,Z3012⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4416 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5322 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7022,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3619,(R Z7371 u40 40),(R u8 Z148 8)⟩,⟨Z1114,(R (R Z4951 u84 84) u127 127),Z1114,Z1114⟩,⟨Z1858,Z5476,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6533,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3818,(R (R Z7474 u16 16) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1352,Z5089,Z1352,Z1352⟩,⟨Z2151,(R (R Z5641 u62 62) u126 126),Z2151,Z2151⟩,⟨(R u39 Z2801 39),(R Z6771 u40 40),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z561,Z4194,Z7758,Z561⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2265 u60 60),(R Z5922 u40 40),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3084 124),Z6877,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4530,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1650 88),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2386 45),Z6256,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3420,(R (R Z7076 u16 16) u80 80),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3434,Z7096,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4547 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6276,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z161,Z3639,Z7383,Z161⟩,⟨(R u88 Z1122 88),(R Z4965 u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1864,(R (R Z5492 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6544,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3843,(R (R Z7484 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1357,Z5095,Z1357,Z1357⟩,⟨Z2158,Z5654,Z2158,Z2158⟩,⟨(R Z2809 u56 56),(R (R Z6780 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z567,Z4210,(R Z7775 u40 40),Z567⟩,⟨(R u29 Z1481 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 Z2271 124),Z5964,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3089 124),Z6891,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R (R Z7194 u16 16) u40 40) u80 80),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (R Z4616 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1756,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1756,Z1756⟩,⟨Z2472,(R (R Z6313 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z244,Z3688,(R (R Z7414 u16 16) u80 80),Z244⟩,⟨(R u88 Z1175 88),Z4991,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1946 u40 40),Z5532,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2591 49),(R Z6620 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z495,Z3883,Z7547,Z495⟩,⟨Z1389,(R (R Z5125 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2186,Z5708,Z2186,Z2186⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6800,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z594,(R Z4252 u127 127),Z7818,Z594⟩,⟨(R u93 Z1498 93),Z5253,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2287 124),Z6028,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3105,(R (R Z6940 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z7242,(R u65 Z67 65)⟩,⟨(R Z985 u84 84),Z4906,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5430 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2499 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3737,(R (R Z7444 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u29 Z1261 29),(R Z5028 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1993 39),(R (R Z5575 u62 62) u126 126),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6696,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z511,Z4084,Z7613,Z511⟩,⟨Z1418,Z5150,Z1418,Z1418⟩,⟨Z2219,(R (R Z5759 u62 62) u126 126),Z2219,Z2219⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6840 u40 40),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z5301 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2318 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3309 124),Z6992,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7313,(R u65 Z117 65)⟩,⟨Z1042,(R (R Z4935 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1846,Z5457,Z1846,Z1846⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R (R (R Z7462 u16 16) u40 40) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1330,(R Z5075 u84 84),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5612,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2757 u56 56),(R (R Z6749 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z547,Z4143,Z7740,Z547⟩,⟨(R u124 Z1452 124),(R Z5193 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2242,(R (R Z5841 u62 62) u126 126),Z2242,Z2242⟩,⟨(R u124 Z3028 124),(R Z6861 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4463 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5330 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),Z6200,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,Z7059,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7130,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3649,(R (R Z7401 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1134 88),Z4972,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1869,(R (R Z5501 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3849,Z7490,Z459⟩,⟨Z1362,(R Z5101 u127 127),Z1362,Z1362⟩,⟨Z2170,(R Z5662 u127 127),Z2170,Z2170⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z574,Z4219,Z7781,Z574⟩,⟨(R u93 Z1486 93),Z5225,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2275,Z5977,Z2275,Z2275⟩,⟨(R u124 Z3093 124),Z6895,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R (R Z7200 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4668 u62 62) u126 126),Z934,Z934⟩,⟨Z1762,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1762,Z1762⟩,⟨Z2482,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u8 Z260 8),Z3712,(R (R Z7418 u16 16) u80 80),(R u8 Z260 8)⟩,⟨(R u88 Z1180 88),(R (R Z5000 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1957,(R (R Z5540 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6640,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3888,Z7556,Z499⟩,⟨Z1396,Z5131,Z1396,Z1396⟩,⟨Z2197,Z5718,Z2197,Z2197⟩,⟨(R u49 Z2907 49),Z6809,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z601,(R Z4274 u84 84),Z7829,Z601⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6946,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7273,(R u65 Z71 65)⟩,⟨Z992,Z4914,Z992,Z992⟩,⟨Z1820,Z5436,Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z6349,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3758,(R (R Z7448 u16 16) u80 80),Z298⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R (R Z5586 u62 62) u126 126) u127 127),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u124 Z2662 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z518,Z4098,Z7688,Z518⟩,⟨Z1425,Z5159,Z1425,Z1425⟩,⟨Z2224,(R (R Z5777 u62 62) u126 126),Z2224,Z2224⟩,⟨(R u124 Z2986 124),Z6846,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4362 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R (R (R Z5312 u62 62) u126 126) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6132,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7002,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7344,(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R Z4940 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R Z5463 u127 127),Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z6508,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z352 u103 103)⟩,⟨Z1343,(R Z5079 u84 84),Z1343,Z1343⟩,⟨Z2133,Z5620,Z2133,Z2133⟩,⟨(R u120 Z2764 120),Z6758,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z554,Z4154,(R Z7746 u40 40),Z554⟩,⟨(R u29 Z1468 29),(R Z5199 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R (R (R Z5862 u62 62) u126 126) u127 127),Z2247,Z2247⟩,⟨(R u124 Z3035 124),Z6867,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4506 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1628 u24 24),(R (R Z5339 u84 84) u127 127),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2360 109),Z6216,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R (R Z7068 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7156,(R u65 Z25 65)⟩,⟨Z894,(R (R Z4583 u62 62) u126 126),Z894,Z894⟩,⟨Z1730,(R (R Z5372 u84 84) u127 127),Z1730,Z1730⟩,⟨(R Z2456 u40 40),(R (R Z6298 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3671,(R (R Z7405 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5516,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z6576,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,Z3855,Z7496,Z475⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨Z2176,Z5675,Z2176,Z2176⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z6789 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z581,Z4230,Z7786,Z581⟩,⟨(R u93 Z1490 93),(R Z5234 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,Z5996,Z2279,Z2279⟩,⟨(R u124 Z3097 124),Z6910,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7208,(R u1 Z43 1)⟩,⟨Z959,(R Z4692 u127 127),Z959,Z959⟩,⟨(R u39 Z1783 39),(R (R Z5407 u84 84) u127 127),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2486 u80 80),(R (R Z6324 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z267,Z3721,(R (R Z7434 u16 16) u80 80),Z267⟩,⟨(R u88 Z1229 88),Z5005,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1967,(R Z5550 u127 127),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z503,(R Z4058 u84 84),Z7587,Z503⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2205,(R (R Z5736 u62 62) u126 126),Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z6813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z611,(R Z4293 u84 84),Z611,Z611⟩,⟨(R u29 Z1508 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z6068,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3234,Z6957,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R Z7296 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1827,(R Z5442 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3762,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u8 Z308 8)⟩,⟨Z1309,(R (R (R Z5056 u62 62) u126 126) u127 127),Z1309,Z1309⟩,⟨(R u120 Z2070 120),(R (R Z5596 u62 62) u126 126),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2719 113),Z6722,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z536,(R (R Z4116 u62 62) u126 126),(R Z7706 u40 40),Z536⟩,⟨(R Z1439 u60 60),Z5172,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2231,(R (R Z5800 u62 62) u126 126),Z2231,Z2231⟩,⟨(R Z2997 u126 126),Z6850,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4413 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5318 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z6160,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7014 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7363,Z141⟩,⟨Z1095,(R Z4946 u84 84),Z1095,Z1095⟩,⟨Z1854,(R (R Z5471 u62 62) u126 126),Z1854,Z1854⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z3813,(R (R Z7470 u16 16) u80 80),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1348,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1348,Z1348⟩,⟨Z2144,Z5633,Z2144,Z2144⟩,⟨(R u120 Z2776 120),Z6766,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z558,(R (R Z4182 u62 62) u126 126),Z7750,Z558⟩,⟨(R u29 Z1472 29),Z5208,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2255,Z5902,Z2255,Z2255⟩,⟨(R u124 Z3081 124),Z6873,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z750,Z4518,Z750,Z750⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5343 u84 84),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2383 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R (R Z7073 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z7188 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z908,Z4599,Z908,Z908⟩,⟨Z1750,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1750,Z1750⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6308 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R Z7409 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),Z4985,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5526,Z1930,Z1930⟩,⟨(R u49 Z2586 49),(R Z6604 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,Z3868,Z7532,Z488⟩,⟨Z1384,Z5117,Z1384,Z1384⟩,⟨Z2182,(R (R Z5696 u62 62) u126 126),Z2182,Z2182⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6793,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4247 u62 62) u126 126),(R Z7803 u40 40),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5246 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2283,Z6012,Z2283,Z2283⟩,⟨(R u124 Z3101 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,Z7238,(R u65 Z63 65)⟩,⟨Z980,(R (R Z4704 u62 62) u126 126),Z980,Z980⟩,⟨Z1801,Z5422,Z1801,Z1801⟩,⟨(R u49 Z2492 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z290,Z3729,(R (R Z7438 u16 16) u80 80),Z290⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5019 u62 62) u126 126),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1974,(R Z5558 u127 127),Z1974,Z1974⟩,⟨(R (R Z2649 u56 56) u60 60),Z6676,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z507,Z4075,(R Z7606 u40 40),Z507⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨Z2211,(R (R Z5745 u62 62) u126 126),Z2211,Z2211⟩,⟨(R (R Z2967 u60 60) u62 62),Z6833,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z615,(R (R Z4309 u84 84) u127 127),Z615,Z615⟩,⟨(R u93 Z1531 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3274,Z6969,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,(R (R Z7302 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1009,Z4927,Z1009,Z1009⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3767,(R (R Z7457 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1323,Z5064,Z1323,Z1323⟩,⟨(R u45 Z2089 45),Z5603,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2744,Z6727,Z2744,Z2744⟩⟩,⟨⟨Z543,Z4134,(R Z7733 u40 40),Z543⟩,⟨Z1445,(R (R Z5181 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2237,(R Z5806 u127 127),Z2237,Z2237⟩,⟨Z3017,Z6855,Z3017,Z3017⟩⟩,⟨⟨Z696,Z4431,Z696,Z696⟩,⟨(R u93 Z1581 93),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z7025,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z157,Z3620,(R Z7372 u40 40),Z157⟩,⟨(R Z1116 u24 24),Z4952,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1859,(R (R Z5479 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6535,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z3823,(R (R Z7477 u16 16) u80 80),Z406⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨Z2152,(R (R Z5645 u62 62) u126 126),Z2152,Z2152⟩,⟨Z2802,Z6772,Z2802,Z2802⟩⟩,⟨⟨Z562,Z4198,(R Z7769 u40 40),Z562⟩,⟨(R u29 Z1476 29),Z5212,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2266 u60 60),Z5942,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),Z6884,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4532,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5351 u84 84) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6260,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3422,(R (R Z7077 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39428 ok39428)
