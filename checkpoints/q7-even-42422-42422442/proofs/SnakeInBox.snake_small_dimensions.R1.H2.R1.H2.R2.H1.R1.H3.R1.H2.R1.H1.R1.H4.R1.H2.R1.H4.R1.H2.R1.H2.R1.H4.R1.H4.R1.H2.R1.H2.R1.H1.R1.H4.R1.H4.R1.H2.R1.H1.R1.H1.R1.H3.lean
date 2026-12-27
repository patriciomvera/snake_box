import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172014) (lf 57349) (lf 57349)) (node (lf 64325255864371) (lf 101165002326036) (lf 64325255864371) (lf 64325255864371)) (lf 1810635) (lf 3440987)) (node (node (lf 13624270987) (lf 1130494775330652172) (lf 13624270987) (lf 13624270987)) (node (lf 2056363) (lf 8781713118765142343716) (lf 2056363) (lf 2056363)) (lf 7852564549) (lf 12080144436)) (node (node (lf 1237015) (lf 1130534359360454692) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 1153052362330144976) (lf 900805692213280796)) (node (node (lf 999903581552459926) (lf 107761266884616) (lf 999903581552459926) (lf 999903581552459926)) (lf 1712209) (lf 3359007) (lf 918834384642424872))) (node (node (node (lf 4630585349) (lf 112162400469046) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 130852890460196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761933) (lf 3309929)) (node (node (lf 10671480971) (lf 1130517865209397262) (lf 10671480971) (lf 10671480971)) (node (lf 4362592311) (lf 1062940778773020710) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 1008922877850550356)) (node (node (lf 118208171532435) (lf 1130531062167699512) (lf 118208171532435) (lf 118208171532435)) (lf 57729259970569) (lf 16577781975) (lf 109961632350236)) (node (node (lf 125356406513826) (lf 7231952413996934955016) (lf 125356406513826) (lf 125356406513826)) (lf 14295916691) (lf 3408175) (lf 376876))) (node (node (node (lf 7231862348606289805445) (lf 8265060189303468556360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 140750642741316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967038111) (lf 3383707)) (node (node (lf 10134659219) (lf 1130537656821645332) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 891820484265033796) (lf 614467) (lf 614467)) (lf 1621353597059760168) (lf 10200875032)) (node (node (lf 48932092846089) (lf 1130531063107223622) (lf 48932092846089) (lf 48932092846089)) (lf 630859) (lf 2056427) (lf 810734798640676894)) (node (node (lf 57727112241189) (lf 9445624753240890982408) (lf 57727112241189) (lf 57727112241189)) (lf 1098999269653364884) (lf 3350935) (lf 117653516058668))) (node (node (node (lf 13356032135) (lf 16845438984) (lf 13356032135) (lf 13356032135)) (node (lf 101717040857240) (lf 8560036937906308562980) (lf 101717040857240) (lf 101717040857240)) (lf 1892581) (lf 109964249595944)) (node (node (lf 117110136283283) (lf 16845946950) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289221) (lf 9445795929609149972560) (lf 117111747289221) (lf 117111747289221)) (lf 130307833233612) (lf 117657945423896)) (node (node (lf 1269907) (lf 140754333728856) (lf 1269907) (lf 1269907)) (lf 121509793800333) (lf 3449251) (lf 8265096195010743402526)) (node (node (lf 11068532865973856059404) (lf 936825694213242892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 53332287348821) (lf 3375437) (lf 918834384642424878)))) (node (node (node (node (lf 1106053) (lf 12080119860) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 134150351650836) (lf 31339638464533) (lf 31339638464533)) (lf 2056415) (lf 3318163)) (node (node (lf 24740957888517) (lf 1130517865075179532) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362575925) (lf 7674674288259443916838) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 13087719478)) (node (node (lf 47830836371475) (lf 1130511269750145062) (lf 47830836371475) (lf 47830836371475)) (lf 40136939708425) (lf 16443662547) (lf 10469359644)) (node (node (lf 319523) (lf 6125057697579801018376) (lf 319523) (lf 319523)) (lf 53331750395977) (lf 3490079) (lf 954873077803057192))) (node (node (node (lf 2483200005) (lf 963880277192015936) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 114360350015526) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3178869)) (node (node (lf 1171597) (lf 1130537656418992142) (lf 1171597) (lf 1171597)) (node (lf 4228309023) (lf 8781713119864653971494) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 14362894422)) (node (node (lf 6715326495144419672198) (lf 1130538758749208632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 57730333745161) (lf 16577896681) (lf 123155772080156)) (node (node (lf 1368103) (lf 8560117987306438590472) (lf 1368103) (lf 1368103)) (lf 48933972254741) (lf 3277107) (lf 918833285130780716))) (node (node (node (lf 1543626759) (lf 123158724870216) (lf 1543626759) (lf 1543626759)) (node (lf 31339772813337) (lf 140750776959046) (lf 31339772813337) (lf 31339772813337)) (lf 106390194929471084095537232) (lf 10201096216)) (node (node (lf 15944596496403) (lf 1130504671606538262) (lf 15944596496403) (lf 15944596496403)) (node (lf 1663171) (lf 1071964470836396100) (lf 1663171) (lf 1663171)) (lf 1621353596925313064) (lf 963853888912736280)) (node (node (lf 101715094462601) (lf 1130538759688732742) (lf 101715094462601) (lf 101715094462601)) (lf 59928820162629) (lf 1711438234930348092) (lf 100066161770526)) (node (node (lf 31338833158153) (lf 9445669789237164769288) (lf 31338833158153) (lf 31338833158153)) (lf 1761367) (lf 3473729) (lf 963880277192015916))) (node (node (node (lf 79791760605869319544422404) (lf 1130511267736879112) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 516123) (lf 828752497295687716) (lf 516123) (lf 516123)) (lf 1892515) (lf 123158389325864)) (node (node (lf 99516071190661) (lf 2056280) (lf 99516071190661) (lf 99516071190661)) (node (lf 8412670170696942895236) (lf 9445804952201567518828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1958125) (lf 7526983236581629083676)) (node (node (lf 10478164998020038606860) (lf 1130538761970434152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8707854109071898132620) (lf 3178761) (lf 98959536521256)) (node (node (lf 11142112669538808283150) (lf 91268994875406) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 48934106505241) (lf 3162451) (lf 112155286831150)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 6789149499130388987926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9224371956932425629850) (lf 3490145)) (node (node (lf 112710479093899) (lf 1130533258238197772) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074925) (lf 8781478932684030279718) (lf 4094074925) (lf 4094074925)) (lf 16443547845) (lf 954873085252239432)) (node (node (lf 118207768879251) (lf 1130533259983028262) (lf 118207768879251) (lf 118207768879251)) (lf 57730333745223) (lf 7852433461) (lf 8264961085922410414108)) (node (node (lf 1368227) (lf 8560027915313891016712) (lf 1368227) (lf 1368227)) (lf 15101206729) (lf 3326245) (lf 1008918473160097832))) (node (node (node (lf 11074084997) (lf 1008918473160097856) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 114361557975096) (lf 65424633159703) (lf 65424633159703)) (lf 6510338135) (lf 3219847)) (node (node (lf 1155209) (lf 1130504671472320532) (lf 1155209) (lf 1155209)) (node (lf 1441187619047702584) (lf 8560172056890246201400) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577847527) (lf 702645107706527768)) (node (node (lf 13745439023113) (lf 1130531062973005892) (lf 13745439023113) (lf 13745439023113)) (lf 114912455598217) (lf 16443580601) (lf 86864505962526)) (node (node (lf 88859811084653856798556166) (lf 7674728314962298044424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 102762974726248130400632852) (lf 3359031) (lf 12080021548))) (node (node (node (lf 10134560903) (lf 8265105231896812109908) (lf 10134560903) (lf 10134560903)) (node (lf 35737953542185) (lf 15570108504) (lf 35737953542185) (lf 35737953542185)) (lf 141302345490641) (lf 954870333855924252)) (node (node (lf 46732801155093) (lf 1130537656955863062) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 1044943972181147718) (lf 55531042086981) (lf 55531042086981)) (lf 1908937) (lf 100065759117336)) (node (node (lf 101165338640532) (lf 1130534362313244752) (lf 101165338640532) (lf 101165338640532)) (lf 100344827939109294114947140) (lf 8657838145) (lf 1008893184392560670)) (node (node (lf 10920724715757726105608) (lf 8707908112678497615880) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 103366625961301253300994070) (lf 3178821) (lf 963882476215304236))) (node (node (node (lf 10268778629) (lf 1130531058946473992) (lf 10268778629) (lf 10268778629)) (node (lf 1564861) (lf 9445561718239270469668) (lf 1564861) (lf 1564861)) (lf 1876069) (lf 10939121708)) (node (node (lf 117108525670533) (lf 17181925504) (lf 117108525670533) (lf 117108525670533)) (lf 98531217821732469624815622) (lf 1958097) (lf 85766202261532)) (node (node (lf 990895282651873428) (lf 1130537662861443182) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449747531) (lf 3277077) (lf 123151745122344)) (node (node (lf 3691421747) (lf 9445471634152094990350) (lf 3691421747) (lf 3691421747)) (lf 12691760790363645214744) (lf 3539285) (lf 963880277192015918)))) (node (node (node (node (lf 1597587) (lf 1008906378532094006) (lf 1597587) (lf 1597587)) (node (lf 134702591025317) (lf 108862657576996) (lf 134702591025317) (lf 134702591025317)) (lf 794717) (lf 3195235)) (node (node (lf 112710479093893) (lf 1130494775464869902) (lf 112710479093893) (lf 112710479093893)) (node (lf 499757) (lf 8707755006783841157158) (lf 499757) (lf 499757)) (lf 7449944167) (lf 13423370312)) (node (node (lf 100615582834823) (lf 1130511270958104632) (lf 100615582834823) (lf 100615582834823)) (lf 57729796874309) (lf 16443416757) (lf 954848888547180572)) (node (node (lf 29140078370853) (lf 747672310840082440) (lf 29140078370853) (lf 29140078370853)) (lf 5839167571) (lf 3391789) (lf 14362001448))) (node (node (node (lf 13221601413) (lf 14227767360) (lf 13221601413) (lf 13221601413)) (node (lf 135801968320663) (lf 114362363281476) (lf 135801968320663) (lf 135801968320663)) (lf 6376054815) (lf 3441021)) (node (node (lf 114358739894408) (lf 137998642118676) (lf 114358739894408) (lf 114358739894408)) (node (lf 1441222253865320504) (lf 8707908139066776682552) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16577781927) (lf 8264852997332330070040)) (node (node (lf 48932092846103) (lf 1130538759554515012) (lf 48932092846103) (lf 48932092846103)) (lf 8560226109437932765320) (lf 135256306679992) (lf 10603560990)) (node (node (lf 126455045701766) (lf 7674737322161552801800) (lf 126455045701766) (lf 126455045701766)) (lf 134705007206597) (lf 3391803) (lf 963870381587218476))) (node (node (node (lf 11208351879) (lf 1130480481410842632) (lf 11208351879) (lf 11208351879)) (node (lf 101717107974297) (lf 130857722298476) (lf 101717107974297) (lf 101717107974297)) (lf 140752589652176) (lf 13087506460)) (node (node (lf 99516071190675) (lf 13153894427) (lf 99516071190675) (lf 99516071190675)) (node (lf 97926681115941660810297348) (lf 1044949469739286608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693645) (lf 109961363914776)) (node (node (lf 237595) (lf 138004279394392) (lf 237595) (lf 237595)) (lf 100344827939107644646129676) (lf 3285391) (lf 7896125284738862252062)) (node (node (lf 59926403964941) (lf 9445804897225986129928) (lf 59926403964941) (lf 59926403964941)) (lf 999917328870719638) (lf 3342661) (lf 14362001452))) (node (node (node (lf 900803497552822404) (lf 1153059502443986952) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564851) (lf 8707755005684329529380) (lf 1564851) (lf 1564851)) (lf 7047258149) (lf 123158389325868)) (node (node (lf 7822122132367603810436) (lf 891802896575283236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 963880284776317062) (lf 17248886993) (lf 810733698323677212)) (node (node (lf 10551960982613777399830) (lf 8707502788712033533960) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7449698375) (lf 3440925) (lf 376872)) (node (node (lf 12148170899) (lf 9445669792535699652622) (lf 12148170899) (lf 12148170899)) (lf 679963) (lf 3211609) (lf 13690830894))))) (node (node (node (node (node (lf 286725) (lf 100067638165556) (lf 286725) (lf 286725)) (node (lf 29140480991253) (lf 107762072190996) (lf 29140480991253) (lf 29140480991253)) (lf 2056413) (lf 3473755)) (node (node (lf 7453250302387237781643) (lf 1130504670935449612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056347) (lf 9445795905419894161444) (lf 2056347) (lf 2056347)) (lf 7852564517) (lf 13087703092)) (node (node (lf 30238650343447) (lf 1130537657895387172) (lf 30238650343447) (lf 30238650343447)) (lf 44535120453701) (lf 7986913395) (lf 954848888547033116)) (node (node (lf 999903581552459918) (lf 108860778528776) (lf 999903581552459918) (lf 999903581552459918)) (lf 5436448841) (lf 3408159) (lf 123151745286184))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 134151425392676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241755165) (lf 3342697)) (node (node (lf 10671480967) (lf 1130531059349127182) (lf 10671480967) (lf 10671480967)) (node (lf 4362592303) (lf 8707908129171172032550) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 14227767363)) (node (node (lf 100615985488007) (lf 1130533261190987832) (lf 100615985488007) (lf 100615985488007)) (lf 57730333810761) (lf 16577650871) (lf 112160655638556)) (node (node (lf 125355399856260) (lf 7305739390291907379208) (lf 125355399856260) (lf 125355399856260)) (lf 14430134419) (lf 3440943) (lf 819754091852234796))) (node (node (node (lf 1006706695) (lf 112163608428616) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651826838) (lf 114362497499206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843297) (lf 954870333587488792)) (node (node (lf 14161207443) (lf 1130538756333289492) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 8560181070686570725444) (lf 680003) (lf 680003)) (lf 13282128667113555558440) (lf 10200907800)) (node (node (lf 10330573028832560988168) (lf 1130533262130511942) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 15772262603) (lf 8658002029) (lf 7527082316872943042590)) (node (node (lf 31338833174537) (lf 936823495189987336) (lf 31338833174537) (lf 31338833174537)) (lf 1098995421161226388) (lf 3375425) (lf 123151745286188))) (node (node (node (lf 1122313) (lf 1130493675550572552) (lf 1122313) (lf 1122313)) (node (lf 516157) (lf 8707610890496253411364) (lf 516157) (lf 516157)) (lf 1925349) (lf 112163272884264)) (node (node (lf 86321931657349) (lf 16846028880) (lf 86321931657349) (lf 86321931657349)) (node (lf 8412670172896167502018) (lf 9445804936808404729936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1957999) (lf 123155503644696)) (node (node (lf 1269899) (lf 1130533264412213352) (lf 1269899) (lf 1269899)) (lf 8707854109071898132676) (lf 3482023) (lf 116558836432926)) (node (node (lf 90673421238057828838834188) (lf 9445669791436188024844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 48934106603545) (lf 3457357) (lf 963870381587218478)))) (node (node (node (node (lf 1138821) (lf 109963242962996) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 936830092259754004) (lf 64325255864357) (lf 64325255864357)) (lf 1728715) (lf 3375457)) (node (node (lf 42334217805837) (lf 85221547114508) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575917) (lf 828753596807315494) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 1335360)) (node (node (lf 47832447049751) (lf 1130517866820010022) (lf 47832447049751) (lf 47832447049751)) (lf 48933703852103) (lf 16577880275) (lf 810733699129049116)) (node (node (lf 352291) (lf 6789140484234552836104) (lf 352291) (lf 352291)) (lf 14027432137) (lf 3522847) (lf 963880277192015912))) (node (node (node (lf 4630683653) (lf 1008916274136809536) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 127554489745446) (lf 31339772698647) (lf 31339772698647)) (lf 14832803997) (lf 3309941)) (node (node (lf 14026924173) (lf 1130485979774369812) (lf 14026924173) (lf 14026924173)) (node (lf 4228243487) (lf 9445795906519405789222) (lf 4228243487) (lf 4228243487)) (lf 16577798375) (lf 15033720928)) (node (node (lf 7895918115861830975622) (lf 1130512371275055172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 99135164195684672269221896) (lf 17249001657) (lf 86865713889310)) (node (node (lf 30239724216359) (lf 8707691939896383438856) (lf 30239724216359) (lf 30239724216359)) (lf 64327403610133) (lf 3375413) (lf 954862082686615596))) (node (node (node (lf 2617368583) (lf 116561923440716) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558569) (lf 13959364688) (lf 35737953558569) (lf 35737953558569)) (lf 12986944728738600517712) (lf 13087473688)) (node (node (lf 15944596496389) (lf 1130511268676403222) (lf 15944596496389) (lf 15944596496389)) (node (lf 1728707) (lf 936857580050448454) (lf 1728707) (lf 1728707)) (lf 1908967) (lf 1008889885857529880)) (node (node (lf 101715094446217) (lf 138002668650576) (lf 101715094446217) (lf 101715094446217)) (lf 44535388872717) (lf 1711438234393477180) (lf 900806791725056030)) (node (node (lf 57728185999397) (lf 1044909887320686600) (lf 57728185999397) (lf 57728185999397)) (lf 65426915254343) (lf 3506497) (lf 1008916274136809516))) (node (node (node (lf 10268778631) (lf 1130512367248523272) (lf 10268778631) (lf 10268778631)) (node (lf 417835) (lf 8560118002699601379364) (lf 417835) (lf 417835)) (lf 1990891) (lf 1335336)) (node (node (lf 117108257235077) (lf 16846225512) (lf 117108257235077) (lf 117108257235077)) (lf 8412670172895966150788) (lf 1958121) (lf 8264852999531353325596)) (node (node (lf 85837127663780156267462668) (lf 1153059508886437992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8707854107422429315212) (lf 3293449) (lf 100059182366760)) (node (node (lf 11142328850567594852390) (lf 127552879132686) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 53332287332425) (lf 3391829) (lf 116553870213166)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 8781478923887937257494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 3514795)) (node (node (lf 10537246853) (lf 1130534357749841932) (lf 10537246853) (lf 10537246853)) (node (lf 4094074909) (lf 9076626837863919976486) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 963880284506996808)) (node (node (lf 87421443301511) (lf 1130534359494672422) (lf 87421443301511) (lf 87421443301511)) (lf 48933166964745) (lf 13724904574675183108148) (lf 100066027552796)) (node (node (lf 1400995) (lf 8707601867903835865096) (lf 1400995) (lf 1400995)) (lf 15101206729) (lf 3162407) (lf 13690830888))) (node (node (node (lf 13221568645) (lf 13690830912) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 127555697705016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 794719) (lf 3375485)) (node (node (lf 14026907785) (lf 1130511268542185492) (lf 14026907785) (lf 14026907785)) (node (lf 11806492703664705601592) (lf 8707746009480191049784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911047) (lf 7526974227183351070744)) (node (node (lf 31337759301653) (lf 1130533261996294212) (lf 31337759301653) (lf 31337759301653)) (lf 128106595131529) (lf 17248886969) (lf 86865713922078)) (node (node (lf 88859811120682653817520134) (lf 882780299661443080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 102762974726246480931749908) (lf 3408183) (lf 900819985864507436))) (node (node (node (lf 11208302727) (lf 117661971955796) (lf 11208302727) (lf 11208302727)) (node (lf 35737953542169) (lf 17180917848) (lf 35737953542169) (lf 35737953542169)) (lf 141302345474257) (lf 963877533110681628)) (node (node (lf 46732801187861) (lf 16845668388) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 1062958370959065158) (lf 46734412128261) (lf 46734412128261)) (lf 7449976939) (lf 1008889885857677336)) (node (node (lf 828746454143238280) (lf 1130537660848177232) (lf 828746454143238280) (lf 828746454143238280)) (lf 100344237589254090412032012) (lf 2105569) (lf 10603724830)) (node (node (lf 10920940896786378424328) (lf 9445777875628221857800) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 103367511432038389123694614) (lf 3195205) (lf 13690830892))) (node (node (node (lf 13490004101) (lf 1130533257969762312) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 7305793448880598712356) (lf 1548467) (lf 1548467)) (lf 7315726437) (lf 109962102112300)) (node (node (lf 117110136348821) (lf 747687700647411739) (lf 117110136348821) (lf 117110136348821)) (lf 127008023060679) (lf 1941737) (lf 918820090991149084)) (node (node (lf 990895282651873420) (lf 1130538762373087342) (lf 990895282651873420) (lf 990895282651873420)) (lf 7449747527) (lf 3424537) (lf 4295344168)) (node (node (lf 7717969971) (lf 8707610878401625505806) (lf 7717969971) (lf 7717969971)) (lf 761931) (lf 3359063) (lf 1008916274136809518)))) (node (node (node (node (lf 7158066364012550996100) (lf 12214337590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 114360215797796) (lf 134702322458773) (lf 134702322458773)) (lf 6510321693) (lf 3309923)) (node (node (lf 1171471) (lf 1130504671069667342) (lf 1171471) (lf 1171471)) (node (lf 499741) (lf 8707800042780114944038) (lf 499741) (lf 499741)) (lf 7986815079) (lf 13690830915)) (node (node (lf 118207768879239) (lf 1130512370469748792) (lf 118207768879239) (lf 118207768879239)) (lf 44535120437257) (lf 1103514964915290292) (lf 963856087936139292)) (node (node (lf 88255274378863047984037892) (lf 8560036922513145774088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 102158438002440724053245970) (lf 3457325) (lf 15033172008))) (node (node (node (lf 11074183301) (lf 14362001472) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 13154058308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778271) (lf 3473789)) (node (node (lf 1204243) (lf 1130531059751780372) (lf 1204243) (lf 1204243)) (node (lf 1441222253865304120) (lf 9445777902016500924472) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 15503777959) (lf 86871619387416)) (node (node (lf 31337759285257) (lf 1153059506470518852) (lf 31337759285257) (lf 31337759285257)) (lf 1044945627757707400) (lf 140753999036600) (lf 963857187447619614)) (node (node (lf 1035927981061849222) (lf 891787498916200456) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 134704470204565) (lf 3440955) (lf 1008906378532012076))) (node (node (node (lf 13355835527) (lf 1130481580922486792) (lf 13355835527) (lf 13355835527)) (node (lf 12416639157) (lf 135255768875116) (lf 12416639157) (lf 12416639157)) (lf 843877) (lf 810734798842003486)) (node (node (lf 117108257235091) (lf 13154607172) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111747322053) (lf 1062963868517204048) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 112160387203096)) (node (node (lf 253979) (lf 138004547862616) (lf 253979) (lf 253979)) (lf 100344827939109294114897932) (lf 3293443) (lf 8265060166213724373022)) (node (node (lf 59926403915789) (lf 9445372553860781031436) (lf 59926403915789) (lf 59926403915789)) (lf 1108007568553951382) (lf 3162439) (lf 15033172012))) (node (node (node (lf 1006739467) (lf 1130481581190922252) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 1044925280483475492) (lf 1564843) (lf 1564843)) (lf 7852630117) (lf 548908)) (node (node (lf 7822230220957885309074) (lf 1130512369127571492) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1035937878814244998) (lf 2105577) (lf 85766202294300)) (node (node (lf 10551960982613777399822) (lf 90169080578056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 7449698319) (lf 3473693) (lf 900818886352863272)) (node (node (lf 12282388627) (lf 8707908115977032499214) (lf 12282388627) (lf 12282388627)) (lf 12765570287955020955674) (lf 3277145) (lf 963886874261880878))))) (node (node (node (node (node (lf 155655) (lf 954862082686713908) (lf 155655) (lf 155655)) (node (lf 64324987412517) (lf 114359142055956) (lf 64324987412517) (lf 64324987412517)) (lf 1827027) (lf 3490139)) (node (node (lf 1155085) (lf 1130511268005314572) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 9445804912619148918820) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6778560549) (lf 1008913531129298998)) (node (node (lf 47830836387863) (lf 1130538757407031332) (lf 47830836387863) (lf 47830836387863)) (lf 48933166964805) (lf 7852679251) (lf 963856087935991836)) (node (node (lf 8191210140077751713934) (lf 127552476479496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6510223437) (lf 3440927) (lf 524328))) (node (node (node (lf 2483134469) (lf 117659958689846) (lf 2483134469) (lf 2483134469)) (node (lf 9002857884217955877012) (lf 140748495257636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761885) (lf 3285391)) (node (node (lf 86871016292486) (lf 1130533258372415502) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362592287) (lf 9076843010646034153510) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 14228676692)) (node (node (lf 118208171532423) (lf 1130534360702631992) (lf 118208171532423) (lf 118208171532423)) (lf 48933703852041) (lf 1112522164304265398) (lf 116558702215196)) (node (node (lf 1026919682161262724) (lf 7674674271766769500168) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1744981) (lf 3457327) (lf 98960341893164))) (node (node (node (lf 2617319431) (lf 116561655005256) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 13288276038) (lf 1515577) (lf 1515577)) (lf 53332690018385) (lf 1008913529116033048)) (node (node (lf 7748434236364146507923) (lf 16845553686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 936856480538820676) (lf 1614019) (lf 1614019)) (lf 13282128667113555558440) (lf 900803493190025240)) (node (node (lf 10330573028832560971784) (lf 1130534361642156102) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 13758980235) (lf 8657936477) (lf 98966650126366)) (node (node (lf 57728185999399) (lf 8560226073697495678984) (lf 57728185999399) (lf 57728185999399)) (lf 9003002017000365523092) (lf 3408193) (lf 524332))) (node (node (node (lf 40134926082057) (lf 1130494775062216712) (lf 40134926082057) (lf 40134926082057)) (node (lf 516147) (lf 9445480653445977653284) (lf 516147) (lf 516147)) (lf 1876163) (lf 116561319460904)) (node (node (lf 99516339658901) (lf 720923) (lf 99516339658901) (lf 99516339658901)) (node (lf 7822338331541218279556) (lf 1062977062656868440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040935654) (lf 711654505984540700)) (node (node (lf 1286173) (lf 1130534363923857512) (lf 1286173) (lf 1286173)) (lf 8117504253868195217548) (lf 3514795) (lf 117658348077086)) (node (node (lf 61026049810471) (lf 9445804899425009385484) (lf 61026049810471) (lf 61026049810471)) (lf 53332287348809) (lf 3490125) (lf 1008906378532012078)))) (node (node (node (node (lf 1204357) (lf 8265060178308352278580) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 101165136543766) (lf 64325255864341) (lf 64325255864341)) (lf 2056403) (lf 3408225)) (node (node (lf 10537246859) (lf 137998105247756) (lf 10537246859) (lf 10537246859)) (node (lf 4362575901) (lf 8560118003799113007142) (lf 4362575901) (lf 4362575901)) (lf 15906676933) (lf 548928)) (node (node (lf 87421443301523) (lf 1130531060959739942) (lf 87421443301523) (lf 87421443301523)) (lf 57729796874311) (lf 2007157) (lf 98966515908636)) (node (node (lf 417827) (lf 7305649318299359805448) (lf 417827) (lf 417827)) (lf 14027432137) (lf 3195173) (lf 13422362664))) (node (node (node (lf 4630814725) (lf 13422362688) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 130853024677926) (lf 65424767508519) (lf 65424767508519)) (lf 14832738461) (lf 3449251)) (node (node (lf 1171593) (lf 1130493676355878932) (lf 1171593) (lf 1171593)) (node (lf 12819292319) (lf 9445804913718660546598) (lf 12819292319) (lf 12819292319)) (lf 15638257863) (lf 15033172035)) (node (node (lf 7896026202252887867526) (lf 1130517868833275972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 110514274869385) (lf 17248985321) (lf 1008893184392364062)) (node (node (lf 30239724199943) (lf 9445561702846107680776) (lf 30239724199943) (lf 30239724199943)) (lf 64327135043605) (lf 3424565) (lf 963869282075574316))) (node (node (node (lf 4764917767) (lf 117661435084876) (lf 4764917767) (lf 4764917767)) (node (lf 35737953558553) (lf 127557308317776) (lf 35737953558553) (lf 35737953558553)) (lf 12987084341976450695256) (lf 107212853018652)) (node (node (lf 29139004497941) (lf 1130531059885998102) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 8560226107782356140102) (lf 1613893) (lf 1613893)) (lf 15638257865) (lf 10200924184)) (node (node (lf 828746454143238280) (lf 1130531063778312272) (lf 828746454143238280) (lf 828746454143238280)) (lf 59928820162573) (lf 1711431637323710524) (lf 954849988058808350)) (node (node (lf 57727112224777) (lf 1062924286098604040) (lf 57727112224777) (lf 57727112224777)) (lf 48934106488855) (lf 3522881) (lf 13422362668))) (node (node (node (lf 13490004103) (lf 1130517864806744072) (lf 13490004103) (lf 13490004103)) (node (lf 417819) (lf 8707691955289546227748) (lf 417819) (lf 417819)) (lf 1925283) (lf 548904)) (node (node (lf 117110136316053) (lf 16846258284) (lf 117110136316053) (lf 117110136316053)) (lf 1630279) (lf 17248936145) (lf 86871887822876)) (node (node (lf 846763051944411276) (lf 1130534364192292972) (lf 846763051944411276) (lf 846763051944411276)) (lf 8707854109071898083468) (lf 3326217) (lf 109955994976296)) (node (node (lf 11142328850567594852366) (lf 6125057700878335901710) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332287332377) (lf 3424597) (lf 123151745286190)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (node (lf 93091568025196665124454420) (lf 91270471270436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510321749) (lf 3539297)) (node (node (lf 13758472325) (lf 1130537656284774412) (lf 13758472325) (lf 13758472325)) (node (lf 499765) (lf 9445561719338782097446) (lf 499765) (lf 499765)) (lf 15369543845) (lf 1008916280780783688)) (node (node (lf 100615985504407) (lf 1130537658029604902) (lf 100615985504407) (lf 100615985504407)) (lf 57729259986953) (lf 16443662549) (lf 900805692213428252)) (node (node (lf 1466531) (lf 9445471630853560107016) (lf 1466531) (lf 1466531)) (lf 1712329) (lf 3457321) (lf 1008922871206674472))) (node (node (node (lf 10000375941) (lf 963886874261880896) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 140749837434936) (lf 101717107859607) (lf 101717107859607)) (lf 6510338079) (lf 3391869)) (node (node (lf 1712269) (lf 1130512368053829652) (lf 1712269) (lf 1712269)) (node (lf 11806492703664705601592) (lf 7674737348549831868472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911015) (lf 8264843990133075312664)) (node (node (lf 48929945346069) (lf 1130534361507938372) (lf 48929945346069) (lf 48929945346069)) (lf 1044949476249747652) (lf 140753999134952) (lf 963857187447603230)) (node (node (lf 100066766635142) (lf 8560172030501967134728) (lf 100066766635142) (lf 100066766635142)) (lf 102762974726248130400518164) (lf 3424567) (lf 918834384642424876))) (node (node (node (lf 13355786375) (lf 123159530176596) (lf 13355786375) (lf 13355786375)) (node (lf 31339638497305) (lf 130857453863016) (lf 31339638497305) (lf 31339638497305)) (lf 123709958095056) (lf 1008913529384468508)) (node (node (lf 83418980840614172431630340) (lf 16845684774) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115943860034904130) (lf 1153030364848652358) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1941613) (lf 10201071640)) (node (node (lf 101165338640520) (lf 1130538760359821392) (lf 101165338640520) (lf 101165338640520)) (lf 100344827885064449117683724) (lf 3187075) (lf 109961766567966)) (node (node (lf 3154485291) (lf 8781713103371979554824) (lf 3154485291) (lf 3154485291)) (lf 135804116066455) (lf 3260741) (lf 963886874261880876))) (node (node (node (lf 110511187370117) (lf 1130534357481406472) (lf 110511187370117) (lf 110511187370117)) (node (lf 1548459) (lf 882795692824231972) (lf 1548459) (lf 1548459)) (lf 7852597349) (lf 112161125400620)) (node (node (lf 117110136283269) (lf 828752495148040219) (lf 117110136283269) (lf 117110136283269)) (lf 118210990497927) (lf 2105581) (lf 1008892084880736284)) (node (node (lf 8117414155484147122316) (lf 1130538762775740532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5436399631) (lf 3375389) (lf 117653515911208)) (node (node (lf 92487031301390908245950482) (lf 9445624756539425865742) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 761883) (lf 3408215) (lf 13422362670)))) (node (node (node (node (lf 872488965) (lf 109963377180726) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 11006574628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761941) (lf 3178857)) (node (node (lf 25840603750411) (lf 1130511268139532302) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058205) (lf 9445669805729839185958) (lf 12685058205) (lf 12685058205)) (lf 7047274567) (lf 13691805772)) (node (node (lf 118209782161559) (lf 1130517868027969592) (lf 118209782161559) (lf 118209782161559)) (lf 57730333745221) (lf 2023543) (lf 1008892084880932892)) (node (node (lf 88255274414891845003001860) (lf 8707610875103090622472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14430150867) (lf 3506477) (lf 4295344172))) (node (node (node (lf 13221666949) (lf 15033172032) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 127556503011396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321431) (lf 3506557)) (node (node (lf 1543675923) (lf 1130533258775068692) (lf 1543675923) (lf 1543675923)) (node (lf 565315) (lf 9076870042139403075640) (lf 565315) (lf 565315)) (lf 1908841) (lf 918817891967893528)) (node (node (lf 48929945329673) (lf 1130517868967493702) (lf 48929945329673) (lf 48929945329673)) (lf 1044949476249747592) (lf 140753864818872) (lf 1008893184392413214)) (node (node (lf 31338833174565) (lf 8560181037701221892104) (lf 31338833174565) (lf 31338833174565)) (lf 1098999269653364932) (lf 3473723) (lf 12214255660))) (node (node (node (lf 11208417415) (lf 1130484879457419272) (lf 11208417415) (lf 11208417415)) (node (lf 12416639129) (lf 6789149506826970382372) (lf 12416639129) (lf 12416639129)) (lf 942183) (lf 86865915412510)) (node (node (lf 99516339626131) (lf 16845930564) (lf 99516339626131) (lf 99516339626131)) (node (lf 117111478853765) (lf 1071971067906162768) (lf 117111478853765) (lf 117111478853765)) (lf 15906726093) (lf 8265096191712208519192)) (node (node (lf 1286299) (lf 138004682096728) (lf 1286299) (lf 1286299)) (lf 112713566560397) (lf 3318163) (lf 112160789856286)) (node (node (lf 11068316684945203691532) (lf 882782498684698636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1108003719927611542) (lf 3260743) (lf 1008905279020367918))) (node (node (node (lf 9597722763) (lf 1130484879725854732) (lf 9597722763) (lf 9597722763)) (node (lf 2056383) (lf 8707908128071660404772) (lf 2056383) (lf 2056383)) (lf 7315693637) (lf 548910)) (node (node (lf 7822230218758660702340) (lf 137999715860516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8486466154191170060422) (lf 1908945) (lf 10469343260)) (node (node (lf 855771350710796430) (lf 91268592222216) (lf 855771350710796430) (lf 855771350710796430)) (lf 7449665551) (lf 3490077) (lf 918833285130780712)) (node (node (lf 1482805) (lf 9445795893325266255886) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3359067) (lf 14227767342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905279020466228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 9932832788) (lf 64324987412501) (lf 64324987412501)) (lf 1827019) (lf 3539291)) (node (node (lf 24740957888523) (lf 1130512367516958732) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548349) (lf 7231952430489609371686) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 12214362166)) (node (node (lf 47832447000599) (lf 1130504672680280102) (lf 47832447000599) (lf 47832447000599)) (lf 57729259987013) (lf 7852679219) (lf 1008892084880785436)) (node (node (lf 303139) (lf 140746616209416) (lf 303139) (lf 303139)) (lf 6510223433) (lf 3473695) (lf 918844280247222312))) (node (node (node (lf 4630618117) (lf 123157516910646) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 101166210285606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101305045) (lf 3482023)) (node (node (lf 9597722761) (lf 1130534357884059662) (lf 9597722761) (lf 9597722761)) (node (lf 4228309039) (lf 9445777892120896274470) (lf 4228309039) (lf 4228309039)) (lf 6912794663) (lf 14362001475)) (node (node (lf 118209782210711) (lf 1130537659237564472) (lf 118209782210711) (lf 118209782210711)) (lf 57729796874249) (lf 17249001717) (lf 117658213859356)) (node (node (lf 1026919682161262724) (lf 828737104132898824) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 64327403610181) (lf 3506479) (lf 900818886352863276))) (node (node (node (lf 4764803079) (lf 117661166649416) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558581) (lf 127556637229126) (lf 35737953558581) (lf 35737953558581)) (lf 70925010280529) (lf 10200834072)) (node (node (lf 1220629) (lf 1130493676490096662) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1044942872669519940) (lf 1630403) (lf 1630403)) (lf 1621353597059530792) (lf 954846689523777560)) (node (node (lf 84122774184073) (lf 1130537660177088582) (lf 84122774184073) (lf 84122774184073)) (lf 1679437) (lf 1711438234930479164) (lf 8264961087021922041886)) (node (node (lf 57727112241161) (lf 8707800026287440527368) (lf 57727112241161) (lf 57727112241161)) (lf 1098999269653250196) (lf 3440961) (lf 954873077803057196))) (node (node (node (lf 9740205152082650513412) (lf 1130504670667014152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516139) (lf 7305739405685070168100) (lf 516139) (lf 516139)) (lf 1925351) (lf 117660831105064)) (node (node (lf 117108525703317) (lf 1269848) (lf 117108525703317) (lf 117108525703317)) (node (lf 8412634141899923931268) (lf 1071986461069115480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960233) (lf 711654507326717980)) (node (node (lf 10478164998020038606868) (lf 1130537662458789992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8707800064226900869260) (lf 3547567) (lf 123155906297886)) (node (node (lf 61026049777679) (lf 90169483231246) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348761) (lf 3457359) (lf 12214255662)))) (node (node (node (node (lf 1597573) (lf 112162266251316) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 114359276273686) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 3473761)) (node (node (lf 13758472331) (lf 1130531059214909452) (lf 13758472331) (lf 13758472331)) (node (lf 532541) (lf 8707691956389057855526) (lf 532541) (lf 532541)) (lf 15906676901) (lf 1597504)) (node (node (lf 100615582834835) (lf 1062940778772611099) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453641) (lf 7852679253) (lf 819740898383806492)) (node (node (lf 1351843) (lf 738665111585325064) (lf 1351843) (lf 1351843)) (lf 1712333) (lf 3309861) (lf 954875276826345512))) (node (node (node (lf 10000343173) (lf 963882476215304256) (lf 10000343173) (lf 10000343173)) (node (lf 65424633258007) (lf 140748629475366) (lf 65424633258007) (lf 65424633258007)) (lf 1826911) (lf 3187075)) (node (node (lf 14026924169) (lf 1130494775867523092) (lf 14026924169) (lf 14026924169)) (node (lf 12819284126) (lf 7305793459875714990136) (lf 12819284126) (lf 12819284126)) (lf 15638257831) (lf 15033983072)) (node (node (lf 1253401) (lf 138001863344196) (lf 1253401) (lf 1253401)) (lf 114912455614601) (lf 17248985273) (lf 10603528222)) (node (node (lf 56628540203047) (lf 7305793433487435923464) (lf 56628540203047) (lf 56628540203047)) (lf 102762974726248130400632900) (lf 3506485) (lf 1008905279020367916))) (node (node (node (lf 4765048839) (lf 123158993305676) (lf 4765048839) (lf 4765048839)) (node (lf 31339772715033) (lf 129756331606096) (lf 31339772715033) (lf 31339772715033)) (lf 12987084341976450695248) (lf 900827138327379996)) (node (node (lf 46731190542357) (lf 1130533258909286422) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 9445669823322025230406) (lf 46734412161093) (lf 46734412161093)) (lf 15638257865) (lf 98966247473176)) (node (node (lf 84122707067016) (lf 1130533262801600592) (lf 84122707067016) (lf 84122707067016)) (lf 59928551661581) (lf 2105473) (lf 963857187447767070)) (node (node (lf 57728185999369) (lf 1152996279988191240) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038939215151174) (lf 3547567) (lf 954875276826345516))) (node (node (node (lf 110511187370119) (lf 137997836812296) (lf 110511187370119) (lf 110511187370119)) (node (lf 11584834534455200006170) (lf 8781478931584518651940) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8929278100447367282850) (lf 1597480)) (node (node (lf 99516339626117) (lf 16846274670) (lf 99516339626117) (lf 99516339626117)) (lf 5839069255) (lf 2105583) (lf 85764860084252)) (node (node (lf 990878240020267148) (lf 1130537662727225452) (lf 990878240020267148) (lf 990878240020267148)) (lf 5436432455) (lf 3195157) (lf 116553870049320)) (node (node (lf 1466419) (lf 8707601871202370748430) (lf 1466419) (lf 1466419)) (lf 53332287234073) (lf 3490133) (lf 524334)))) (node (node (node (node (lf 1204363) (lf 954863182198341686) (lf 1204363) (lf 1204363)) (node (lf 101716973625493) (lf 101166076067876) (lf 101716973625493) (lf 101716973625493)) (lf 6510321741) (lf 3162467)) (node (node (lf 13758603405) (lf 1130493675953225742) (lf 13758603405) (lf 13758603405)) (node (lf 4094009373) (lf 7674737338654227218470) (lf 4094009373) (lf 4094009373)) (lf 1892455) (lf 13422362691)) (node (node (lf 118208171548823) (lf 1153059504457252902) (lf 118208171548823) (lf 118208171548823)) (lf 48933703852101) (lf 16443547861) (lf 918820090991345692)) (node (node (lf 1351717) (lf 6789149491433807593480) (lf 1351717) (lf 1351717)) (lf 1843409) (lf 3375405) (lf 14227767336))) (node (node (node (lf 11074117765) (lf 1008922871206674496) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 108864805060676) (lf 135802102669479) (lf 135802102669479)) (lf 778327) (lf 3416479)) (node (node (lf 1712265) (lf 1130517865612050452) (lf 1712265) (lf 1712265)) (node (lf 1441222253865320508) (lf 8560181064089500958776) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16577781959) (lf 85772107743256)) (node (node (lf 48929945346057) (lf 1130537660042870852) (lf 48929945346057) (lf 48929945346057)) (lf 936859236700815496) (lf 1153056760913526968) (lf 1008893184392396830)) (node (node (lf 126456052375714) (lf 8707745983091911983112) (lf 126456052375714) (lf 126456052375714)) (lf 134704470319301) (lf 3359035) (lf 954863182198259756))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (node (lf 35737953443865) (lf 140753058660456) (lf 35737953443865) (lf 35737953443865)) (lf 140752589668560) (lf 10469531676)) (node (node (lf 86321931657363) (lf 16845832248) (lf 86321931657363) (lf 86321931657363)) (node (lf 97926681079912863791333380) (lf 9445804931310846591046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742765) (lf 7822320290746845429784)) (node (node (lf 101165338624136) (lf 1153059507275825232) (lf 101165338624136) (lf 101165338624136)) (lf 100344827939109294114947084) (lf 3260675) (lf 7822338308443889827870)) (node (node (lf 128654337392778) (lf 9445795890026731372552) (lf 128654337392778) (lf 128654337392778)) (lf 1108007568553951430) (lf 3293509) (lf 14227767340))) (node (node (node (lf 13490135177) (lf 1130537656016338952) (lf 13490135177) (lf 13490135177)) (node (lf 2056381) (lf 891802892078989348) (lf 2056381) (lf 2056381)) (lf 7047258181) (lf 112163272884268)) (node (node (lf 6641530511650192507012) (lf 1130504672546062372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1035945575462789314) (lf 1941713) (lf 85764994334748)) (node (node (lf 1302559) (lf 1153059509691744372) (lf 1302559) (lf 1302559)) (lf 7449747471) (lf 3391773) (lf 123151745138728)) (node (node (lf 12282405043) (lf 936826793724870670) (lf 12282405043) (lf 12282405043)) (lf 778323) (lf 3424599) (lf 1008918473160097838)))) (node (node (node (node (lf 2483101701) (lf 8265060179407863906358) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 127554355527716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241820701) (lf 3211625)) (node (node (lf 3154370575) (lf 1130512367651176462) (lf 3154370575) (lf 3154370575)) (node (lf 1564735) (lf 1044926379995103270) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 963886881576763476)) (node (node (lf 100615985488019) (lf 138001058037816) (lf 100615985488019) (lf 100615985488019)) (lf 48933166948361) (lf 16577880279) (lf 10469507100)) (node (node (lf 98967120789636) (lf 9445480638052814864392) (lf 98967120789636) (lf 98967120789636)) (lf 16309199059) (lf 3359023) (lf 116553870065708))) (node (node (node (lf 13221798021) (lf 7822338331533634011208) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 134153572876356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321375) (lf 3539325)) (node (node (lf 3422724115) (lf 1130534358286712852) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 7674737355146901635140) (lf 581699) (lf 581699)) (lf 1621353597059760200) (lf 1008889885857480728)) (node (node (lf 48932092846101) (lf 138001997561926) (lf 48932092846101) (lf 48932092846101)) (lf 1044949476249731208) (lf 2056435) (lf 10603577374)) (node (node (lf 22542605918217) (lf 8707754990291166740488) (lf 22542605918217) (lf 22542605918217)) (lf 990909030104334484) (lf 3506491) (lf 116553870213164))) (node (node (node (lf 13355901063) (lf 1130485978969063432) (lf 13355901063) (lf 13355901063)) (node (lf 12416622745) (lf 747687704002871332) (lf 12416622745) (lf 12416622745)) (lf 106994141370981130044981282) (lf 10603749406)) (node (node (lf 117108525670547) (lf 13288824902) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377247941) (lf 1153035862406791248) (lf 125908377247941) (lf 125908377247941)) (lf 15906676941) (lf 116558433779736)) (node (node (lf 1302683) (lf 138005084799064) (lf 1302683) (lf 1302683)) (lf 130306155323589) (lf 3350935) (lf 7896161313535881281566)) (node (node (lf 11068532865973856059428) (lf 9445624755439914237964) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1108007568553853078) (lf 3457353) (lf 12080021550))) (node (node (node (lf 13624254603) (lf 1130485979237498892) (lf 13624254603) (lf 13624254603)) (node (lf 2056371) (lf 9445777891021384646692) (lf 2056371) (lf 2056371)) (lf 7315693605) (lf 1008913530995081268)) (node (node (lf 7822230220957885309060) (lf 1062939679260966939) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1035945575395639430) (lf 2105553) (lf 85766202310684)) (node (node (lf 999886538786652302) (lf 101164197019656) (lf 999886538786652302) (lf 999886538786652302)) (lf 12322920488879407054862) (lf 3522845) (lf 1008905279020367912)) (node (node (lf 31339638579237) (lf 9445804900524521013262) (lf 31339638579237) (lf 31339638579237)) (lf 1810643) (lf 3391835) (lf 14362001454))))))
set_option maxRecDepth 524288 in
private def p18211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ae1dd856a85f3015417c461b868a020a309c8f911f61042304cb0d0c11184630484770056187c2e982d88c1311dc261460789660bf2302c34b1669180e1ba8a188c03023400d45ff896a06e22fec5fd14ee0c0c53a45fd862e0c2c53945cf88ee2d322b8c47309810bee2b8800685e312ec17e40ff883603fa0cec31505f5059e0ac816682f7056c0bd4187830e06720b4c15902d105ae0ac816a85ab0af416a417982b605e215fc2bf05e106c60c481b08b9b0c742e6458b8b9e162a2bfc5cf0afd16ee30985ba8bdf184c30845e58c2617ba2e0c6130bc915b62e0856c8ab718242ad45e38c4e178a2efc6270bbd165631385948b5b18b42d645b98c6e16e22abc6370aad16f632085bc8b6319042d841f58c4a07d21cdc62f0735117e30d845e87f7181c1fd45e98c020fea2dfc60307f516f62fe83fa8b7718141fd45b98bfe0fea1cdc5e9073509be2df826e8b5316ec13745738b7a09ba2abc5b904dd07d62d481f4800f155c003455b8ab6001a1b0c15d06c111fe1898630844f0b1c11341a7831e069a012c47f0049075e21d8b288053072c0144161858a15ca062c1610189064e0c981d6836f06440db416d82ba05b20b7c15d02dd05d60ae8174834b063c0d241a1831e06820d1c18f03450b9616282e485d70b1417542fd858e0bf20cfc18f033d05fe0af817e830b057c0c2417d82be05f257cc29b15f10b9e16282e685c70b1417146d7858a1b5a5c0c10d00352d0e18e8b788367127c0c48b4303652dfe2918538865b0cb458f4b7d80aa2c4a5afc3fb04de2d7c30245cd805617325bdc05509662c7a5afc6130b7d03f60fe80fc8baf2d7c2eb4b7980562ccc58685cc96872d0c2624b11832209745884afb885a2bea5b2c19116c917ae31b85ea8b9b0af423b85cc96ef2c241584b75857e2dd22fcc0610bf10b6615e82d8963701740c8823916352dce0c88b7296eb0f341784b73846a2c425b8c07f08212d9625c8b6488b315b422c84c296d7052c5b54b6f88520f025b6c481075a144a5b5c02f00f116de32085b704dd2da60c88b1096cf148c12043c7828e01e21e1c3c307fe0f1a5a5c52307b90ba616282e886c310ac0b7435d86c20d742084631808e128a30cc6310c32117a0ddc191037515762ae85d6894b062402284a516952d9611b81ba96c715dc2c14b6180420f7a251c2bf09460f2c1784b5f96be12fa235c4b10a4a11ac2724b5f8c121882202c5db0c390f7e15e8481074e0b621eec3dd080a0f7a58ec06116392d761ce83da8b9b0ea416c456b858a173217dcb4d008e188403482438c1215aa120c24104f2090a014c187005104a6006800902510bde16382f6844f016c17d4223844e09cc1114b1180c22c425adc11708820f6a5acc0e708560f025abc28f05321e925aac5510f3528ce5aa8b57143e07245194b57839a073c50b4b55930a25fc0e5897a96a7063c01b819e96a30a9421a8b2e8c470e443114afb802e024457d4b4f8c76166e313859a969b127426241a7892a069a311c55308ad11662e08622833713bc29e4025830e00940ed819a88af11641fe84568b6b18b42da417382ba05ca21fc43f08a92d2e11681b296930afc02782f0968f00f407c4b45832212d423745698b2615a25a1c5930c392d06193830d10d52cfe493820911812cf61d78b3b8c7217b631685ec8a1711bc29f850b08212ce615182b28a8f0a3c2a342d7857a0b5a2edc62f0bb52cde0c3819a8a1314fc2844b35857a11dc18c82d68a1314242084029841211e4014819c966711dc18e84c49663030407c4617855a185a597c3f308992cb621482db06c92cae0ad82a9020605e2594c15b0556027c0bd45fb854617ea593c29909b6152a592c44f07e70adc1adc6110c26172a0c0c15f03010d561aa83f306b503fe0ac844d0756059a07dc0fb001a03fa591c18f0062124c10c81a48ae700f417242ff80be0bfa1eac62d0ae50bfe16383d5096e0bfa0dcc19103710ee60c884bb03710ede1db83b9082118ae21483688bf70a3c15b45598ab217ec1f841b5832206d22b7c39d0821001600280010add15762ae862a9643163430f46d7892a00fc173456f81aa15bc1f8458d8c6216322c8c4ad163d157e1d486d682c7157c2c8408382c6020a2fbc6250bf516062fb858085f30b1c17c4b1f858e0bea58ec2c716392c6658c8580963b12ec17d4b1b897206ea58cc6410c152c5e07880df003503ae06d80eb003505c62158170962b10a41df4b13858e0bfa2fcc2c709760bfa2b8c6250ae115be2fc856e8ba718c42e94b11897606ea2f9c6410be5179e2bb860c8ac7158c2f345998c6e1662587c6350c1917de32086328ac315842fb458f8bae18242c745f98c6217e2586c5d30c62187a585c5650c792c262e285778c6e15da583caff05652c1616482cb08212c0e063850d07812c060ac842502cd2bfe31a85c495fb0a7407282b895f705cc0b7829d01f92be6212854895ef03b40ab461782be04540c045cd89220ba22c9c62f0b25159e2b385cc8aab155430b845e8b4b189c2d2459f8c82167a57ac0c10035060e0af818295e70e741e046358c6e18d2578c5c30b1319042c0457d8c2616222b2c5650af90aee219844e82e305740738170857305740b842638576098c15c4aef82b2106c146816695db056c21a82a502f12bae12682a10571) (ReplayFast.packedGroup 6 0xa6c637816697e703bc5f94c71832e0872637cb0b15f131b65f18c6b8b3615ea634c2a30bf607545eb85c296570374077801a887710ec5954c67807e0872632cb09056d318e57882b698c30b6c1b34c5f8446317601f83c28c230eb43084c5b85460a9439e4c598bf6170c62bc58903ad30fe06c801a8abb1574240468583f2006a334c685049619a2514c42905b630fc1de41ed83ae0aac0f649eb81da30ea0c9c343068a064a4f4ca4d1436070451449e793d2279c0e089ea98a70a8c6294c559612098a629c2a10fc9314616282c70669313e60b8b2a96fb0cfc5be8334989b014c0da462985b60d8a289c6290a25312e079817480fb10ac03e4c498b12170c1584c478b362f8a622c4d10a79310e0808150988300dc0d14b8f853a2e3a61fc40b06c530f607683c298770b6c1e14c3984ae098a30cc50f0c3130de371824d104d30d60eb876698670a7415c4c1d83561e6a0cec3070339239e19488e68abf0c7c2af4c0f893e3072040c15d0101301e1478c0697530a5c5d44b91808a303a034c31300d112162428b9095f7002c57d43c188560f02618c49914312fa614a8be8985f0e745ed4357870a0d5a5d8c293176111660e6845886db01141b6439b85860e6a0fac18d03e9137e14b84de984b0a6c6124569805a15a2604c49318112f2e20e8bca979f0c7c5b04481805612025d7c299179d2e3e2158bae877712441dd403f807e2e3a178c06105e1069e01f81a689bf108c26f4c2d88462ddc26f407d857205cc03e8b1698571074067829b02cd0f0607985190781223604b8be0911710c420d844c81ab2234445841080f701ec01180d4985310e40828178977f14645df4c27822a0ab411d4c25884a05a2609c42d02e506760108477033a127423b8b4d0042187c30e85d30bb60b641f18c1291cf11dc2eb8b6081fb174c2c680fc877700f41dd422b80a203040a3812c836708ac0d948df91b6239c18288de966f00b42428b368abf04f42af4c2388ee0b5a610c0370b4d2db601d85a68abb15745b64c1f8062169a60ec473038e130a60dc4250536152a60cc1d7182f2bc415a43b980c20ee25b2c5c505610d7e2cd85c885f72d941ed40d585f60352198c48d00660cc41af4c15860e173a5f4c0d117d1182624e830d0c11116602384589827011c15f4c1189361312318c63100cd0d7e1af82e680d3011c0e48068981f070c034c14100d1119e23384e0981b0d3c19082d697df10d45f74c0b854a0ad22acc3cb0ab2128a604c2190341137e045816889bb137426f846e97530e1420b808b02d22ea41ab4c078aa210645e24c058882148c09383da810310ac040807d082209dc0b94c0388362ec2600c121024a006a1abc41706ad2ffe1568441024e06025fec43110752fee156811502f92fe6220811702fd2fde220811703012fd6156812302f92fce04c817497e3102c20383da97df05ec5f6cb1908992fae21a875297d31074288854d16762f9e1cc83e307612e8e2108ba3179d2f96072822297c70a2c5ef4a63932629f40e38a6297c3039c1b04bd1853a2f42593c417176e2c9a5efc1d503c12f761cc85bc97b7039c1df4bd9812e05ba5ebc59f03d12f5625c81b697a701640da455b8ab618e20ffc1ff0b6d08462d6821097a303940b645a7891e068a2cbc5b70b2e077a0f6c5a703d9179604f81e88b5f01740da45ab891e06822d3c57d0b4d0fe60d581e88407080c0b54213842616ac2d785b70bca0fe41d84bcf89b610842a64bcd88422c9a1abc34106ad156e2f683b088bf156c22f4bcb852a14442a44bc9880e0da22ddc5bb0c792f1e1478b070a912f161598bc395fe152a5e0c3c108160da21a8cba706a10e5e2a98396977f03b41e04bbd896a06da5ddc3a1018917c62bf85f097730e741ec4397872e115a5dbc63d0bde11225dacb4f03bd15ce2b985a503d52ece25b82f6976303340b34baf81e60ae25d6c20503c52eae25781b69753178c2bd4ba78b8218f25d2c49303412e8e31d85e306ad2e8601d819e973f12240d04af58342067c23080090371163e24484838062068a1efc02d0906163c1ef405780ae2bd2318c2430c4218c2240c3ad09012e7602c85fe892b090c03340fd890a03f210dc03b0926086c0d242eb892a00fc1754459893a0c5400f847908b12e6e010806888b31164033436d83ce0db22b5c03d0ad52e661ab85bf8bc616fa5cbc2170349120e10584828ad3121416b44838906061a0d8c4a1008a079c033856903612e4601683071722061a5cac461163d2e4e08880c4829301440a480789723163430f8b4c82c700b42428b91041217640b1818697230ea416c4b8f892a068a2eecb75079a15662ac85dc971b00c40cf4b8b805213062c6861f09812e261228150970f039414e842d057103f601682d9030e0e9407e436d893e071c0d8436786ce10041b646098c121812539c47714e52dd60268b74970b0e645c1c44d0b7218321ddc3bb05d52ca61a48b348c07180c4f34a778aee2bba53ac27502e5286623984be8c07180c50c89e694e7175c3024a1980aa286c1bb8b130966288247cc61f097d19062de857488b7174c30f845a8c6f0384062463188ea1312302c0270c09120624082d88c5f07e4062462d8852189e1df862588160d92264c0530bfd131e17382e509220f0222dc4c908b6131a301c6031435)) (q (ReplayFast.packedGroup 6 0x12c4a6831712b1012e0c481fd00f204bc15e8281081e02bc05988a3111e020c025801b19e602ec45d807b07522562256c18f091212b269dc31f12b134e619f8b1e9a07008459445258a8214fc1638d02847314fc25c82390a49349e22d8bce981b21b4191886e8a17150469344ad8a8214fc16384ac8507150420782830812100c49c892b058e142a29ec4ff0a79007600e8473181934de1a782d697370c845cd4d3592b20c544374d319a6224bc18c894a9a67247c188891a85f30f6c17c4d31863a0c8c4964d2f91d20c8c4714d2d9a5a0c3418c892a9a5b24f4183892c9a5734ac1838311125d34ae49f831d125534a6198896e9a4f12cc2724d2588f60e9c1a482d49a47250c198893c9693256c198894a95bf11dc23a89368c4b10a431283c495ab085c5a94a1592fa07340e38a14959f0a9421a8b24939f17142e585770c6a17bc338c0ff15f10f1e028802f078d079e0ed81e70ce127064e089cf15aa0c3c56f49cf86260c9456749c1939e272418589c087e3025c1b34137826e0f341f844a7894e2d22690ca17144e06fc4bf4d1f98ca2bba68ec4270779346e20584010779346605883669a2f10a41de42f185e2148c5b44d158bce112a689cc9b16c605e2688c1991435343e26683348ab72f2c288855a97b7159c131406988562f6a00fc01f00d12bee0ae8afa821b036c0864c038526300a171c28d05c5343629183d69a170a8c15087e698bb0a5c0b44b4b823a2d2a076c0ed0a323174642469f8d3e1a4c1f0869098e70a3c6394c8584be321234fc3e507d61a7a171cca102d1036606c82e29a1310d4218876496172c2c5e64d07854a30a2682c60d089d340e25d846e956f1b0c1f787cc807300e417349a393420c1c4d14ab195620c2455b4d018b8a0aca5c9c4e1172533fe1468b24972726cc5c989ca99fb03940ab4c4b853a312a0fcc3a103f133ee146816889c31384563830915a133e627089b317270c1c4dd44e1862a0c8456042e5891e1382171c3a31725058636b82e302c21244111422184420b9267bcaf1047530fe39283ed0d6d30b61f687fc96570a5c6164221853a03bc01c816c832b0a740ca8221043e063c5954637851e302a04ac095003507e60fc86368ee70aac3b94b9383f22e4a233c46108cd17ae2f583ae806b00d461f4cf595962b6418a89c2844b09e4138822499e700bc61f807897db091415a4a9f963205e2530c43517da05e252ec431089926265308a8d14ba07040e68988951b29840e781c5131129764c581c714b929865308a8d037a07244c44a8d951a06fc4d44a6194d629840e1899094f729ec54f81c1039a266254fc98f038e297a53dca7b139606fc54f4cf18bde113a64cc28f19323222609c097182533be21a82a519db113c58c817a99d7305c0bd4ce985562fba673c3ff018932e621883ce9747136c14c8ba28a2b145465c4ce589be2c2411d4ce38b32077a670c1d503d5337e01f85ab19bb2d4c1b34cdb83e2330a617c42b185d026621680e301313366147824717962bfe57f8b3896bb11045ae4cd78b8608ea04cc09902dd335614482b699a70a3c2a54cd18a3e148426e450b896e142a667c0d117cd331e2308cc699870754148855696030a542a642058b32155c10281de835f160c2c385570b4a07bc0d781e884d7330c58041a984d607bc0d481e880830b840204ccd89aa14342a64cc596022be40638cc4999733045858bca9993094c6508bb0998f118c27245a98a4614ea103c6330aea0a4c580820715f107660ec85b6842308442d444398872215a256c4ad08dd33162868af2984f0a6c662423f97f6045411f8c268483148c08e824098c30e2c6304cc58aee18d4580820d15f1330e1078af899830a4c20f80d302cd32fe15082b4997b15dc0b34cbb810a0d9a65cc51708dd266e212829b1336309265bc2cb058a0ef258ac2210076087a07ac2e101ea2c5265ac42906d6102c1e24c37995600c410e46d3986e2064369824f0f0514b62968a32933f07144cf4cb390ee150c4394cb1807e0d9a657c39d195b0b6c58a4cab843a1a140d14b4f969e078a654c39d08520b6c1de4ca78246047c00d498588522bca2b7c4290add25f64c2897d038225ea5f9c42d053a2fca11dc28b056d06a60d4823a991b031c5f34c81855a3232079c519085603ca635c50d19011a1610e84930441017e02f812c850b2d3c2a640f381e62bca0c9c1930509117e63581e0835f06a411e41ad835e06b422f41dd8d0a0772652c1d503b91a16063868499332bfc15b4c9795fe2be24cdc57f193108fe64b823e932f0aac3b34989932e26240e5899a9947103420183be99432c2415a4c9d883e327264fc41f051a3276067816699370a6c5804c91810a324264cc63f0a9926564ca899e992f12e402c81b8992b32540e481c3142932564be81bd12f5324e27d8a32992315946124c8f80a204b2646c523024e08fa625c42b18950f765ea8b69036a01741ee4995932a07044e94c8b824a05fa5e0c429178132261478548990f00fc1114c858a3203b41114c8389a20cf2640c197043d0f4e08083d298ff18ec5d74685832e088a0cac1950d0931f65858c2497930ff45e4441388262bf2120c24107722d2a63dc4d10a712e060898b8098f33194580410d821a2eea63bc39d16b131d6155817a98e718d42a54c6f884a) (ReplayFast.packedGroup 6 0x139210cc01d03670d8c09b413d893a29ca05dc37311dd01e600e892d00f202ec2758930826f150417240bb803a24b4002837306ea24d444e8b9d1212071c0568868808f139449a4005803a00141b18541008e0b944994047803a0d8c02582d1008e06ca03cc3731269011e244804b031e04da002c01d06c6012c2a0853f031e02ec09e8489000a0d2424a8786800b04f42448047018e0074025818f00f2328c29f851b0a5214c40fe894b12aa24741d4800480f3031c2a0853f080610341e2895308fe0eb43328078827b02ec023802b018e00741b1804b0806103409e8493078a086424e822d0c22254a116cb29161a173a10cc94d12ce0d241d6878e827b02ec023802b003a0d8c0258c41027a25341a48792827b11f424e84c30c3e174c594804d111102ee00e83630a8202ec172894e826f150429f82188177011c063801d05da012c2a0853f031e328c05d8493027a08b41d487890cca04da116c5410a7e256410cc4cb09a21984237413d881e1024201840d093a2d0c304895b1842035205dc047018e328c00e82ed009602ec25e83350f120ea41d6895e8177011c0638ca3003a0d8c176804b017608641d687890cca0cd409e85410a7e063c610848f00f2223a05dc0c704ee100c042834b02ea1e3c37983ad01a6033c4b3877d0d7a097c11640478806103405d821b077a011a10cc96f18422252023c0bb007600741b182ed0096011c10c82d31112129c19c8787069e169c4a744a78436254c01d804b0a8214fc0c784890b4e253c1a7847f092b198c03c42d3803a3084169894e88ff1e241d3894a85a700741b182ed00963104244833905a31e1c26d876c8433011c00e82190162222210cc047003a02ec5b6894f069e086207dc2770806085c0a580fb016205ca026c0271a6d011e05d821906920d2c0268046827b12242a0853f031e25bc09e846f09520dcc4b6413d8cca0e9c4ad404d8912310444884e706e6224a023c34b0692012c09e81b30f120b44169804d08fe223c42c8047182a1254310404d80960f1c026847f984223b2026c883111e013443f41b3803a0bb419a404d809a06cc1b9847f11022e74449447f86ea21ea09ec21b003a0bb40258961042e123c09e896e847b0d8c3c9422d924e198c2a0853f04fa09fc0c7848908de12bc255823d122a25d41168780843300741b1866300961e1c17685410a7e063c19a848900f102ee00e836305da012c45b82190f0e328c05d878f11720cdc1d38b23118108661a4834b117a308443e40bb91720074176804b04ee09fc0c78ca30176124c2448685118204f619a8cf281770bb42a0853f0812103405d83d711860f2c333878b026f343c23740bb916e150429f8373117e12c4237866101671344628401d809623a400e8b61093a02cc10d8ca311ba2ccc5a1861d0bb62dd445580bb11862c6c45784a716920f843cb40bb85da1024206851d07960f5c3cc40b396c2127400e88e909fa0bb40258403081a0ef456f80bb126e131430e85db16ea232c09b83ab116602cc19d878c826f103420183bd00961e2405b833a81772d8400e88e9033a103420183bd093a012c05d83a7075221dc46080b31666234430e85db16e902ee2068403077a1e5c00ec8e909fa0bb4025853f016e0cec00e893110e2011c05d84930436328c45d851b0abe04f41d4821902a61564490896903862c6c48640bb89fa007449880b710e20084474804b12ce0e9c5e785d10baa17642ed85f70ada11fc09b8969119a2c6c4868b91124214ac4b5401d893a02dc474804b003a21a40e3890909e213dc49a8933186218742ed847f16ea24e458d88ca803b02ec24e84fd11d20bb405b833b0a7e177400e883f8926086c10c8ca30a35007627b88e9093a02dc00e896f11ce21ca00ec0b711d213c400e80af996602ba00ec04b107e25c4618861f0ba600741be885f912a02a4454483f893a239a2eec86709ee24ec2ee88e7124d1776025840f0806124c10d8c41194622c41b5883f110502ee24e84fd11d20bb405b833b0096103c20181cf038a21a443280bb09ee1774249821b1882328c42e836b10b220fe1d4834f107d1776434824510ee0e9c2ee885f163614e2002c13f079600142ac40b3806209dc2018147166202cc0b94d3f91aa071446b4d3d89fe14d22eec1390bb934ee5aa878490c3103c2048403081a13dc4304cf38f1214443bd496b92d6150c27b8962983f012c25f4b978a8625aa5cac61f186121864ad8c4110c12d8627e88ea96931e341c8879a92ef13c449a496180762e5a49dc923039e21ca252c1c3094921861a780d4899f24ec4b08b6112ed01e6267846e809701e402588e110c20c4c4744363881e100c1b28c2106c52d065a0886d062a24f244fc89f06ee2512453c373114d21e627e894086032504498830312990a06191830b1281069649f8959061a2d2203cc04b0602103c2018c1f016e02c41b486d700f2069449f83031295069618b8305127901e6495892d061624ba025c301081e100c02581a500f20a0460f80b701620da436b8d30850312b414041a5834a12b40258281807e24c20d2c04b065200fc4974079809600fc434404b80960c8418e831900f221ba05dc4f710e502be27f887880f302dc4a5404b895a0c0469d887100aa2e542568d3b10e20c0402a8031058e063c29281a5121a))) (q (q (ReplayFast.packedGroup 6 0x1abc09bc0a7084a0aec09b869d0d320b1430685770c6a309460d808509aa0e2c1b3413781f604dc30685770c6a30941a78c1a826f029c21282ba81f703ec05dc3950d31012e05d804b058a114422988dd11b62c1207dc0a701770b1451c40a7814e1a62057c4330899029e1c080b280cf0b14165842700ce0efc03cc50d018e31ba033c2c505963472030c08518fa306a02dc3a7075231ba025c2c51481011e16382c5064a0c4c55f4045858e2b6c573837315a500de01b8a5114960c3452240438086280c1d38a0880870eac1d48a3e806f00dc5268311148500de191830b148d00c601682d8805712e429c402796ea2322010c29b160e306a00ec375114d00164a0837312c9000e01f801d0702000c0318217095a001419f8b1c800b001410b84ad0006018c00e804b004e24c4486802108fa0d240c4804505ae17442ec856d00ce070c49082d312ce00dc4b28031094200aa01bc4ef172d00c6451837712c900ae498847d057a0e0402d850b12ca134c2aa850312d212dc69c4027800a000c00e804b0a82009c48481c7181e18742c9802b069a221462080a908c222741b68046805700741c0823c804f007400280030096340c2e9861f181e009c0e7890705a6286424c802b1225009e0258003000a007422d8d02800b085c25682c70006012c2a0853f031e01e44998963004200144b684b308de124c4b780271222127c0e380450c61009e03c8217000a00c44b6400580f224cc10b84ad12c61264001818f000a2444292849312de239c4ad400580f2007400289330696224410b84ad12c6000c010804b038e06c405488a4800b000c0318217095a00741c0833f042e12b4001801d07020d8c0258787026e258c0e38b1d1221000e0018005095a163c4354003800a238400e838106c6000c0138037026e21ca01bc079006e02c44484037806e018403c8477003a18142e9861f00aa012c25f849f0086244203cc01d070206ca030c2c70a8214fc0c78933126a123c259846e806f00741c08363006e04dc49940378096126400e8477097e187c2e9860507020d8c09b8891014e0ddc4524027800600741c08363026e258a001c003006e23ac46e802700aa010e0c7852509262da425d8b1316fe10242068b7305f5009e477801d069211cc01388d4805724542778543122d009e0c7853f0a820b1c259846f0926127c01382450335009e0c7853f0a820b1c259846f0926007402580270bae2cd2013c04b0056009c2eb804b05aa0e9402183a7015d010e48f80fb117100de00182c7003a012c2a0853f031e21c443a8869096611bc2498877006e286430f85d31a4a21ba01bc871093e2194018c0610bfd000e00e804b000621c4434849900622164021860480630074054837710b5000e00e8003015a0ddc44e40038096120c2498031093200dc025801d000601e42e98605015f02c444a4079827a3492001c01d06921264239804b12be000c16a80438ba600da001c2bd093211cc269804b1862187c2e9861900062ca201bc61f143100c601881a30926259c00e893106920e041b18403081a25641de83a71095007601b801d000a21e401b84ad11d500de00e803712ee00dc00e8043000a01e405784f110e902be1978b7b11dd010e01b801d0086001403cc4f11289010e01b801d00860b4c2788971015e244c24f8078815f2da411b8973093601e6473895c808700dc00e84f1124a073c163895d0096150429f818f0086124c10d846f117e125c5bc404392ba349c4b84037803a02ec10b80b7093200dc05782190ba608b401b8473000a012c0c782d1039e130c30e86210b26090c02189370926149414184a51211010e239804b00420134611804312be124c4304043809600840e781410b9a2e445cd804310be063c249821b00f10b4648c891f124e173410d88b0845b007405d850d097a14f210cc49908e6012c47c40af806e11cc02588f910d200dc23984d50096174c02688591882124c05740bb842e02dc24c803708e6012c10c861f0c3a174c2c982d3017608b44348877009a120442c8ad510b908b616985d3006e11cc025822d06da242448a804d0902220456a88ae845b00dc2e982d3009608b423982d085a714fc41f42d1926e22a402680a9112908b62e9850d045a14ac2a184ce845b143425e8d3c843300dc2398c1e842f0014470413d8ba62e5205dc409081a12ec5b4806116e608dc1ed8b1280f31494457403789ee23b200ec92d000a24f4256894d08ee0d8c025827704fe063c00e8889026e253c02685d30c3e00dc4a98493043630245d28525186e242c607886c806f24b423b804d0ba6187c2868037123a30c44a880bb039e071443684c9121500de4968477009a174c30f854312ae14ac4aa849b097d0076002893d095a2534496804b006e2d4c0d181fd0926254c00e821700f222da00ec005127a12b44a680370346124c610894f06c6007405dc953125a100c206894b077a0e9c3c784db0edd01e623b84810aba174c22e88f8803b24740e780b110d90016002801d11c5013e1be88a0800b02ec275804f017600142a0822d00f20dd409e80a91102071c0568858827b226443d81c70162216a03cc88f01520dd4451404f817601e40258541043208b409e8963121a11f4026804f0ba2176c27284b112d2128c4ac413d80f2012c09e422d896a) (ReplayFast.packedGroup 6 0x34c2107c00f0a8214fc6958947128a12445a2420d82920c440018499163a34ac4a388fb0ad6072c45a8571164200a20a4c95f029206d658e8d2a8293003c00188fd039611e40c885410a7e12442b5846f1172125c5c540af83220ca418a832112be24fc057892e82630644437887706220c7443580af10d103de47884ff014a34bc00280a51a7e1e3205dc5670167091c65f40a591e213ec4754059923e082c4af4053928e082c48d404f8006013c47b8903041a22b2027cb3f0416083c458400b8006241410488c2800b23c427f804f0016001400188d511a607043c6404f816623aa005c8f10166002c4a6840f0806256418b8325050224c40278870801723c40298409081a14ac0058d31129600cc188814905f224f2029c8f1081e100c1868323001634c449f804f806601545b584f5016202ea00eccc30b89002e60683270652252a002c8f109de02cc58e800511e202cc58e800b0006007450d893d12a21e340e6886d015a013a00ec8f101662c74005801d00a6000c1b9890108b221d2029c003081e1024201840d10d6184c0e6878c803b02b400e889e8017002c58e8d2d0601002e27a8b1d00160164058803300a501665a0894d10e20c3c4a04053881e100c1b480b905ce014c23081b88017103c204827d080602a402c8369037206d4230823505ce060400580a481770da4201840d098d0016002894c816714cc47840af8922149204acc6502d1023e007808f0129012e00780930c01011e506897f0262280201bc08d01ed005614682b6801f003c00a80bb05a21aba00ac037002a196402382cb063602ba023c50d0c961a3c20c82bb0c7a18fc2f7856715d6011c21780b300961a22023c44f0702011a057c68f0c96106405786150ace098c12b866e85931064164431f883602ba18dc64b07da1a92184c28d08362cba182ca770c190c0e144825305690bee1478b5085cb26540df81cd154d029e0538a24816710c435440478166011a16cc9c9037e2a7201bc0370d5d0b5e20e839901a2156a16ac0ad0c050b4e6248d0685a3154434742cb885632da164c28f165d086e20d821a858f178c30742c588320aee2a88c8885070d6c15a423d870a113a11bc3ed0896179c64e422d8432075a10dc44b0bce300a10ccb190895085e28c8c3c83db0a8c15841b3998217c41d8419b83362ac44d441b183aa027c0f640438086281a0d1c42d17b1066e4d1831506422aba0b2c295160e2f2a09ec07702ad04ae2198385164d029e4c381bf145d003e007868e80d33254690404589b62ea2007c0bb008a01a40078551014e1a52034c683014e02ec02282c505961a542a880150256193c0348419027a1a440a0c60d0c6a2f2a09bc25104c5003e095801501760b1400786550ca6106421881370b8a172c31a85ef1912113428683e1187a194209bc00f002a19341478137049632fa007c25f05960f040b281410a1a003c5f284650345059605d804501f21a520a0c12b051e1064644863d0c7e17bc2b38137197e092c333866508620f84226413d8d261a7c52e413784be1a2400a865903ee003c14e80e5195504ae1638b4b0d120b1c5a5828f002a119400782c5059604ac20c865900d219bc352824b197e171431a8c8917961434341825f03462f92095c28f002a02ec02282c505961a5432a80690cd21a8465f85c50c6a2f2c33f80fb84be03e603b8cfc8177154c22b8391008f1a64022c0fb008a011c1638305062e290a023c2c7058a011451c830b146d0116007846503460b1c5228047058a011405b80f8808b011c162804501f602b405884eb09e60e5c1b380bb0cf219dc1c4813681f702dc0234045808e02dc02382c501f602c427584f30256076c022413786fa27da095c9e10606277207dc2c7058a17f450d40f981f22b141838ad881f30c341818ac681772b741818ac8808f0b1405d80f906260c14023831109fa26d207cc0bb008e03e416382c506520c7c27e8ac281f30b1c16280bb008e26bc18e84fd137902ee05d80f9058a0b1c27e84e081f30b1c1628cf9139613f405dc2c7058a02ec4d989bb0606270a05dc2c7058a02ec187831b158102ee16382c5158a0c2456540a7858e0b1426880770675012e16382cb1a1900de01b86230d3100de16382c50096029c46f8036814f0b1c4708307060603ec47540378176012c07c82c7014e03ec01b40f985920b2c2288453082102ee02582c714920c14529404b80960b1c16280ba802b005416382c501f203ec0958a37147228f418a80b7130104ae00a80f901f604ac182830714a104ae00a82c701f2290c07d8a47064202dc4c140fb858e03ec52184f9149103ee07d830514a603ec18284f9149503ee1628a4109f228e207cc015058e0b1405380bb946e0c2c51d40a7862e0c0c5224047808e0b1c16280a7135e0c2c4d840a7862e0c144dc4047863e011a033cb0b09bd016e282839b0a2500660c5818d0aad005634c80a701f604dc03380150d42016c05d86a102ca0b1c00c800f058a0cdc03b864501f2033c5054015814e1a641c98a4b027a019c0b28019001e1a6416382c507260cdc03b80f901f6029c00a805b0c86115421f8a05087a04d40958a0e827b019c0b28019001e1a6416382c507260cdc03b80f9066a03ec053813d00b6190c22b8a05027e14cc518413d9496114c529406780ce)) (q (ReplayFast.packedGroup 6 0xdd41b3800b15ad079e0c882d9016e02b405882e5076227e44f181e715390ec605b80ad016213540c7837713b60ec41a6867506e60d9c00589f485cb063c50d837713e10b660c8818f05ca13f416c83c106ee029c4f843c1831e064417284fd05b20f0427e846900262c7c4e0867306ee0dcc0ed89df015227d21e0c18f0322134417243bd853a304a16cc191031e0b6450d43b795c22ba41bb89fc876327f40ed89f0875b022c63684de801711a400543a98322063c5128a57038228ba1d3c191031e2aac54181bf13ad0e6e0c8818f155a2a140df89d885f30a645e684db17690b96172899514ca071c53f40a7815a0be2034c069014d0d8e1b186aa872706ac4f6439188322edc5e542f98322063c17c80a686db10642a8818686c71544345403b807e00ec1e140eb82fe05f41fe80ea86b7300c2f3819c80872f941758042869f14343198c8884c71464622820e826b0a342e185c50b1215dc576813502cd087e1c783f0840b10a4131407d87c201f2008c25d043d00360068010835b0a441024189831206b20d4c265035109ae149826a84432e3c110434b848a2a321a4c25d0b510cee152823a8673170c181428385061132198c2a50ee50cbe62b860a865b31cc2e2432188662c9218ec28d01a6347a18dc28d1a3d0c5e0c8818f145a28840e08a5484830974120430187c2298217cc191031e01a611a853300d10bc614d855104960ad2173c9cf056d0b4612382cb85422f1a15fc24702c90aee64b82b485030a346508c9e814b0fb4052427f88323262131c38b0c51090e26d8be8847306440c78235942a25f451581bf143d087e08e8b66843b0a4c6644217982e05e2107c2170dae3212106c41d0b71082e1518ce48413315c2ba41b5820a0f9c53041b389b6061a0d2c3e70899005e21880a48023005c0088052833b0f9c4454195870e0bbc1954187851e2f0c15b416384be05420a4c5770c6a33120a3c577193504c62c48aec81fb15dc31a8c9b1606152203ac41f01a606ca037c07500de006a07bc18301d709c40b940d58a120edc28d40af86ce069c50d40a5882a113203dcc9b00f6309203ec39908620f4202cc10f0232023a02bc435153e112a007c00f00ad014e0078194806b003c01a404f801e1452026c00f194d00de0078b808063003c668402d801e01f2015c00f180100a600780ea804f003c26e4025801e2c5a00fc00f08dd006e007801a8017015419640058732000e20e855a8003003c0008029004e02bc07b8191014a12f400288f10a8214fc00f853909722c6c178846f0006123424e84ef00162324492892316ea1014618401f801e06442a0853f092214945a2801f0007000c48d81cb11f5007e001800b11ee24940e68867015a0df444d400b8006072c0e7890110c602b41be8896800303dc58e800f005202bc07b8191014a000c2a0840f0a7e1024201840d0002184c24e800b097211bc2388b4d0c3a176c5ba8b1b118d002e206840f00061024201861300160f5c423400b80060f241e583cd120a08e44634001800a009c057800304ee09fc000856b043a202c007800501ee02bc29f85410322009c000849108de15ac206840909720f5c014800b003e0f2c423401f9236082445a400b801624a2000c00f014a001407b8027032212f42a0853f00021234015846e80030014052847901ee00a405784bd003e248c4a1896f093a2d34105861f0c3a16342ed8539030e2dd400088cf057e0f2411c401f800609fc13b8005043e029423c80f70052009c057802d00a6013c24e8b4d007a187c30e86210b1a176c121802516ea235c00781910416007c44a88d110ee01740608147006e006a016c00304fe09dc002821f015e202a014c027015e0294002800304ee09fc47e891f08f2072c06a893f169a187c2c68029117215ac10f80590ef5009e05780f7014a00144788027125e2c7400188fd005a247c0e584790a7e24fc2428b4d03fa016430f85d300620e9428d848b12b62ca427f894a804f02bc052800511e203540988479004e246449581cb093a2d3430f861d0c4216342ed824300522dd400f88b311960f1c434402788f2013448d849d004e073443384bf093a187c30e85d30bb617345ba88b1078e2322013c49d08f206745a68b4310ce187c30e88b101fa176c013404d88f2072c1ef804d02c606744a38149005a11e429f85d30b1a00c40c383a503fa146c2458943165213fc49e416388f214fc4358877090a2d340fe861f0ba616340188569166e0e9428d848b09b621ca026c04d11c1052630f8c110a4e2522026c1cb02c60f7c23c849d090a2d340fe861f0c3a174c2ed803116ea0e940a480b10099052607e88c4809b14fc460887d0a36013424588bc81fb03040a3802f01f904c600188d281ab2c7407b40af81ee02940da88f1000a029407b8131015e000c23a814911fa072c58e84bd127e127469a81a5098224fc25e8d35000623f420784090806103401280b101a90526098800306520c441918b1d11f621ac49e81cb0662250c2768945093215c430f858d004a02c44434131963a34ca057c191015e247c6998927063a14942488918815f02bc098819102920c44191831d041e083411a82630a4a348c69542638922122c499423592a634a449b420f863a0c8c1888191041e149411a849112a613c44b8423592ee) (ReplayFast.packedGroup 6 0x6c2163c41707d60b3c22582c706a90256146809485830e8416040bb8c2a0a2405d43fb851e309c60543f587020da21edc419089e2c3c5e643d9839e267a03dc0c50035010e021807a8313010c0c440078086001a1e3c2a505461cea1e1c41d0a222c021e0c335096e2df21d7c2cd075d06b631a8cd30a8e0fd40d643b78c1a18546138bda87670a8c10e43b1849a313a1d6c3b70a910eae2a8883a8753136c5e6839b974e0d5a1b2c4db07590d8e2e28aea86b30e14592435188322f34587823c869f14341d8432d854a33dc0eb403b833e2e9401d42c3882e08f2160c0df19590af6214808f05c2189a021c32d00860fec20d815905860b0421982bd0b7a182c11e834f0d350af61fd84330d460cb402183fb0836056416182c1057a16f45c1863307562be21a7c04305360cb41fd841b02b20b0c16085bd057a15d43058633018e30942278af90a9602141c0850d09aa2f021a3c1ab152d0ce628c8ca8865b1a342a883fa803f148428f801e857b010c0ac82c305820f62021c39700861ab215cc32d060509de28c89ea84d300fc4c4416385b60702021c0430cad046616d838d1a360d92021c1630086046432483ed0d4504661ed81190c920fbc1f3869700fe1a9a08ccb8f08320b0c160865f0c921a34340815b086a0a942de83388087058c02182690d462f84042868d083215441e0811881c7097c11140438d1a058c2a8828f074a09a41a3841901c615245e5850d07561a04072825f0085038e319867b07c21a9c1f586970aa209a420c82c305820d641a88085088a2f442de801300ee038a134c2690d1a154434d86a3170e1a045e5863f0ace04dc33642698d1a05c414380e708320b0c160855104d2056c21a82a5075216f408085c317da0542134c17104e209a45fb865e84d310cc2a880e7083209a434d82db0d4e0f9434b4269857a0b0c16088d9078616f41a7416f82e22f8413982710126023420f41138346025c216809901ae044a078c0e501b22f44025811b00d6053a071c2bd058609a40ad865b0cba2f2c28886390bda0ecc0638157048a0592009c01317f2038c06b840c81ab0e1c227407f88822e3c1ce842b02ba03c457982b9077e05bc28b827104ee0b7406a818100fe00aa078c441073a037c078827d010200ac00d82f506c509f6220839d085605740bf818301ee00ac13e8b7086a3136c1a84013822e2fdc5fc801304f209c405182b919ce012a0b1c4050cae1a9c1cd869b02c61a321e0c4db0cf5058e1cb86ad083215441e0865f17fe1a1c20486a3078e1a040b18649049a0e5c20186ac82c7045c072816288132ffc343867d051e0e5c356855101e61a0433d824707472bfc5e6439b880a1a9c1cb86ad0cae0d1c1d180f30d020e6c324868d04a6100e2a8843308050e8e35184090a220ef434041218746048406e862e88131a8c1cb86ad08320af416183af0bda18e4162868c878310d420c840882330af416083c119a5043e08781190095107e086840d006e05f2075c40d01d50f7e1d78b3b175d0d6615e82c109b60d642f1863b07b62f32089c17304e210340be80f702260f7c01b440d81461032208cbfb08161036050801a8813154420441bf88160ab4215817d0306047c203804b037e0fda205c0a317e9102616182c102b62e0a201c419051e100a202c3fb08621a3416182c1083215444728b8288070b0c160828304d22e0a1fdc3970d590fde012836087bf101c0df43cd81460f3216cc1d505b10f6e2a8868c87b3326c212864086a30af4160842106a22f321e6c0a1004a068a1e5c561079d0f1e15e82c31796144459e422796b60f642908226878b0a341298b77176108160fb8c8080c30b6c102850d1452346c26a806116590f0631d85e306b10ede286854b0763135451443538b7e0d4a1d4c15b05860b041fd858b02f10e9e03b814e8737195c446869a86c711045dc42e59576274c0e18aa685b30a9c1fc4239899a0cfa102c42918de2be4063863d1922189a0e0c4d107160cfa001c3ed1796000c31e83f70bde02920dfc04b14ea020a0dec04d030106460c889a7037e29a20c8c1bd0386263a037ca5f03922a2a005c00b00dd016600580588097002c025408f8016023a007c00b001d00d60058034809f002c027404d8016013201bc00b006d00c60058030805b002c016402b801600aa014c00b0051009e0058026804b002c012401f8016007a00dc00b0035063e102840b1959004e0b6816f04e20ff40c0400b8cd6002c00980ad09d213cc27b82d88027002c2798238801707040c7800b08da11a40c884e500262aa20e0c00b016e13f41d44013831e002c234819100262a6c1bb837313e62a640568b1f09a20ea20c7c00b031e026c1cd80b708da11a427282e4831f002c0c783a909f613f41b183a6831f002c2368469031e02dc05689ef038213944fd84fb076e0d8e22b83628737002c1d484eb09fa0e6c1d881bf12f20ddc4ea43b1831e27bc1bb8a80875306440c78316873706440c78a9b143606fc4e3431794c60c5c55181bf13a10c5e0e681c113390b96527837714b1079e0f389e885b306440c782d8814f06ac5eb400b801613ec27f84ef0a9e06440c780a705b327a418b81e786ee279a005c00b072e0d8a005c1e7001613ac1d4400b89aa063c542839b016e02b40588ae313fe27940ed834d0cea)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb41258746816b02d450d430580d6006a136c1d504d907d6107825f00ee2bda0c6c7c301161c720c5c18b031a16da003c1f5000d0bc626d8bcd188e18ea136c2f903fe18ca127c43717b900ae220802a849b0a5c190424383aa0c12110c2a3044101d6288807481fb0a6c07e422184960ac20b9c29d18660374025c04b02e507b61cb86e2836710840d9401d8546091c0f8801d00bd02f610484de808702f402141b3854606ca0dfc0ef0819034620c8cd2801b10640df8551037e0034022884d01a206920dfc00d1065020e578805f851607b2006c24d0aa20032029c4e3073500363f78045049a0bc423b81bf0756003440d83a309b62e3c41c83e717fa017c042805280bf0a74077816d01ba03ac206822b00be02e41ca84fd04422e4c4164053870a0d040838399082e110c1ab8b990bc209b42d8824f1a75003612682f108ee06fc5c78839008a0eac1d1829d082e07dc12d840b06820e14006850d175e2e8c31c80850bda32340b6400d853a2c540068053009610340b983fd010506fe0df824d008a20241d183ab1036041c26d84430fde34ec0ea81f1052206641278ce30b6506fe404824d05e211dc1d18045075600b41218838805b102c0df80a1005a0fdc01282730126012c0268bba88ef093402283ab02720e1408283e7082e015c23ac2ab0fdd0bc6126804517fa105c1d1871f0756137c1f382f088e7144466741a588620692238c2a30605117e1a08b84865f10cc1a8424f854e093a11ec38504790b0e21a832f0585115e04f8ce8881301fc181424d88ae011420b840908620f9c226860d0c2a18d42b385fb0499117639c80810e7d10263ec82130ffd093e127840888af105c0228bfd10760f9c226860d0c6a2f343e244558fde1d4c1d8c2ab036904d615283b082670a3420d8435054a04d4226828302662982228c5510da902ee21980bb05850f762a8871e874715443e242d78c6a0b5a09cc5510ea504d614683a3026a302c2ba813902610e8e577828d026a04fc605436d86da1c7a1cdc2a7035633821c8c3eb07210dfe1f78720814f029c3194377979a136c045839a8643137c045845e860b0a6426d84df011615d42bd899b0b6e166c5d642f1870a345216bcbcd0e710aee21985e7058509365e687a084930fbc3fa423b8d760fbc3aa423383ae1bb210bc433058504ce0998304823310a408c41f38aa209fa09ac41b0269005e1f0801683d70f8c16b4191854a115a0a4c29b02910626152821682070a6c4e740cb85420bc203fc2a3054a1cfa022c103008a01fc1c3884280ff08cc2a8810300fe1fe411981d70b12170c04087d2819310641ee407f82061d740818233008a154436d80c9024201fc0c840c988320a3c39187f90866116c425839d180a0324126882081930e74602815904760ad415d82e3180e170c2e2847b0b3e15dc5778821019603243e981d5010e135c2db81f3031231a41bb81ea84770a8c3fc4233808a0e14419422d831207960f5837703d1040e1c28045864215443f783210aa20c8402286d517d61d4c20c8833045a0fb41f7854f03ae027c41c83410b06161c2c2882d0c6a158c2da84d106fe040c40d85230a6a14345d787c482070aac0ad8833020608ec0798809052a09240f8823303ca155a11dc23b0e3d0db626f87c486430114190836d0d9a1cfc20c8435089e18542b3863704ae1de21b6c321008a2fac3f483db0f390c8620c8321008a11543ae82130e710c86190841710650c86190804517d60cbc2274321808a1d4a109c2a3042508f6155845c84771f1402dc4db0532137c045857b0b362f7a022c0450aa2011402d86db0866106422780d18c2a159c61c879280b7011402d80d108660f6c3d040d185460342109c4db06d903465ff8121082e10cc11e804f0c2a159c228405b81a21b343848417086608f430686350aee182c1a083c902b22bbc64f8bb10192334c64485bd09b2016a068c2a3082e0c82040c2a30475011602284190daa04845ff88090fde1f1440d81d5054e07c412480d11072020403f827b1495034614a83ed01a21444109404590661c7c02287c4805700ac0c040ab85162ce2040c441073a03dc04080a301560fda13ec28f074503de215844104fa024c07b427b87de20b2090c441024209ec049808d081a00ac0bf427b8882048407780eb0056103404140ef853a03bc0b64083830609ec04180f688df0a545ab4465853605a21eec28f05050b9612083dc8323212c40780030db501be232819100dd0b7e17282df135a071c54a446d8b061624234c5770c6a182c3384465832226621a4c34909a2004222ec09f087d116e05285e71855116604f8bee88af0a843a44455813e33ba03ccca900f232ba20ac41b082a1c62229cb5d003f148400f4321851e0c82113c1170882089a1fdc60d0c2a159c1fd4451851e0ad2222c5830b12170c1fd40d390161c840698844887f10d4676401196962c74008420584b60812200c38519dd0f661a2802485bf0f64172404f809e1b4412386ce82372f2c36f404f849a094c401400381a2000a00fc39d009e007c16f8d168107100404140b3851202ca088c11b022110f61f68282884f14443ab441f8a2209fa165c2470a220b2a204c1ab046510161ce8429177d0446088801a866f0bd419b440388660e141c843a18dc20fb4429435589c6) (ReplayFast.packedGroup 6 0xa8c0ea80810636170c2e280c7017e15dc67d8085004610cc64c81870206143426a8bc10dbd008e04085cb0bde0674151831b019e106c2e2857719f6021c01185c30b3e031c0ea8159034208140cd88231932061c21985b708f6141c26b822d1649068615188530a3230ec219884707de2cba05fc159017e16da0cfc50d075d066e28c898482af284c5de8a1082970a94169407b884a0a44045807b179a18cc31e85b70aca080a094c395067d02de2128cd700420764171408f872a0cf202cc05901b6023a03dc4db01162d3c5e64073871e337a037c071029601ea02fc28503bd003e5a9836a8013205441e87db001e01bc004879a808f0f3407b4009851e00241c78251033211fc2e185c50b3e166431a8bcb10020a8c0ea8ca503be021426a80af071e0d9c5e488550c560b841a281e509060ab40de400f90020a8c69d819904a20a3c0378009071e011c03982ad00be151405b86e3078a1ca404b802d07e2068c5e48afb007a06040078182816f185c5fd80a9179101ce004838f008e122440081d5054634ec0cc8251051e01bc41381f1039e150c108815911ea1ca40898260808f20040ea8d3b03320944023406f907a1e6c037880118b21d9a037c7db0332153c1288009071e20043b3807300de0d54280406f80120e3c23e80730912286c25e84d103a62124371824104ba0b544c5848d064a0ee403740738fb620040ea8047851e1354023405f83aa011e0ef859900bd00263cd8009173e13f440a87db109e13440cc80731091002600487db102a213c148849f04a211fc2e286351799002640a800904a220f2004c84f0fb6002402385ab171a2bd426d81c2808f213c3ed84db0012213c3ed88150332011c53684f708ce055c05b81ed033620f205bc04717f602b42504009909e20543ed8047016e069c2d581a1033e2e3457a846108c6002426d88150fb606640e381291079071e2a7825d03da1394280839510922c7c03289bf13a20c1c4db4129902a120c629890f025102de42787db09b6071c3ed819903fe07241ca80b7039a21220e4c1c70fb606640e480ad17fe180a0ffc83d039f066447f8c53025107364c98a7d062e0c541dc8a78839306642a78a1b0a02072418b83b9173a29e41ba89ee8393136c42741c78fb60a440cc84d508ce055c12e81ed038e20c43f681d503be16742cd85650c762ebc2888837005a1c740668422838f213c0cdc19b054620020cdc421078a1ca40168bff10aa2fa442b4157836e20f40cc8c53090623cc094c2911002124c4134047808e13ec2798b9f02521dc469d877f0f221cb43bb8331039e0a545e684db02b6075431981ff150504a60238b9f092a20543ed8199039a285a023c1c7008e1dc43bf87910e5a1ddc1988157039d011e02381290f5e09443e14129808e073440a4047808e2e340e384950706127450b4047838e011c09487710efe1e4439687770662055e14a8bcd02b609b2094c129032e072c0e4834b13a60ee427f81c9039626f44e2833d091e0c2c4e5412987fe09443d7880d05f21f72023c1c7092a0e0c0e7849d008e13fc16f8af514e1011e24a81c70706073c24e8201034e06840cf8ba108c2011c0e78009025207b419f848f00ca26944d48319134104a6120833f05fa066c247404782ae07b40948046840326241dc8a711436299c277837314dd071e24a854f1a7620543ed819908fa07340e38b8d015a02dc2d48602839b0664148825110621fb43a8899703aa136c0ad859703be08042cd8c7e838f205469d87db0332125424c839509ee071c0d381a1033e2bd4230800903862c7c25141c7931229ac4c581cd0772122c0e3449988fa34ec2a784950932069c2d58ba5033e2bd424d85010a6e00240e185230949126624a847d094207b469d898907721262250c8151a761f6c0cc854f048212840d385ab033e2bd419f85010012070c252c6070947066c0e344a19a762624535898b14360ee4193833d1091074e40a8c5b051e1f6c4248199056201940e985c8893f1f0c0cc83fe8933205469d8499072a1f6c424819900ca25ea24cc815067a12621ffc7c307fe20c224ec1990fb5126e2a783950a02125c66381a088fb205441e87db0ece056c23e4495848a125224cc7db109206640328a1b13220c344c64497846a34ea24ac83d18b60a3c15885c30b1230d440041cf8ee21e0c3c8827d0eed071e3e584db1081070e0e381c3038a073c4ce41c39546070c4e841cd892a07340e481cb13a107364d581cd157112565368a7d039e264a249c1d503e2165a0e3cab91356071c5474311938a33d418889b88923273457281c71541123e3e587f3108206cc415448d93160c3c533448b862a299a1ffc7ed05f3075417c43838f5e20343ee827d100d01ce1c18a1a80db01cc036801a818303045a340c597a6313405c403797f203642064035806e0ffc1fe818102fe09e4051840d006a03120a6cc37029912260d38cdc81b707ec06d8bba85ab2e3416a405f8b8a017a242c08f08f1108e38e818d084605aa08ec25d0239120e4008c1d104d12061c68a2883a716540e9436b834e16ac1b5447f9672200223ec801003a209a23cc36706d20b841a2801a844f089c5fc44778b3e0e6a041c08303ad06b61478247035a340208ec11d02a90256211809487ef2f84073810f02a1059612881648643)) (q (ReplayFast.packedGroup 6 0x36412f80e508ae05d41f580910222054c005882c827f03cc41c84190daa0fb422b413b8832115a086c01f0272007c3b2801f014e04ec19c84050ea608ec086413b803e029c3a983bd08ba1d8c2e185890866040c119410d85460432099cc4315d9048e04f840082330fb422c410d88660b22053c7df010f029c04380ed021a021c3f7811902461ff2087c1f7053a03945e8810f0299048e3ff80e3851e1064071411981e21ff4152828f086a0b9c384410d803e1cfa071c3e116a10386268808e81bf0e2416340cf82f6010e024804302cd021e3ef8087014f15443f740878d9a007c00680a70e7e1fbc09982a5083206d4382802307de0fb404340a7971e30b439f841905f61fba043c70106721c0a01ec2db18c23334312402388320bea00fc01f00461fba016c02d079a037c0be8c8f017100ae01e802a803f007c0118808803f008c00f808717fa049406781590836206c41d80a70a9e03840fa883310720e141a0839907c21124106860c81c3021c12f838f01c20e1c416807709a2070419e85f904d21e12070c087107603b441c83e10f8a0754153841b02b22ff4224860b0b3e093c3c281ab07360dec0f440a7810e033c09287c5052e20ec07688390732106c0ac8bfd014e0e041c7883301160d0426d8b98814f03b441c825f01c220b41c380a70231038603b84d1067a055417f853a814f14340ea883b07c20e6440d82a717fa20b408682ef01c6029c3c2839b0b460f2c2d085a30aae158407040a7854e138c1bd850109aa15340538784823320ec622882d05de043429b8bb3156a2b343c28bd5038a2a5a086c83b105a0bbc40d84cb05ee06dc1a3878481c70f841cc85e916be158465c80e1845e0f42067c0350e3d032e1c383e50891014e2f585f4803f008c00f86d5001a0ef438f401f8046032c36a800d07460a6c2a7838f08360564221801f088e0e1c41684d101c220e40678c9d0aea15e42bf859f0bda18fc07183ab040a206c018850d0a9a0ed426a82cd1a320cfa018c54f0a6a00c469d80530a01038e2f9843307322f9c127850d06de01f41e781070a3a206c12d853681c3146419c82db078214d200fc4330a9e106c07083ab003e08dc41c401f8882057c00f8541068615ba070c43308360f9c225860d0c1e15dc2ef8c2b18ba059c41c8085018e146461d882d05de1894166832b00ca1e12065c02301961b52068c40f0325032e006843308b620e428c838f01960fbc030882c81971f141c7829b0866106c226860d0aee18d46128c9b0a960eb404280c709aa076c4168cb5070e00fc50d404f87ce0f8436f4023809e008c3ef404f8aa2032c027802301a20384219870d101e204c1c287b1164e09f41f083e5048a204440580e702790386009870c81a3008c065843308360a8c67f8385101d032e2a8804f0226008c386802308660a3420d82a319fe0adc0f983870b8a040c286857702d2204440580850231025605180a1021a00a415e840c809f008c0658551012a008c151804f0d9e204c21883e70591013e151870d0d9e011c20c828f08662ffc408804f0879025601180950197003436740958aa2008c04a80cb051a106c15184330d9e204c0d283e70c1a183c14185770c6a177c0b48aef058a034404280c70276143426a8c61196a202c1668194812b008c04a80cb88661b3c22d8810812b106c214839d180a0e74367880301fa0d8a011c0230196038407180350e1215440928d0b0ffe10c404a87f881c7003436640e1810e0112065c02301c2038c04381251a160a3407685510342154406583e10ff9032e3f187fb0866040c065877481c3008c07080e3877a1c22070c023027e0e3c2a881bd01c2067418f860d0aee2bbc3fe80cf0d9903862a8828d0836038418f860d0aee18d40b4808501c6070c0718429055a154406884d51792121409181848387106c1468551063e18342bb8169010a18d421480a308f2135406841bd8aa20a3468581bd034206760ce83e707da1fea0decd0b0aa20a3407081a187e60c7a070c0e10d9201841f286c481c30f9c1f780610fe1030e0fc80e101862dba0cec6c707c21b2209fc551040a008c0de831f033a068409f86cc8343067421980c71a160a3415a81a107da066c3fe41bd9a160a341f941a18336040c363419d9a160c6a092c2ad03ee096411f40ff871a0182071c11f03f102fe1458ca4812b0a3420d8095030e0d34592401f88821464229839d0672007c29a81250b220f5a011c5510045024e23b85c28047008c05f803595fa2f44049808d006902fe01182a3051e02fc20c80e308660d643e940e3883202042e585ef01c6085c39140e38102172c2f785c50aee0a8c105831b1932031c219825f01fe212c09e820e817f008c15180bf08661bf418480870fb20f841f287d704ee1f32043c03701d2021a05fc023051e0a8c04085c50aee02fc21984191932097c592850d07020e1c390807709a20cf463d82ff02a902fe20d831b19f6031c0428c99030e143426a80e3071e32c2043c037022e01c40a7402380460a74609800d0d8600340d986da80470a3c0118087071e0a8c35b84191932061c2198b2f0a1a13541f78c3f14521c82043c00d0d6606cc3584023851e008c00686c304161b6a011c38f00461b0c1c7802308660a8c22d87d70a32106c18d8b2f018e30ec55b40238836) (ReplayFast.packedGroup 6 0x75c0534043801e00e4020c763198215dc2e2845c8073003c3764029800e1d12010c0e708562d641df8517007100761518308801f003c00e802100361ef4033882080430074025816f00361c4a00ec04b003a003c010801f02de1c9c0ac87d9109a01ec3ff4021803e0084007804b02de1c7c0ac87c5106601ec3f740218862003c025816f003e091c0f882a1051e10640148159016602dc17180210b961f4c1a68cf080531bf4391827d0e1100765fc80a3014200a408b83a70139006e12e8042801f001c025800f003e044c0208071003620ec39388250fb2056400e4071813a0e3404a405980ee058a020c4310096001c007801f003601041c7805910360a8c07f830907ca207202cc15908620a5420c81f1054e01643e281d5198616dc3068633075a032c4164059854e05642188247003a03fc06483e50f990106003804b003e003c14a841902261c4c37e82a703aa1c7c1238bc7164a06b4286838709aa1204390401b800e012c00f800f052a044c3f387090f4207c40ac87ef1a16034a007c4290c2e2fec2058115080e028402c80db001e006c0148071008102565fb8bf904f2025204ec39d044d012e025883900960274009811301be1f04072801e81bf012c04e80131076012c04e83e1022604ac419404b813a037c3eb804b003e044c3fe8823048e09f442540df813a004c06f87d9003e044c072c3e108061f4a06fc09d0096007c00980df01ca336441240e58096342c00f8013057e1f8a06fc04b003e044c1f080df19b204ac41040df8096007c08983e11a160afc09587e08097185c20582ad04ba0ff411f827303f6012a06cc2a30e11034e12380b680870ab4021409d81be185c21780d90836027400387fd10720a8c67f831b070e031c069825d0279037e04e80d9003e20e40ac87fd0fae007441140d98e4a027604e8ccb003d027604e87270e3e2fdc14f841f003d027600f80898282005a03dc1d5054e01ea021c11502aa08fc03881fb082100161f08004803307f400f400783fa007c00380190046002c0438043002e03b43b140438c2a159c04087528033001c0fe801f0e71001e0118007082600640fe8023000e039412f800b0792021c0b383e507c2010c5e881a3009233f404280d905e201dc421404383aa039414e82ab02b6097c28c8c851896065c04280bf01be010a003c419003207f404382ab0016008c097810f0452001c1f283e101120a6438f8acf0426061c64c83810e4a1c841a78722811307f400583e107ca021c1558431004604bc14d806702ba2be428681310046010e41c883313d620b2003c431089a18542b380810e3e10c4226860d0c6a15dc30582ab14c204245f7809d03aa0a6c232804301122be42878006821f07f4043800b0032008c09780ed02d20f840a98725051e043c098c081161204c20b4c2ab08622984226810b0c2a159c040881a803307f400580230f8a0a3c076801916a1043e087881680330f2400c416783fa115c04340438536010a05fc08106be02fa0aec6330c7a16242b2815c82631064152843519ae010c098415d82f2010e2c4815b02f6062c02140d9886a054c011882f01b220d20a9c81b021f0aa408583011071012612c810e80331f5c1f087d8800f10d4226860d0c16056c5308bef003216dc0248006829b0d4437440d1872a034209fc10b031104ee1b68832809f013c1d041238aa220e2086c581075904160ed81d082070e34596402383fa008a07cc5511059009e1cf802681eb32f430640f385b60e3419a40f1801a1b0c00683db0db5033e1878ad080fb0e7407a402380fa1544011405785460c6c35b4023814e002c02b807d01e2008c5c784190c8e1b0c06786b68047013c01140f180ae007c35d407d8daa015e00580a7003e03c42a880f300ae0f9c1558105001a1064218851900fa344c0638c3b017a20b203ecb8f0e3d015e07983e70556041420c8057107230a42c285610b0604140ad8431073201f41b7820c81e704e4078c419034a18542b385fb0ea610641d840df979a0a6426d80f0817b10d40eb83870431002e053801f001602f406f80f301f2105c2a8823c81f3084c39a40f3803e029c00580bd01be03cc3ac40cf8aa20a3421a82a30102335c2e281030b1215dc0678aec81e7154462c40df8e9e037c41740f18c6618ec2db859b03de31c40f140df87560b0a06cc25f17a21f0404284db01be03e441440bd8016029c00f804501e6036409c80f107ba02f41d140d981b203cc20b81230bf60b5c2e240d981e60114086813901e20362086c0f305861d4a079c8330aa220cc62c875c81b3075c5b1836c8017029c086800b1076154462c883a81a3134403b833d0a760bfc0a9409183ae00c614d846c80170434053801f0016154401884190556110c38f809f03ae0e8c14d85830b0e15dc2d28167018e066c41c8c9d0daa090440d8d3b03aa0fe2018c55101e620e401883ed01e21b52018c54f03ae162430585870b4a160c31a83a303aa1064216829d02ba0aac21a815b0886112c1c08387012e0a64416855709a207bc018825b0b5100c614c82af103603440188ccd06d1002e005810d18b2029a005c0a7021a002c0488405107210d40eb87c50e3e160c2c4829908d1024636a8091067209ec09d409188320aac08c88388017029c079841917e610b414e8839027e))) (q (q (ReplayFast.packedGroup 6 0x113430a856708121152017c04b071e001c016802f06060a8c3fe404d883200141f38431089a18542b3835b0e3e0364181402f80960e3c0038839005b304c13881a3012e00b2002c00700461b3c00386d5000a001c35d8c590d990016025838f000a001c01184310792012c0178073009a1b5435b86c100ae0a8c1848199018e0f940278a250db213d40c7404d800e1b32017c0070d8500160258c1304ea09c40d180c7012e0f24003800500de186c0be80b9045600bc026406f879a1b7a035c09f19d501862e0826e8097001c00686db000e003402286e1070a10c400380f0802b311403b801507760342020c7ef054e206a01cc42908f100c620e847280530a9423a4027886a10e2010c12f0045002e0fe800a803b07f4043400d825e0032007c43501ea1132003c0070f8a0cbc007401780ee00562688128802301dc26880a1011d003e003801d1065001e00a80170062003c014801100ee00e408e800701761eda003c077082e001c1ca84d119060cfc17a82f3034e06ec11a82cb0ed50046014800f082e00c400a8027002e007401080410f8e144416880110f65010620b828f086a0e2422786150ace302c12883910edd00a60078417000e0a3c0138017003a00a4567400f8062003c00a4031851e005401382a5086a005c020804b00c201bc03580310fa901be03b80e7027a053c122807a80d70a3c0138435002a005c020804b013a018403b8417054a01ac12e815502020624530825107c21dba030c015002e009c020804b082e10d403087c90712113c1c886150faa159c02180b30f71018600a8017004e01040258417051e0a9421a809d00c2039c021807f07ca1eca030c06107120a3c20b8ace80d702243db406181121f1a025c0070f5a012c3d38077072a1344641833f034e1da45198b110469012e0038435082e0a940ad83e514c2042c3d1804308be1eaa020c007051e009c21a8017003a00543d487d1013a02243da80430f9d00e60738c2f00720d8416e808d0221009e00b80268073039c1ce817106c205440a78273011a01ac0374017865e005a010c0e7073a00841b04017802a005c007c03918ee1434007801d0eba0a9413f4039803a003c3ae80d30072212a00bc017001e342400e80610082003c00a80430322039c684801d000e012c5e684db0c66301c2c48245026501fe530828302022e22025c28b104202744074041802a0074007804a802f003c684801d002e0104030c351109901061a880e31095005e007801d000e010400b82170eb1005e00b87628097039c1b0808507521d72021c25d07ed01063068635179a0b14213874280730a94018c51103e5007600a800f000e223400e80310e661e943df8bcb0c6616240eb879c80630054446801d001e10cc6098275050e068c06b80c70132025c003838f006201cc04d8809007220e42888bcb0c6618e42c485ad02f609941988199042900e63a6872b0a22066451180ad144a14bc296401d802a304c13a82870346035c04c8097007210d415284190082026c00e404180620e045924039801e0054446800700fe1d143b181650e5d00c630d83050171005600a80db002a00e402080e50082005401c81590086026c003846f0062332c3df87eb0556075c0ea85890afa081c1374041802a003c21980390836001c3a0873301460a4c1c780610e960e1c227860d0aee18d462e854b04d6021426a80ae806310d440280a7006231d201cc00f002a1b9c02580150832003c37380390e2a01c437f4039802a001c37d8419071e1c2c148800f0dce1bfc0eb85830c6a0eb45e58718803b318c0bd40158072010c04d801d086a0a940bd85890b860052014c3850f5100561528014803b0074013c00f0e7100760078039003a1d7410580b6803b003c01c802900fe01042148027003900e6021809b000e00e421a82a502f616242e1833b19aa1be2025c717082e0252021c04b0086036e09d82bb1065010e06d800f0086012c3a980e580b2106c06fc7ef00e220b206dc04b0e3d032e1c3882c816f0ddc398404b8096032c06d80df016e0fec10b40df883208f438440db81a61e4c09b85c30b12075c3fc40cb801e00a421980cb0eba0edc10b40b7883602da069c007101d032e0a686e480f704040c4404b808601ec06580590836012c038832d0f99012e20d8435014e012c3fa40cb80f6010c02c80918e121c8420c8070804f0e3c03b82db04720c6c063818f004e32b203dc00f008600e42148059003b007422e87650292171200ec4330e7e1d541f2801c80970fec06a40438086012c41c40718556027c1c3843e8097010c051804b19960242025c04b07c20fac02180a3000e1c2c37d87150e36134403b8395190604a417982f5034e1bc40cc86ff048206e404f83930e1d012e02180a3086a1054226860b0b1201ec02180a3086a1054226860d0aee182c2c480711982012a038c435082a01c2051c00f000e1b9c3a08ccb0e9902861dc8a7a812b08f437f40438086025405080cb01461e7c22281d68197001c04887aa816f08f40534091886a024405340a1812a0284051832d0ff9028e152831c81430cb4053409d848e04fa04ac007012a1be4144809d0b86302c12886ee813b16240eb86f6812b0a9467b81d70e11010e021800f005101c6226860b0b1201c203dc1d70fd501c60eb86fe8097) (ReplayFast.packedGroup 6 0xc629408d80061ae2045c0030e79022600186ca810f000c428408180061f9203fc0030e2101ee001881e80f3000c40c407580061d82039c0030db901c6001883680df000c42b406d80061baa035c0030eb5018e001874680c3000c3a84059800620c202bc0030dc5015600186b480a7000c3dd404f80061cda026c0030f85012e00186be808f000c3bb404580061dc2021c0030e59010600187828077000c394403180061e52017c0030de900b600187908057000c3fb402980061c1a012c0030fd9008e001884e8043000c400401f83ba05aa00ec28d16ee327a004c0030011006e00187e501061eea00cc0031091004e001879a801f000c3ed400d8006209a005c00310a9001e0018766800b20f4001c003001e04bc0028007003e002c01287ef0ffe1c2420d8c03043a10cc2bb8d0b0c1a049c052852316ba1ff2001c01b001e003400280070ffe011c001400f800a00643664003800a001c00f800b00061ff2002c005000e007c14a800b001e000c20c800d0026006c1c7801d054611c410e85c5086618d401083ad06fd007620c800d001610cc38f883b180601e42bb80cb1a09004e005883907661c92002c00f001a04bc00380130016001c00f800f00061064006812f10720a8c15c8c1303462bec26a800504e2087c01588528027011c1c7802c801f004c00780190d6e001c00f800b19961b7c2148419000a1b84219814900f2183406a86d88027001c00580130032003c00283cd01ee1b82009c007003e002c00c86df179618fc2b386d501021b0a007c00b0095001e007873f001e002c003802300961aec3a28433003a1d8c20c80130dda0d6c60187650aee01e4306823b0899004e0078419086600743b1800b000e008c3a286bb00961d4c02780210eca004c11d401d801e002c00380230e8a1aec05286150ace10243a9401b80160012007c01b014e002c02580070d9a106414a80030ffa00743848025019a1ffc00780790491007600d800b014e001c36680030ffa106421a804b00521fbc027825301921ffc1f780130fe9006e20c800b000e008c0258005003600740178031102601e4021402f806200ea00ec4190016012c00386cf0dc2332c36f807900e21b6200dc00b00960e3c20c80070046007400d802f0e1a02441198295021900be00580050832001c011804b008200bc4098013008701c4405402f855610d40058295005d0106005804b1076004c06f401b8016001c011801d000a106401d800300361c9201dc2ab00160464408401b8016012c21680970006006c41c401d8832002c02580070d6e1b3c0eb80710b061b6431a80550235006e0058435051e04d420c804b0006006c00e8523104500c61048c028027025c1c68012805f094c0354025814e002c384835b0d99007612984190512002c21a82a51816062415c85cb020213542f78bf107ea113a00dc2530512002c21983c706060a0c2e183ed0b121d7c0eb87fa8033002c003401382060d1465782db058201b419b80248023027c16c400b80260064022801100160e8c00d844300dd004e2a88011001601cc008800b00360e8c3f7801904820104419801307ba056412140138746006400981390a9e0d243f7809f0556056c008800b003601342d0881b05b21e1200cc3ab002300440118019003715444044019803200bc1ee801108a200341f38443019a300c2bc83d50036058c031814504aa34ea00dc431005e0f74008845107ce00ec10d40198aa200bc1ee801108a2048c011846f193a15e42f68031101100462a8801b01da006c12f8011071e00bc1ee841b0a9e048c00c839907c2134403b8c45067a14ec19f850d05da147416680531971006609183e101f2006c01783dd003204e420d80bd0039006e008844310120e8c00d812300b203e41c380608037202401783dd07c2010a008c02f07ba153c419801104be015c091801b09be0e8a02bc25f04c5006e2bb860d0af217b401783dd083610c42a783e10732112c1c0838901f2134403b8c45033e0cfa008c809005e0f7420d844308620e8c26f85770c1a004422383e501f20e542688077067e069c02b8a1a8023110c2258381071203e42688077067e069c0088d3a8033006c00c8073888620241d1806f9a7601cc0308199088e2872030c38f1a7601cc688401b803220cc00d8809005e0f741d1808b052a056402084db10361fbc1ab81f103aa0182021c39900e900be2a8802f008611441f3802310120e8c22180731a76066450e4057833234ea026c7ef19b6206a021c02f001a1142017c551088600bc1c7888d170e048c0398d3b10120e8c1f081990022286c01dc38701f100be221802f01f60e542688077067e0cf401d8043034e2da424b403b8886048c17583e1014234ea017c0f9005e07f45c78035024604e40ad804c805f20cc07c8389088620240178be1074634ec01d8199016900be07c81231012015c09c815b005e0e8a02bc3e5083220cc0b7812307460e64167851107bd0156268838f012e058c16d8b2d01e601541ec862c809b20cc1a08419070e10c41cc82cf10122f440428352805f20cc1a0841908620e6426d85bb0785008612982a301910016002802f009a008440483e708621064226860b0b1200846838744809b007c017c00503d610641f384310792113430a8567009a00bc027c3e70862)) (q (ReplayFast.packedGroup 6 0x142006c007001a026c0068003002a0024048809d006a0044009824b0102082c03f401180a6092c022400d8002107400a808f014202d40018022801701ac027827d0115001e007800700060054005805900f201045e680110c65002e00581b30139002e14c81d5055609f459c802d00f6170c0d5859f0bc9001e00781770006000400a8047004a02540158081083a092c26d80a0800700140058009002a00041c78003001a0a8c02e841d030e0adc64c84d50b8a14342bb8007002e0d9c5e4803f0036327c64d804b018e088c12280188037000420e82a3002a3264286802f00aa095c00cc03f00020e9400a8009003a02b40c1817f0182089200bc015010a119437e802f00aa02fc12b8197002a0024058801c800f000400a805d00120e3c001800d05460adc2e285770016005c2e18589083a061c26a8019000e0d9c04282e318b201b2003c001002a017415182b70b8a15dc00b85c30b12006420e8c990a1a0e94004803f003a02b405880330036096c003803b0446031c053401b8546006c06281e6803b01a41dc801d04b62eac057401d992628d200cc25703ae0232006c047004a022412b800d077a00a2006cc55193d000e0108009003203a41c78001002a003401b8005000601ba006c0090032031c5c3805d002a001415182b718b217140a3806c80072e1c092803b00260a8c0ac800f0006003412f824b0086024c0554019800a002400a8001083a003c00e8019024a0cb4003401983aa2e1c02e838f00fe01e4151825f003100760078001002a002400282a7170e01741c7841d003a00bc12580a1178e02ac12f84d50a1a17141118599032e00fc65d8ca4803b0e3c20e825f054e075402e8019830e0adc64c84d50b8a1434052801e802f00bc64e804a80170ef40044001802e0054004801d00162e3c00c82050176024402e80050566171401d8001001e019c01140018c6a306c26a844102be0e7428c8ca9018601f468b838f000210341ae8c8b007100661ce8009171e0054002800f0076017404a82b700ce1714011842900b5005e00a80090032005c002800b007602ec14782b70b8a15dc28c825b1936031c62f401780122e3c024805f00e200c4039805d04ae005a00cc00900322e3c00540198012006400ec0ed00150066002800b0026005402e8091011e0acc2e485950b8a18d42bb80b7001e000c01d80570046109460d838f075a31740328104802f01c403a814b010d00560138009017634ec00c8005001e0034010824b002a007401d80510106001a00acd3b000a009c006824b0006003c00c854f0012097c00b802309b600541d280c902c22a1c5598467036d005e00b851d0012097c69d8005004e00341258021001e07540018019017601742a7838f170e00ec0ac803d00de010c06581570b5e2a44275853a807b002412f8d3b000a009c006824b000600f200bc00904be34ec0028027001a092c0018017007b0b9451340178012097c69d8005004e0034125800f0006006405d806f002e0e3c5c3803b007a0564021403d800600f4548846b152500f65ea8bbd1579005e004825f1a760014013800d0496008400781d50006006420e83a50a9e008c00b84db0192058401e8bd5150d010e21b8399049600840ea8063041a168416c81e506fa010a031c37106f2010e54483b9156900f652d84f308ce14dc0db850d15262a940e580428033001469d802700ba002400680210016092c5c780ed0076015c2128221017217142e385770c6a0f5467d8c9b010a031c01e819b00ca01bc08380190285009e00480270092017c69d8005001e001c010805704ae020a013c00500ee002401d81591a7602ec0fb825b00ba003c003802103aa018c12080ed004e01bc005839906ca008c1c7809f03ae06c42c185870b0a155c059820d0b4a15841388379035e06a428e83d280c7007403140778012049401d8d3b017601dc002801d80ae095c00e40778012017412d80bb1a7600ec092800500c7109400780570042002c0ea825701721464158838f0b8a15dc00f8c9b010a031c643862480bf0ab4205817307fa06040c1811f015206fa008c59f002100661f480188067121c019403d871600f202dc42501f9010e14c805e80370ac42e185890b3e006c027804300c60e6c045401b8036075c21d8088802f01dc00480fb09a2005c07083b904d20114023802d00b600ba065c231045e15ca05cc00f04ae008c26d80b880cb019400c40af867a02bc00c40c9859e006200fc5990aee007a00cc397003102e65958267049902ce21285770166326c61284d5018e02146338366812f025c02c405180ba0244028405d851e0a640264051877a008c0908b8f013201bc14e80c9000a003c00584db07c6032c0b680ef01ba1034075812d00ba014405c8b5509ee13f424840cb810a023c00784db019616645b240cb97c60082064c005016f10840478bc5016b136c00740b38c6a166414c854d18d6077a057c0af016a02cc05b89ba817b01140178067005902ee00282a3004102de05a830d139502d605780b306460c2c4de40b3864e0c9406740af862233d419483131599029e152828f18f1029611180851961028e04a80a1851e2f1204ec07b049600b2019c33300660ba2001c0030905026e00183208133000c0f640978006063204ac00318b5024600186d2811f) (q (ReplayFast.packedGroup 2 0x426d80228003001400380090016049404a8001083a00540c3400b80060264000841d001e00140038015001202ec005805f00760a0412b80bc8017002c02381b30059002e05d828b04ae028c00584db183200aa003c003002a0024003805d001a0164026806109b62f3431d80250b3607540f08097006a) (ReplayFast.packedGroup 0 0x1cb800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18211 : (runProg 6 (evenMask 217) (s18211,get4 s18211 0) p18211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h62 h63 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s18211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1311,(R (R Z7191 u16 16) u80 80),Z1311,Z1311⟩,(R u109 Z2315 109),Z3737⟩,⟨⟨(R u65 Z233 65),Z6052,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1497 93),Z7557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2530 49),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z512,Z6388,Z512,Z512⟩,Z1818,(R u120 Z2887 120),(R Z5105 u87 87)⟩,⟨⟨(R Z773 u80 80),(R (R Z6783 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2030,Z3460,(R Z5354 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5679 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,(R (R Z7407 u16 16) u80 80),Z1356,Z1356⟩,(R u62 (R u45 Z2337 45) 62),Z3799⟩,⟨⟨(R u72 Z328 72),Z6140,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1554 29),(R Z7613 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z4656⟩,⟨⟨Z551,Z6512,Z551,Z551⟩,Z1834,(R u124 Z3033 124),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6829,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u109 Z2116 109),Z3538,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127)⟩⟩,⟨⟨⟨Z87,Z5756,Z87,Z87⟩,⟨Z1410,(R (R Z7452 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2421 109),Z3881⟩,⟨⟨(R u65 Z434 65),Z6224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7734 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2650 u56 56) u60 60),(R (R (R Z4951 u63 63) u84 84) u127 127)⟩,⟨⟨Z585,Z6580,Z585,Z585⟩,(R u45 (R u39 Z1873 39) 45),(R u109 (R u93 Z3151 93) 109),(R Z5236 u96 96)⟩,⟨⟨Z993,Z6855,Z993,Z993⟩,(R Z2185 u108 108),Z3613,(R (R Z5458 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5972 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1460 u84 84) u96 96),Z7495,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u113 Z2506 113),(R Z4276 u84 84)⟩,⟨⟨Z495,(R (R Z6316 u16 16) u80 80),Z495,Z495⟩,⟨Z1756,Z7811,Z1756,Z1756⟩,(R (R Z2785 u86 86) u126 126),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6652 u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1968,Z3333,Z5293⟩,⟨⟨(R Z1119 u24 24),(R Z7009 u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2243,Z3671,(R Z5523 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,(R (R Z7199 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2320 109),Z3756⟩,⟨⟨Z264,Z6072,Z264,Z264⟩,⟨(R u29 Z1501 29),Z7580,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z525,Z6412,Z525,Z525⟩,Z1822,(R u113 Z2927 113),(R (R (R Z5114 u63 63) u87 87) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2041,Z3465,(R Z5375 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5711 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,(R (R Z7415 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2360 109),Z3842⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6160,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1565 29),Z7623,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2602 113),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z559,Z6528,Z559,Z559⟩,Z1838,(R u124 Z3080 124),(R (R Z5186 u63 63) u127 127)⟩,⟨⟨Z936,Z6833,Z936,Z936⟩,Z2151,Z3559,(R Z5434 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5782 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1416,(R (R Z7460 u16 16) u80 80),Z1416,Z1416⟩,Z2456,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z460,Z6252,Z460,Z460⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7750 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2654 u56 56) u60 60),(R Z4973 u87 87)⟩,⟨⟨Z599,Z6596,Z599,Z599⟩,Z1936,(R u62 (R Z3181 u61 61) 62),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1003,Z6862,Z1003,Z1003⟩,Z2189,Z3617,(R Z5467 u86 86)⟩⟩,⟨⟨⟨Z165,Z5992,Z165,Z165⟩,⟨(R u29 Z1475 29),(R Z7515 u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2514 113),(R Z4296 u84 84)⟩,⟨⟨Z499,(R (R (R Z6324 u16 16) u80 80) u108 108),Z499,Z499⟩,⟨Z1762,Z7845,Z1762,Z1762⟩,(R u120 (R u88 Z2870 88) 120),Z5064⟩,⟨⟨(R Z695 u16 16),Z6668,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1974,Z3351,(R (R Z5314 u84 84) u86 86)⟩,⟨⟨(R Z1169 u24 24),(R (R Z7069 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2251,Z3697,(R (R Z5533 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5637 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,Z7321,Z1329,Z1329⟩,(R u109 Z2328 109),Z3762⟩,⟨⟨Z282,Z6084,Z282,Z282⟩,⟨(R u29 Z1505 29),Z7584,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2556 113),Z4564⟩,⟨⟨Z542,Z6432,Z542,Z542⟩,Z1826,(R u62 Z2965 62),Z5133⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u120 Z2073 120),Z3496,(R Z5385 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5720 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,(R (R Z7436 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2383 45),Z3868⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z6192,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7691,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2612 113),(R Z4906 u86 86)⟩,⟨⟨Z567,Z6548,Z567,Z567⟩,Z1857,(R u124 Z3093 124),(R (R Z5208 u86 86) u87 87)⟩,⟨⟨Z959,Z6840,Z959,Z959⟩,Z2159,Z3572,(R (R (R Z5442 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5838,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1424,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1424,Z1424⟩,Z2469,Z4164⟩,⟨⟨Z475,Z6284,Z475,Z475⟩,⟨Z1729,(R Z7776 u108 108),Z1729,Z1729⟩,(R u124 (R u120 Z2671 120) 124),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6616,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1945,(R u62 Z3280 62),(R Z5263 u96 96)⟩,⟨⟨(R Z1010 u24 24),Z6869,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2211,Z3632,(R Z5475 u86 86)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6008,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1484 93),Z7521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2522,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z503,(R (R Z6348 u16 16) u80 80),Z503,Z503⟩,Z1789,(R u120 (R u88 Z2876 88) 120),(R (R Z5077 u84 84) u96 96)⟩,⟨⟨(R Z720 u80 80),Z6692,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u39 Z1980 39),Z3417,(R (R Z5322 u84 84) u86 86)⟩,⟨⟨(R u29 Z1255 29),Z7094,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2266 u60 60),Z3715,(R Z5545 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5658 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1348,(R (R Z7402 u16 16) u80 80),Z1348,Z1348⟩,(R u62 (R u45 Z2332 45) 62),Z3767⟩,⟨⟨Z291,Z6120,Z291,Z291⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7600,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2576 49),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z546,Z6496,Z546,Z546⟩,Z1830,(R u124 Z2988 124),(R Z5141 u96 96)⟩,⟨⟨Z894,(R Z6811 u108 108),Z894,Z894⟩,(R u45 Z2084 45),Z3528,(R (R (R Z5407 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1406,(R (R Z7445 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2395 45),Z3876⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z6208 u108 108),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z7718,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2616 113),Z4932⟩,⟨⟨Z575,Z6564,Z575,Z575⟩,Z1867,(R u124 (R Z3102 u108 108) 124),(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6848,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2179,Z3591,(R Z5448 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5956,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1442,(R (R Z7479 u16 16) u80 80),Z1442,Z1442⟩,(R (R Z2487 u80 80) u108 108),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z488,(R (R Z6309 u16 16) u80 80),Z488,Z488⟩,⟨Z1736,(R Z7797 u108 108),Z1736,Z1736⟩,(R u62 Z2751 62),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6632 u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1949,Z3324,Z5279⟩,⟨⟨Z1105,Z6880,Z1105,Z1105⟩,(R Z2237 u108 108),Z3641,(R (R (R Z5498 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6028,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1489 93),Z7534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2526 49),(R Z4352 u86 86)⟩,⟨⟨Z507,Z6366,Z507,Z507⟩,(R Z1813 u103 103),(R u120 Z2883 120),(R Z5089 u86 86)⟩,⟨⟨(R Z747 u16 16),Z6743,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u39 Z1989 39),Z3454,(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127)⟩,⟨⟨(R u93 Z1286 93),Z7151,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2308 45),Z3726,(R (R (R Z5558 u63 63) u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5597 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1315,(R (R Z7192 u16 16) u80 80),Z1315,Z1315⟩,(R u109 Z2316 109),Z3738⟩,⟨⟨Z244,Z6060,Z244,Z244⟩,⟨(R u93 Z1498 93),Z7560,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2531 49),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z518,Z6392,Z518,Z518⟩,Z1819,(R u49 Z2895 49),(R Z5108 u87 87)⟩,⟨⟨(R Z774 u80 80),(R (R Z6784 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u39 Z2031 39),Z3462,(R (R Z5368 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5692 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,(R (R Z7408 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2338 45),Z3800⟩,⟨⟨(R u72 Z331 72),Z6148,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1555 29),Z7618,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z555,Z6516,Z555,Z555⟩,Z1835,(R u124 Z3035 124),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6830,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u109 Z2122 109),Z3539,(R Z5431 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5760 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1411,(R (R Z7453 u16 16) u80 80),Z1411,Z1411⟩,Z2435,Z4096⟩,⟨⟨(R u65 Z447 65),Z6228,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7735,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2651 u56 56),(R (R (R Z4965 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z590 u16 16),Z6584,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u109 Z1905 109),(R u62 Z3169 62),Z5238⟩,⟨⟨Z997,(R Z6856 u108 108),Z997,Z997⟩,(R Z2186 u108 108),Z3614,(R (R Z5459 u86 86) u96 96)⟩⟩,⟨⟨⟨Z141,Z5976,Z141,Z141⟩,⟨(R u29 Z1468 29),Z7496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2507 113),(R Z4280 u84 84)⟩,⟨⟨Z496,(R (R Z6320 u16 16) u80 80),Z496,Z496⟩,⟨Z1759,Z7814,Z1759,Z1759⟩,Z2787,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6656,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1971,Z3335,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1120,Z7015,Z1120,Z1120⟩,Z2246,Z3675,(R Z5526 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5616 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,(R Z7265 u108 108),Z1322,Z1322⟩,(R u109 Z2322 109),Z3758⟩,⟨⟨Z267,(R Z6074 u108 108),Z267,Z267⟩,⟨(R u29 Z1502 29),(R Z7581 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),(R (R (R Z4550 u63 63) u96 96) u127 127)⟩,⟨⟨Z531,Z6420,Z531,Z531⟩,Z1823,(R u113 Z2933 113),(R Z5116 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6795,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u120 Z2068 120),Z3467,(R Z5376 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5712 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R (R Z7417 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2362 109),Z3848⟩,⟨⟨(R u72 Z383 72),Z6172,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1567 29),Z7626,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z560,Z6536,Z560,Z560⟩,Z1840,(R u124 Z3085 124),(R (R Z5197 u84 84) u96 96)⟩,⟨⟨Z941,Z6834,Z941,Z941⟩,Z2152,Z3563,(R Z5436 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5801 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1418,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1418,Z1418⟩,(R Z2457 u16 16),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z470,Z6256,Z470,Z470⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7769 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 (R u120 Z2659 120) 124),(R Z4974 u87 87)⟩,⟨⟨Z605,(R Z6604 u108 108),Z605,Z605⟩,Z1937,(R u62 (R Z3182 u61 61) 62),(R Z5258 u96 96)⟩,⟨⟨Z1004,(R Z6863 u108 108),Z1004,Z1004⟩,Z2197,Z3618,(R Z5468 u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5996,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1477 29),Z7516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2515 113),(R (R (R Z4310 u63 63) u84 84) u127 127)⟩,⟨⟨Z500,(R (R Z6328 u16 16) u80 80),Z500,Z500⟩,Z1763,(R u120 (R u88 Z2873 88) 120),Z5068⟩,⟨⟨Z696,Z6672,Z696,Z696⟩,Z1975,Z3357,(R (R Z5315 u84 84) u86 86)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7076 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2253,Z3708,(R (R Z5535 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5642 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,Z7349,Z1330,Z1330⟩,Z2329,Z3763⟩,⟨⟨(R u72 Z284 72),Z6088,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1506 29),Z7586,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2557 113),Z4568⟩,⟨⟨Z543,Z6436,Z543,Z543⟩,Z1827,(R Z2970 u60 60),(R (R Z5137 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6801,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u72 Z2074 72),Z3498,(R (R (R Z5389 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,(R (R Z7438 u16 16) u80 80),Z1381,Z1381⟩,(R u45 (R u39 Z2384 39) 45),Z3873⟩,⟨⟨(R u72 Z392 72),Z6196,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1628 u24 24),Z7692,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2613 113),Z4912⟩,⟨⟨Z568,Z6552,Z568,Z568⟩,Z1860,(R u124 Z3096 124),(R (R Z5211 u86 86) u96 96)⟩,⟨⟨Z960,(R Z6841 u108 108),Z960,Z960⟩,Z2161,Z3574,(R Z5444 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5842 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1425,(R (R (R Z7473 u16 16) u80 80) u108 108),Z1425,Z1425⟩,Z2475,Z4168⟩,⟨⟨Z478,(R (R Z6296 u16 16) u80 80),Z478,Z478⟩,⟨Z1730,(R Z7777 u108 108),Z1730,Z1730⟩,(R u49 Z2682 49),(R Z5007 u96 96)⟩,⟨⟨(R Z615 u108 108),Z6620,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1946,(R u124 (R u120 Z3307 120) 124),(R (R (R Z5267 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z1015 u24 24),Z6873,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2215,Z3633,(R (R (R Z5480 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6012,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1485 93),Z7522,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2523 49),(R Z4330 u86 86)⟩,⟨⟨Z504,Z6349,Z504,Z504⟩,Z1799,(R u120 (R u88 Z2879 88) 120),(R Z5079 u84 84)⟩,⟨⟨(R Z721 u80 80),Z6696,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u39 Z1983 39),Z3434,(R (R (R Z5329 u84 84) u87 87) u96 96)⟩,⟨⟨(R u29 Z1267 29),Z7102,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2299 45),Z3716,(R Z5546 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,(R (R Z7403 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2333 45),Z3773⟩,⟨⟨Z300,Z6128,Z300,Z300⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7607,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2577 49),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨Z547,Z6500,Z547,Z547⟩,Z1831,(R Z2997 u126 126),(R Z5142 u96 96)⟩,⟨⟨Z906,Z6812,Z906,Z906⟩,Z2107,Z3531,(R (R (R Z5411 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1407,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1407,Z1407⟩,(R u45 (R u39 Z2397 39) 45),Z3877⟩,⟨⟨Z406,Z6212,Z406,Z406⟩,⟨(R (R Z1632 u16 16) u24 24),Z7722,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2617 113),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z579,Z6568,Z579,Z579⟩,(R Z1868 u108 108),(R u124 (R Z3103 u108 108) 124),(R Z5229 u87 87)⟩,⟨⟨(R Z986 u84 84),(R Z6849 u108 108),(R Z986 u84 84),(R Z986 u84 84)⟩,Z2182,Z3593,(R Z5449 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5960,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 Z1443 124),(R (R Z7481 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2490 49),Z4203⟩,⟨⟨Z489,(R (R Z6310 u16 16) u80 80),Z489,Z489⟩,⟨Z1749,(R Z7798 u108 108),Z1749,Z1749⟩,(R u62 Z2754 62),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6636 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1950,Z3325,Z5280⟩,⟨⟨Z1114,Z6900,Z1114,Z1114⟩,(R Z2238 u108 108),Z3642,(R (R (R Z5502 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z7546 u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2527 49),(R (R (R Z4367 u63 63) u86 86) u127 127)⟩,⟨⟨Z508,Z6368,Z508,Z508⟩,(R Z1814 u103 103),(R u120 (R u88 Z2884 88) 120),(R (R Z5091 u86 86) u96 96)⟩,⟨⟨(R Z748 u16 16),(R (R Z6779 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u39 Z1993 39),Z3455,(R Z5342 u84 84)⟩,⟨⟨(R u93 Z1292 93),Z7158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u45 Z2312 45) u61 61),Z3729,(R Z5566 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5601 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1316,(R (R Z7194 u16 16) u80 80),Z1316,Z1316⟩,(R u109 Z2318 109),Z3739⟩,⟨⟨Z247,Z6064,Z247,Z247⟩,⟨(R u93 Z1499 93),Z7563,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2532 49),Z4496⟩,⟨⟨Z519,Z6396,Z519,Z519⟩,Z1820,(R u49 Z2901 49),(R Z5109 u87 87)⟩,⟨⟨Z776,(R (R Z6787 u16 16) u80 80),Z776,Z776⟩,(R u39 Z2032 39),Z3463,(R (R (R (R Z5372 u63 63) u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5697 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R (R Z7410 u16 16) u80 80),Z1358,Z1358⟩,(R u62 (R u45 Z2339 45) 62),Z3823⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z6152,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u29 Z1556 29),Z7621,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z556,Z6520,Z556,Z556⟩,Z1836,(R Z3051 u127 127),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R Z933 u84 84),Z6831,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2136,Z3540,(R (R Z5432 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5773 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1413,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1413,Z1413⟩,Z2440,Z4104⟩,⟨⟨Z455,(R (R Z6236 u16 16) u80 80),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7741 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2652 u60 60),(R Z4969 u87 87)⟩,⟨⟨(R Z591 u16 16),Z6588,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u109 Z1906 109),(R u62 Z3172 62),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z998,Z6857,Z998,Z998⟩,Z2187,Z3615,(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127)⟩⟩,⟨⟨⟨Z161,Z5980,Z161,Z161⟩,⟨(R u29 Z1473 29),Z7500,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2509 113),(R Z4288 u84 84)⟩,⟨⟨Z497,(R (R (R Z6321 u16 16) u80 80) u108 108),Z497,Z497⟩,⟨Z1760,(R Z7818 u108 108),Z1760,Z1760⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z5058 u86 86)⟩,⟨⟨Z671,Z6660,Z671,Z671⟩,Z1972,Z3337,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z1161,Z7033,Z1161,Z1161⟩,Z2247,Z3677,(R Z5527 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,(R (R Z7296 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2323 109),Z3759⟩,⟨⟨(R u72 Z275 72),(R Z6076 u108 108),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1503 29),Z7582,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2554 113),(R (R (R Z4551 u63 63) u96 96) u127 127)⟩,⟨⟨Z539,Z6428,Z539,Z539⟩,Z1824,Z2946,(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6797,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u72 Z2069 72),Z3489,(R (R (R Z5381 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5716 u63 63) u96 96) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R (R Z7419 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2364 109),Z3861⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6180,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1591 93),Z7629,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2604 113),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z562,Z6540,Z562,Z562⟩,Z1848,(R u124 Z3089 124),(R Z5203 u84 84)⟩,⟨⟨Z953,Z6838,Z953,Z953⟩,Z2156,Z3566,(R Z5437 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5806 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1419,(R (R Z7462 u16 16) u80 80),Z1419,Z1419⟩,(R Z2458 u16 16),(R Z4128 u84 84)⟩,⟨⟨Z471,Z6272,Z471,Z471⟩,⟨Z1712,Z7770,Z1712,Z1712⟩,(R u120 Z2660 120),(R (R (R Z4978 u63 63) u87 87) u127 127)⟩,⟨⟨(R Z612 u80 80),Z6608,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1940,(R u62 (R Z3183 u61 61) 62),(R Z5261 u96 96)⟩,⟨⟨Z1005,(R Z6864 u108 108),Z1005,Z1005⟩,Z2198,Z3619,(R (R (R Z5472 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6000,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1478 29),Z7517,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u113 Z2517 113),(R (R (R Z4311 u63 63) u84 84) u127 127)⟩,⟨⟨Z501,(R (R Z6332 u16 16) u80 80),Z501,Z501⟩,Z1765,(R u120 Z2874 120),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R Z718 u80 80),Z6676,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1976,Z3359,(R (R Z5317 u84 84) u86 86)⟩,⟨⟨(R Z1172 u24 24),Z7082,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2255,Z3710,(R (R Z5537 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5646 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1332,(R (R Z7398 u16 16) u80 80),Z1332,Z1332⟩,(R u45 Z2330 45),Z3764⟩,⟨⟨(R u72 Z286 72),Z6092,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7587,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2558 113),Z4572⟩,⟨⟨Z544,Z6440,Z544,Z544⟩,Z1828,(R u124 Z2975 124),(R Z5138 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6805,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u120 (R u72 Z2075 72) 120),Z3512,(R Z5398 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5732 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1394,(R (R Z7443 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2386 45),Z3874⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6200,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R Z1629 u16 16),Z7697,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2614 113),Z4916⟩,⟨⟨Z569,Z6556,Z569,Z569⟩,(R Z1865 u108 108),(R u124 (R Z3099 u108 108) 124),(R Z5216 u86 86)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6842,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2162,Z3575,(R Z5445 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5846 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1427,(R (R Z7475 u16 16) u80 80),Z1427,Z1427⟩,(R (R Z2483 u80 80) u108 108),Z4172⟩,⟨⟨Z483,(R (R Z6300 u16 16) u80 80),Z483,Z483⟩,⟨Z1733,(R Z7781 u108 108),Z1733,Z1733⟩,Z2734,(R (R (R Z5011 u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6624,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1947,Z3318,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u29 Z1044 29),Z6874,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2235,Z3637,(R Z5488 u86 86)⟩⟩,⟨⟨⟨Z182,Z6016,Z182,Z182⟩,⟨(R u93 Z1486 93),(R Z7524 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2524 49),(R Z4334 u86 86)⟩,⟨⟨Z505,Z6357,Z505,Z505⟩,Z1800,(R u120 (R u88 Z2881 88) 120),(R Z5083 u84 84)⟩,⟨⟨Z722,Z6704,Z722,Z722⟩,(R u39 Z1984 39),Z3451,(R (R Z5334 u84 84) u87 87)⟩,⟨⟨Z1278,Z7144,Z1278,Z1278⟩,(R u45 Z2301 45),Z3718,(R (R (R Z5550 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5671 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1354,Z1354⟩,(R u62 (R u45 Z2335 45) 62),Z3793⟩,⟨⟨Z314,Z6132,Z314,Z314⟩,⟨(R u93 Z1532 93),Z7611,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2578 49),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z548,Z6504,Z548,Z548⟩,Z1832,Z2999,(R Z5143 u96 96)⟩,⟨⟨Z907,Z6813,Z907,Z907⟩,(R u109 Z2110 109),Z3533,(R (R (R Z5420 u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1408,(R (R Z7447 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2409 109),Z3878⟩,⟨⟨(R u1 Z408 1),Z6216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7728,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,(R Z4943 u84 84)⟩,⟨⟨Z580,Z6572,Z580,Z580⟩,(R Z1869 u108 108),(R u124 (R Z3104 u108 108) 124),(R Z5230 u87 87)⟩,⟨⟨Z991,Z6850,Z991,Z991⟩,(R Z2183 u108 108),Z3594,(R (R (R Z5453 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5964,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u124 Z1449 124),Z7490,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2496 49),(R Z4211 u96 96)⟩,⟨⟨Z491,(R (R Z6312 u16 16) u80 80),Z491,Z491⟩,⟨Z1753,(R Z7799 u108 108),Z1753,Z1753⟩,(R u120 Z2763 120),Z5037⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6640 u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1957,Z3326,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R Z1116 u24 24),(R Z6994 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z2239 u108 108),Z3647,(R Z5516 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1492 93),Z7552,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2528 49),(R (R (R Z4419 u63 63) u87 87) u127 127)⟩,⟨⟨Z509,(R Z6376 u108 108),Z509,Z509⟩,Z1815,(R u120 (R u88 Z2885 88) 120),(R (R (R Z5101 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z771 u80 80),(R (R Z6780 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u39 Z1996 39),Z3456,(R Z5343 u84 84)⟩,⟨⟨Z1307,Z7166,Z1307,Z1307⟩,(R u109 Z2313 109),Z3733,(R (R (R Z5571 u63 63) u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5603 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1317,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1317,Z1317⟩,(R u109 Z2319 109),Z3741⟩,⟨⟨Z255,Z6068,Z255,Z255⟩,⟨Z1500,Z7578,Z1500,Z1500⟩,(R u113 Z2551 113),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z522,Z6408,Z522,Z522⟩,Z1821,(R u49 Z2902 49),(R Z5110 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6792 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u39 Z2035 39),Z3464,(R Z5373 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5701 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,(R (R Z7412 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2356 109),Z3830⟩,⟨⟨(R u72 Z380 72),Z6156,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1564 29),Z7622,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2591 49),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z557,Z6524,Z557,Z557⟩,Z1837,(R u124 Z3079 124),(R (R Z5182 u63 63) u127 127)⟩,⟨⟨(R Z934 u86 86),(R Z6832 u108 108),(R Z934 u86 86),(R Z934 u86 86)⟩,Z2150,Z3542,(R Z5433 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5778 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1414,(R (R Z7455 u16 16) u80 80),Z1414,Z1414⟩,Z2452,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z459,Z6240,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7748 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2653 u56 56) u60 60),(R Z4972 u87 87)⟩,⟨⟨Z593,Z6592,Z593,Z593⟩,Z1924,(R u62 (R Z3180 u61 61) 62),Z5253⟩,⟨⟨Z999,Z6858,Z999,Z999⟩,(R Z2188 u108 108),Z3616,(R Z5466 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5988,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1474 29),Z7513,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2511 113),(R Z4292 u84 84)⟩,⟨⟨Z498,(R (R (R Z6322 u16 16) u80 80) u108 108),Z498,Z498⟩,⟨Z1761,(R Z7823 u108 108),Z1761,Z1761⟩,(R u120 Z2867 120),(R Z5062 u96 96)⟩,⟨⟨(R Z694 u16 16),Z6664,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1973,Z3339,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨Z1167,(R (R Z7068 u16 16) u80 80),Z1167,Z1167⟩,Z2249,Z3684,(R (R (R Z5531 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5624 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R (R Z7299 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2325 109),Z3761⟩,⟨⟨(R u72 Z277 72),Z6080,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7583,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2555 113),(R (R (R Z4552 u63 63) u96 96) u127 127)⟩,⟨⟨Z541,Z6429,Z541,Z541⟩,Z1825,(R u62 Z2952 62),(R Z5127 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6799 u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u120 (R u72 Z2072 72) 120),Z3495,(R Z5383 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5719 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,(R (R Z7422 u16 16) u80 80),Z1376,Z1376⟩,Z2382,Z3866⟩,⟨⟨(R u72 Z386 72),Z6184,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z7688,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u113 Z2605 113),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z565,(R Z6544 u108 108),Z565,Z565⟩,Z1851,(R u124 Z3091 124),(R (R (R Z5207 u63 63) u84 84) u127 127)⟩,⟨⟨Z954,Z6839,Z954,Z954⟩,Z2157,Z3569,(R Z5438 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5810 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1421,(R (R Z7463 u16 16) u80 80),Z1421,Z1421⟩,(R Z2459 u16 16),Z4152⟩,⟨⟨Z472,Z6276,Z472,Z472⟩,⟨Z1723,Z7775,Z1723,Z1723⟩,(R u124 Z2662 124),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6612,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1943,Z3264,(R Z5262 u96 96)⟩,⟨⟨Z1009,(R Z6868 u108 108),Z1009,Z1009⟩,Z2210,Z3620,(R Z5474 u86 86)⟩⟩,⟨⟨⟨Z176,(R Z6004 u108 108),Z176,Z176⟩,⟨(R (R u29 Z1483 29) u61 61),Z7518,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2521 113),(R (R (R Z4312 u63 63) u84 84) u127 127)⟩,⟨⟨Z502,(R (R Z6336 u16 16) u80 80),Z502,Z502⟩,(R u39 Z1770 39),(R u120 (R u88 Z2875 88) 120),(R (R Z5073 u84 84) u86 86)⟩,⟨⟨(R Z719 u80 80),Z6680,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u39 Z1978 39),Z3413,(R (R Z5320 u84 84) u86 86)⟩,⟨⟨Z1254,Z7090,Z1254,Z1254⟩,Z2260,Z3713,(R (R (R (R Z5541 u63 63) u87 87) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5656 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1347,(R (R Z7400 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2331 45),Z3765⟩,⟨⟨(R u72 Z288 72),Z6116,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1508 29),Z7597,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2575,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z545,Z6448,Z545,Z545⟩,Z1829,(R u124 Z2986 124),(R Z5139 u96 96)⟩,⟨⟨Z883,Z6807,Z883,Z883⟩,(R u120 (R u72 Z2076 72) 120),Z3527,(R (R (R Z5402 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5733 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,(R (R Z7444 u16 16) u80 80),Z1395,Z1395⟩,(R u45 (R u39 Z2393 39) 45),Z3875⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6204,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7699,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2615 113),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z574,Z6560,Z574,Z574⟩,(R Z1866 u108 108),(R u124 Z3100 124),(R Z5217 u86 86)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6843,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z2170,Z3589,(R Z5447 u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5856 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1430,(R (R Z7478 u16 16) u80 80),Z1430,Z1430⟩,(R (R Z2486 u80 80) u108 108),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z486,(R (R Z6308 u16 16) u80 80),Z486,Z486⟩,⟨Z1735,Z7793,Z1735,Z1735⟩,(R u62 Z2743 62),Z5014⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6628,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1948,Z3323,Z5278⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6877,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R Z2236 u108 108),Z3639,(R (R (R Z5493 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6020,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1488 93),(R Z7532 u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2525 49),(R Z4336 u86 86)⟩,⟨⟨Z506,Z6360,Z506,Z506⟩,(R Z1812 u103 103),(R u120 (R u88 Z2882 88) 120),(R (R Z5088 u86 86) u87 87)⟩,⟨⟨Z724,Z6708,Z724,Z724⟩,(R u39 Z1987 39),Z3452,(R (R Z5335 u84 84) u87 87)⟩,⟨⟨(R u93 Z1281 93),(R Z7145 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2302 45),Z3719,(R Z5554 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,(R (R Z7405 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2336 45),Z3794⟩,⟨⟨(R u39 Z320 39),Z6136,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1553,(R Z7612 u108 108),Z1553,Z1553⟩,(R u49 Z2579 49),Z4652⟩,⟨⟨Z550,(R Z6508 u108 108),Z550,Z550⟩,Z1833,(R u124 Z3028 124),(R (R (R Z5147 u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6817,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u109 Z2115 109),Z3536,(R (R Z5424 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1409,(R (R Z7450 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2412 109),Z3879⟩,⟨⟨(R u1 Z414 1),Z6220,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2649 u56 56) u60 60),(R Z4947 u84 84)⟩,⟨⟨Z581,(R Z6576 u108 108),Z581,Z581⟩,(R Z1870 u108 108),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5234 u63 63) u87 87) u127 127)⟩,⟨⟨Z992,Z6851,Z992,Z992⟩,(R Z2184 u108 108),Z3595,(R (R Z5457 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5968,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u124 Z1455 124),(R Z7494 u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2505 49),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z492,(R (R Z6314 u16 16) u80 80),Z492,Z492⟩,⟨Z1755,(R Z7802 u108 108),Z1755,Z1755⟩,(R u120 Z2772 120),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6644 u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1962,Z3328,Z5292⟩,⟨⟨(R Z1117 u24 24),Z7008,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z2240 u108 108),Z3656,(R (R (R Z5520 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6040,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1495 93),Z7556,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2529 49),Z4452⟩,⟨⟨Z511,Z6381,Z511,Z511⟩,(R Z1817 u103 103),(R u120 (R u88 Z2886 88) 120),(R (R Z5104 u87 87) u96 96)⟩,⟨⟨(R Z772 u80 80),(R (R Z6782 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u39 Z2001 39),Z3458,(R Z5347 u84 84)⟩,⟨⟨Z1309,Z7169,Z1309,Z1309⟩,(R u109 Z2314 109),Z3735,(R (R (R Z5576 u63 63) u87 87) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18211 ok18211)
