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
private def s21896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967589650476) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 6789140486433576091660) (lf 12282388627) (lf 12282388627)) (lf 1098997070428668052) (lf 13798700558169410289718)) (node (node (lf 95118293049483) (lf 698140415009931276) (lf 95118293049483) (lf 95118293049483)) (node (lf 516147) (lf 747687703466000420) (lf 516147) (lf 516147)) (lf 1810589) (lf 3547567)) (node (node (lf 5972877321) (lf 1130511269750145062) (lf 5972877321) (lf 5972877321)) (node (lf 1153027620231151800) (lf 1062957271447371844) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449944167) (lf 3309933)) (node (node (lf 466981) (lf 140754334580840) (lf 466981) (lf 466981)) (lf 8560262138234951729288) (lf 9298240007367613317292) (lf 1425454))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 1153040261258608652) (lf 134702322458773) (lf 134702322458773)) (lf 118211661586583) (lf 2072827)) (node (node (lf 96217938911371) (lf 1130511268139532302) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056347) (lf 1098968476817162276) (lf 2056347) (lf 2056347)) (lf 14967038111) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 1130522266074546232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 9076843028238220197958) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3506557)) (node (node (lf 1053937981860438154) (lf 675614716265152520) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 130305886871749) (lf 16040943791) (lf 117660629778496))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (node (lf 105015777091735) (lf 7969669061156398088212) (lf 105015777091735) (lf 105015777091735)) (lf 15101272265) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 140754333892628) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 9076770953051996094502) (lf 12685058221) (lf 12685058221)) (lf 1153045214564942040) (lf 3227973)) (node (node (lf 15033680028) (lf 1130537660042870852) (lf 15033680028) (lf 15033680028)) (node (lf 48933166964805) (lf 1153049062452035672) (lf 48933166964805) (lf 48933166964805)) (lf 15906726059) (lf 1277980)) (node (node (lf 1062952877763625100) (lf 8707610875103090622472) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 122059348295822) (lf 132507192107241) (lf 139651667968076))) (node (node (node (lf 9195012228) (lf 1130512367248523272) (lf 9195012228) (lf 9195012228)) (node (lf 9076653868811560468630) (lf 9076626829067826954262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728667) (lf 141303419248833)) (node (node (lf 100615985488019) (lf 1130511269615927332) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 972878680488017976) (lf 12953575607) (lf 12953575607)) (lf 7047258181) (lf 3318163)) (node (node (lf 127005338427527) (lf 127553751547984) (lf 127005338427527) (lf 127005338427527)) (lf 48933703852041) (lf 130307900154029) (lf 98967589650476)) (node (node (lf 385069) (lf 7969885227341442498568) (lf 385069) (lf 385069)) (lf 14430134419) (lf 9224480056519836713138) (lf 105563585773596)))) (node (node (node (node (lf 1138821) (lf 7527172396562072010796) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 7231952416195958210572) (lf 1482805) (lf 1482805)) (lf 65426915254343) (lf 135805995245751)) (node (node (lf 112710479093893) (lf 828747552983023628) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548459) (lf 1153012775078117412) (lf 1548459) (lf 1548459)) (lf 6510338135) (lf 3211535)) (node (node (lf 5973155861) (lf 137999850012710) (lf 5973155861) (lf 5973155861)) (node (lf 1459221259681832964) (lf 9076770969544670511172) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7986864231) (lf 3277173)) (node (node (lf 7046897701) (lf 630578719991365640) (lf 7046897701) (lf 7046897701)) (lf 1679563) (lf 69826438291503) (lf 112162266251316))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (node (lf 9002839869819446395028) (lf 9076473702282449567758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8191327264458147414166) (lf 14020088513050675347548)) (node (node (lf 10671480967) (lf 1130493676355878932) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 8707836070477622345764) (lf 4362575917) (lf 4362575917)) (lf 1843297) (lf 3359031)) (node (node (lf 1302559) (lf 1071957876786708536) (lf 1302559) (lf 1302559)) (node (lf 1468229559387742214) (lf 1044953867785797712) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13282160193960349040712) (lf 3408255)) (node (node (lf 7315234829) (lf 6125057697579801018376) (lf 7315234829) (lf 7315234829)) (lf 130305886822541) (lf 17114718383) (lf 139650862661696))) (node (node (node (lf 10134560903) (lf 698139315229851656) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669463) (lf 7969822183543728963604) (lf 135802102669463) (lf 135802102669463)) (lf 104576584825608356753915930) (lf 9445881521099733975230)) (node (node (lf 12147925139) (lf 137998776270870) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 1153052357631524902) (lf 16980091053) (lf 16980091053)) (lf 942183) (lf 3211591)) (node (node (lf 1351717) (lf 138001997496390) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 9076870070726705397868) (lf 57729796874311) (lf 57729796874311)) (lf 1941613) (lf 95668115193886)) (node (node (lf 7449468943) (lf 828737103596027912) (lf 7449468943) (lf 7449468943)) (lf 1071978770662473870) (lf 1153054011731837160) (lf 1835104))) (node (node (node (lf 13422895236) (lf 1130522262853320712) (lf 13422895236) (lf 13422895236)) (node (lf 466999) (lf 891795194960723990) (lf 466999) (lf 466999)) (lf 6510321741) (lf 1157564758318907584)) (node (node (lf 118208171532423) (lf 1130522264732368932) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 8560262128882793775160) (lf 12819292335) (lf 12819292335)) (lf 15906709733) (lf 3490145)) (node (node (lf 126456052375686) (lf 138004682096720) (lf 126456052375686) (lf 126456052375686)) (lf 128106595147973) (lf 139104396091597) (lf 112161729380396)) (node (node (lf 925743) (lf 972852292208951304) (lf 925743) (lf 925743)) (lf 16443400389) (lf 1675407238955302964) (lf 139648446742556)))) (node (node (node (node (lf 1204363) (lf 139649520484396) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 7969876222341210996748) (lf 134702591025331) (lf 134702591025331)) (lf 103367511432038939215151126) (lf 135805189939383)) (node (node (lf 918820095354028164) (lf 972862741059141644) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564843) (lf 1153022670682914852) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3391773)) (node (node (lf 237595) (lf 1130531060959739942) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 972886377069412422) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 3252619)) (node (node (lf 860169) (lf 6789068426640514777096) (lf 860169) (lf 860169)) (lf 1663115) (lf 140203907735783) (lf 139650057355316))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508519) (lf 7969885230639977381902) (lf 65424767508519) (lf 65424767508519)) (lf 9076798001593970114710) (lf 141304224719085)) (node (node (lf 1543675923) (lf 1130504671472320532) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 9076861023945032040484) (lf 8389107765) (lf 8389107765)) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 10671546511) (lf 107762542051396) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 1062977062656868432) (lf 127008023060679) (lf 127008023060679)) (lf 131957033582820) (lf 86871887822876)) (node (node (lf 130303739125901) (lf 8560027915313891016712) (lf 130303739125901) (lf 130303739125901)) (lf 8707854107422429315212) (lf 62129856946257) (lf 1638472))) (node (node (node (lf 11208351879) (lf 1130493675550572552) (lf 11208351879) (lf 11208351879)) (node (lf 105015642742935) (lf 8781623037976501747732) (lf 105015642742935) (lf 105015642742935)) (lf 2056413) (lf 141304359002337)) (node (node (lf 12147925125) (lf 1107970730551590934) (lf 12147925125) (lf 12147925125)) (node (lf 4362592287) (lf 8560172056890246201400) (lf 4362592287) (lf 4362592287)) (lf 1990885) (lf 3391821)) (node (node (lf 98967590576260) (lf 1130531063107223622) (lf 98967590576260) (lf 98967590576260)) (lf 57729259986953) (lf 68726792429613) (lf 109961766567966)) (node (node (lf 131403384971407) (lf 1153022668803866632) (lf 131403384971407) (lf 131403384971407)) (lf 62128917192777) (lf 140753663525096) (lf 139654083887216))) (node (node (node (lf 11476770955) (lf 1130533257969762312) (lf 11476770955) (lf 11476770955)) (node (lf 532537) (lf 1044917583902015510) (lf 532537) (lf 532537)) (lf 6241755165) (lf 3195139)) (node (node (lf 963857191810515078) (lf 1130533259848810532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325167) (lf 1153049060304551992) (lf 17114325167) (lf 17114325167)) (lf 16443613413) (lf 3195235)) (node (node (lf 2617548809) (lf 17181925456) (lf 2617548809) (lf 2617548809)) (lf 128106595147913) (lf 139104127590573) (lf 1409068)) (node (node (lf 7583834157) (lf 8560262102494514708488) (lf 7583834157) (lf 7583834157)) (lf 14564237461) (lf 139104664461493) (lf 7896107270340352737310)))) (node (node (node (node (lf 4630585349) (lf 138550143057966) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 1062926485121794060) (lf 103916265447573) (lf 103916265447573)) (lf 135804250415303) (lf 1112522164304265398)) (node (node (lf 1171471) (lf 1130533258238197772) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 972867685371740196) (lf 1466523) (lf 1466523)) (lf 17114603743) (lf 3408159)) (node (node (lf 1269907) (lf 882806692436803640) (lf 1269907) (lf 1269907)) (node (lf 15369609413) (lf 140750776565830) (lf 15369609413) (lf 15369609413)) (lf 16577847527) (lf 3219847)) (node (node (lf 11611234443) (lf 1153002877594271752) (lf 11611234443) (lf 11611234443)) (lf 44535388872717) (lf 140203907735727) (lf 1490998))) (node (node (node (lf 1105927) (lf 131954818023496) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 9076861011850404134926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510288969) (lf 9335178535360133824700)) (node (node (lf 12013723795) (lf 1044920335634071572) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 1044926379995037734) (lf 12953559221) (lf 12953559221)) (lf 17248821471) (lf 3522881)) (node (node (lf 15100797085) (lf 1130531062973005892) (lf 15100797085) (lf 15100797085)) (node (lf 15503777927) (lf 1108015258624950352) (lf 15503777927) (lf 15503777927)) (lf 131957033566408) (lf 100066027552796)) (node (node (lf 1062952877763674276) (lf 7305658325498614562824) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16040681615) (lf 62129722695761) (lf 123158993305676))) (node (node (node (lf 13356032135) (lf 1130504670667014152) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 7305739397988488773654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056415) (lf 141304358772929)) (node (node (lf 3691241495) (lf 1130494776941264932) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 7969885253729721565240) (lf 8523341879) (lf 8523341879)) (lf 133056612319460) (lf 3359063)) (node (node (lf 3691372583) (lf 1130538759688732742) (lf 3691372583) (lf 3691372583)) (lf 57730333745221) (lf 132507057873101) (lf 1294366)) (node (node (lf 1071952929991475342) (lf 8560172030501967134728) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1761491) (lf 16443662515) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 140747891343368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416630964) (lf 9076843001849941131286) (lf 12416630964) (lf 12416630964)) (lf 16980386013) (lf 3326211)) (node (node (lf 1543675913) (lf 140754334023716) (lf 1543675913) (lf 1543675913)) (node (lf 12953575609) (lf 8560181070686570725444) (lf 12953575609) (lf 12953575609)) (lf 16443547813) (lf 3211625)) (node (node (lf 860199) (lf 1062977065811017832) (lf 860199) (lf 860199)) (lf 128107668906121) (lf 9298240007368016167084) (lf 105564793733166)) (node (node (lf 11289920813158069854226) (lf 8707908112678497615880) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 16443285653) (lf 2023543) (lf 138549069316126))))) (node (node (node (node (node (lf 90117) (lf 9297969755648862617644) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 7305649320498383061004) (lf 16308953267) (lf 16308953267)) (lf 1098999269451923604) (lf 113039213249465437307715638)) (node (node (lf 112710479093899) (lf 738675560435449868) (lf 112710479093899) (lf 112710479093899)) (node (lf 94905178124558540946620442) (lf 7969741127546529169444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16980353229) (lf 3383707)) (node (node (lf 5973155863) (lf 891803996086911014) (lf 5973155863) (lf 5973155863)) (node (lf 1613893) (lf 140750642348100) (lf 1613893) (lf 1613893)) (lf 7986815079) (lf 3211631)) (node (node (lf 303113) (lf 1108015261108060268) (lf 303113) (lf 303113)) (lf 1044953874296258696) (lf 1957999) (lf 138550143057966))) (node (node (node (lf 9463472261) (lf 105565330604086) (lf 9463472261) (lf 9463472261)) (node (lf 6936804533563976614036) (lf 9076861010750892507148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804116164759) (lf 2089211)) (node (node (lf 10671480971) (lf 1130531059349127182) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150015983770) (lf 1107975676206120996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2089183) (lf 3326247)) (node (node (lf 10537312397) (lf 1044936279022436408) (lf 10537312397) (lf 10537312397)) (node (lf 1468220762355195910) (lf 1153049061244076102) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 15503777959) (lf 3539325)) (node (node (lf 1417261) (lf 7969669054559328321544) (lf 1417261) (lf 1417261)) (lf 112713566560397) (lf 17114718439) (lf 131954281152576))) (node (node (node (lf 4764917767) (lf 698134917183275016) (lf 4764917767) (lf 4764917767)) (node (lf 135802505339063) (lf 1153003977911222292) (lf 135802505339063) (lf 135802505339063)) (lf 123159866687688) (lf 141304358953199)) (node (node (lf 3557007381) (lf 738675561106538518) (lf 3557007381) (lf 3557007381)) (node (lf 12685058205) (lf 8707908129171172032550) (lf 12685058205) (lf 12685058205)) (lf 843877) (lf 3260741)) (node (node (lf 123158188507292) (lf 1107993270875504708) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259987013) (lf 9076861052532334362712) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 138548935098396)) (node (node (lf 1433647) (lf 1153012773199069192) (lf 1433647) (lf 1433647)) (lf 130855441318030) (lf 141303419363565) (lf 131955757547606))) (node (node (node (lf 109960357789828) (lf 85221278613512) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 1153022669743390742) (lf 1515577) (lf 1515577)) (lf 2056395) (lf 1157564759124345056)) (node (node (lf 118208171532435) (lf 90170356006948) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 1044936275599687736) (lf 12953575599) (lf 12953575599)) (lf 7852630117) (lf 3375457)) (node (node (lf 100067236438150) (lf 138004279394384) (lf 100067236438150) (lf 100067236438150)) (lf 57729796874249) (lf 139104396091621) (lf 100067101294636)) (node (node (lf 4362461229) (lf 8560181037701221892104) (lf 4362461229) (lf 4362461229)) (lf 16309182611) (lf 2007157) (lf 7527172387765978988572)))) (node (node (node (node (lf 1204357) (lf 112161729380396) (lf 1204357) (lf 1204357)) (node (lf 93089501971846011145191444) (lf 828739302619283468) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 48934106488855) (lf 140204310323415)) (node (node (lf 112711552835717) (lf 882790748511567884) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548443) (lf 828752496758816804) (lf 1548443) (lf 1548443)) (lf 8523620447) (lf 3244303)) (node (node (lf 5973155849) (lf 972868789379727398) (lf 5973155849) (lf 5973155849)) (node (lf 1459221259950268420) (lf 1153040265016705092) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7449927751) (lf 3309941)) (node (node (lf 7046733833) (lf 7969624018563054534664) (lf 7046733833) (lf 7046733833)) (lf 15772262603) (lf 13503521126143666995246) (lf 131953475846196))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 738668409583337486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798002144061571222) (lf 14020088513050675216444)) (node (node (lf 11745222791) (lf 747682760227078164) (lf 11745222791) (lf 11745222791)) (node (lf 4362575901) (lf 8707908128071660404772) (lf 4362575901) (lf 4362575901)) (lf 12986944728738600517712) (lf 3424567)) (node (node (lf 10551960965571011592206) (lf 140749837656120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430052551) (lf 1062968266563715152) (lf 14430052551) (lf 14430052551)) (lf 132506789404873) (lf 3441023)) (node (node (lf 59926403915789) (lf 6789140484234552836104) (lf 59926403915789) (lf 59926403915789)) (lf 1062970472097464516) (lf 9372026984762366017710) (lf 112163608428616))) (node (node (node (lf 11208302727) (lf 698140414741495816) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 8781478922788425629716) (lf 100617327796375) (lf 100617327796375)) (lf 1827037) (lf 9445881521099197104318)) (node (node (lf 99516339626117) (lf 1044920335768289302) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 7305793459875714990136) (lf 16980091037) (lf 16980091037)) (lf 1594336947366314084) (lf 3227975)) (node (node (lf 99517413499013) (lf 972886381565771846) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 9076897092324469669996) (lf 44535120453641) (lf 44535120453641)) (lf 68727060930637) (lf 98966650126366)) (node (node (lf 61026049777679) (lf 7969822176946659196936) (lf 61026049777679) (lf 61026049777679)) (lf 53331750395977) (lf 132507124990184) (lf 138553498501216))) (node (node (node (lf 1138699) (lf 1044920334828765192) (lf 1138699) (lf 1138699)) (node (lf 4362543157) (lf 7969885235038023893014) (lf 4362543157) (lf 4362543157)) (lf 8389402717) (lf 1157563658807279808)) (node (node (lf 118209782210711) (lf 1044925283906158628) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 8781623057767711047736) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 138005084799056) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 110514274869385) (lf 139104396091565) (lf 117659287601196)) (node (node (lf 7583834159) (lf 1044909887320621064) (lf 7583834159) (lf 7583834159)) (lf 14161584277) (lf 16980549875) (lf 94568603549726)))) (node (node (node (node (lf 80273610948740) (lf 9372080991117006307372) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517816152213) (lf 7969885229540465754124) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038939215052822) (lf 1144050111280365782)) (node (node (lf 918828891447050372) (lf 1044920335097200652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 882795692287361060) (lf 1564827) (lf 1564827)) (lf 8523603999) (lf 3490077)) (node (node (lf 253979) (lf 1062940781927301158) (lf 253979) (lf 253979)) (node (lf 15369576645) (lf 1044943972181082182) (lf 15369576645) (lf 15369576645)) (lf 16577798375) (lf 3309943)) (node (node (lf 7046897673) (lf 666607517010395144) (lf 7046897673) (lf 7046897673)) (lf 1679437) (lf 16175194343) (lf 105565330604086))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 9076689875064563744782) (lf 65424633159703) (lf 65424633159703)) (lf 1777753) (lf 9445872513900345131196)) (node (node (lf 3422724115) (lf 85222083919892) (lf 3422724115) (lf 3422724115)) (node (lf 4094009373) (lf 828753596270444582) (lf 4094009373) (lf 4094009373)) (lf 1585320401457315920) (lf 3375425)) (node (node (lf 12819095695) (lf 138001863278660) (lf 12819095695) (lf 12819095695)) (node (lf 118210990497927) (lf 1071984262045827152) (lf 118210990497927) (lf 118210990497927)) (lf 1080992019110461640) (lf 94568469331996)) (node (node (lf 130304812884133) (lf 8707601867903835865096) (lf 130304812884133) (lf 130304812884133)) (lf 1062970472097415308) (lf 7584211053) (lf 138551887888456))) (node (node (node (lf 13355835527) (lf 747682759421771784) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322663) (lf 1153040261795479572) (lf 135802505322663) (lf 135802505322663)) (lf 1810587) (lf 141304359002305)) (node (node (lf 810733704834072708) (lf 140747891458070) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523358271) (lf 8707746009480191049784) (lf 8523358271) (lf 8523358271)) (lf 1925351) (lf 3178833)) (node (node (lf 125356406571173) (lf 1130533262130511942) (lf 125356406571173) (lf 125356406571173)) (lf 48933703852101) (lf 68726792233005) (lf 112160789856286)) (node (node (lf 131403384938639) (lf 7305793433487435923464) (lf 131403384938639) (lf 131403384938639)) (lf 1513271052884082760) (lf 7986913395) (lf 2064508))) (node (node (node (lf 13624254603) (lf 1071941932593037320) (lf 13624254603) (lf 13624254603)) (node (lf 106115288719541) (lf 1107967979624726550) (lf 106115288719541) (lf 106115288719541)) (lf 8389369885) (lf 3227907)) (node (node (lf 963870386419851410) (lf 1071946881670430756) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 9076861034940148318264) (lf 17114325151) (lf 17114325151)) (lf 15906676933) (lf 3228003)) (node (node (lf 7046750245) (lf 1044953871208480856) (lf 7046750245) (lf 7046750245)) (lf 128107668906181) (lf 130307497500845) (lf 138550008840236)) (node (node (lf 925761) (lf 8707836055084459556872) (lf 925761) (lf 925761)) (lf 16443449493) (lf 16980549813) (lf 117658348077086)))) (node (node (node (node (lf 1409392645) (lf 100067638165556) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 140746884251660) (lf 101716973625493) (lf 101716973625493)) (lf 119311441649815) (lf 1144050110474928310)) (node (node (lf 9961448981879698046982) (lf 1071941932861472780) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056371) (lf 1044925280483409956) (lf 2056371) (lf 2056371)) (lf 15101321375) (lf 3440927)) (node (node (lf 1269899) (lf 1130511270958104632) (lf 1269899) (lf 1269899)) (node (lf 13758931077) (lf 8560262136579375169606) (lf 13758931077) (lf 13758931077)) (lf 16040911047) (lf 3375485)) (node (node (lf 15772000427) (lf 6789077433839769534472) (lf 15772000427) (lf 15772000427)) (lf 59928820162573) (lf 16175194287) (lf 138550679928886))) (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 1153052356020912142) (lf 101717107957927) (lf 101717107957927)) (lf 15101272279) (lf 2089087)) (node (node (lf 14161207443) (lf 1130531059751780372) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 140748629082150) (lf 12953559213) (lf 12953559213)) (lf 141302345474265) (lf 3547567)) (node (node (lf 15101075615) (lf 1062957274601717828) (lf 15101075615) (lf 15101075615)) (node (lf 1035945575462789254) (lf 140753326932048) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449976939) (lf 109961632350236)) (node (node (lf 1062944631225090188) (lf 747672310303211528) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14966907023) (lf 7584194665) (lf 131955086458956))) (node (node (node (lf 1122313) (lf 882790748243132424) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 828744800177422358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826971) (lf 141304224686305)) (node (node (lf 5838725143) (lf 828752501791981604) (lf 5838725143) (lf 5838725143)) (node (lf 4228243487) (lf 8560181064089500958776) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 3424599)) (node (node (lf 10847144912193109417990) (lf 140754334302278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 48933166948361) (lf 132507057873069) (lf 138549069316126)) (node (node (lf 1071961176664260750) (lf 8707745983091911983112) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990867) (lf 16577880275) (lf 9297870667660967264284))) (node (node (node (lf 1155085) (lf 140754333794312) (lf 1155085) (lf 1155085)) (node (lf 12886417590) (lf 9076861016248450646038) (lf 12886417590) (lf 12886417590)) (lf 15101304989) (lf 3416479)) (node (node (lf 3825393685) (lf 828753601303609382) (lf 3825393685) (lf 3825393685)) (node (lf 17248559295) (lf 1153030369411907652) (lf 17248559295) (lf 17248559295)) (lf 15369543845) (lf 3309929)) (node (node (lf 3825524745) (lf 1130533264412213352) (lf 3825524745) (lf 3825524745)) (lf 1044953874296258756) (lf 8855504637150434525356) (lf 112161863598126)) (node (node (lf 12282405043) (lf 1153049057083326472) (lf 12282405043) (lf 12282405043)) (lf 1098999269854691524) (lf 69826975260759) (lf 139648580960286))))) (node (node (node (node (node (lf 1161938600137375748) (lf 100067101294636) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16308920467) (lf 738667310071709708) (lf 16308920467) (lf 16308920467)) (lf 1098999269854576788) (lf 140204310421719)) (node (node (lf 112711552835723) (lf 1130493675819008012) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564861) (lf 8560036937906308562980) (lf 1564861) (lf 1564861)) (lf 14832738461) (lf 3244301)) (node (node (lf 3825377289) (lf 1130512369261789222) (lf 3825377289) (lf 3825377289)) (node (lf 1459221259950293061) (lf 8560262135479863541828) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7047274567) (lf 3244399)) (node (node (lf 860197) (lf 1130538762238869612) (lf 860197) (lf 860197)) (lf 1044953874296242312) (lf 69826572574767) (lf 139649654702126))) (node (node (node (lf 10000343173) (lf 9298023804341949300790) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759972) (lf 7305586271203111387150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116066455) (lf 2056435)) (node (node (lf 11745222795) (lf 1062934733740933134) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 140748494864420) (lf 1548349) (lf 1548349)) (lf 1826975) (lf 3277107)) (node (node (lf 14832345229) (lf 1130531062167699512) (lf 14832345229) (lf 14832345229)) (node (lf 1468229558448218118) (lf 9076861042636729712710) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1908841) (lf 3359103)) (node (node (lf 3020201997) (lf 8559964864919107715080) (lf 3020201997) (lf 3020201997)) (lf 130306960629957) (lf 140203773452463) (lf 1572928))) (node (node (node (lf 4765048839) (lf 1130480481410842632) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 738671708118220820) (lf 101717107859607) (lf 101717107859607)) (lf 778333) (lf 141304358953183)) (node (node (lf 99516339626131) (lf 882790749182656534) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 1153049059096592422) (lf 16980091061) (lf 16980091061)) (lf 942181) (lf 3293509)) (node (node (lf 15033958558) (lf 140750642962500) (lf 15033958558) (lf 15033958558)) (node (lf 40136939708425) (lf 8781713156148537688168) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 139648446742556)) (node (node (lf 3154436111) (lf 7231952413996934955016) (lf 3154436111) (lf 3154436111)) (lf 130856783528078) (lf 141303419363561) (lf 1753174))) (node (node (node (lf 109960357789828) (lf 137997836746760) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825655861) (lf 882787995705966614) (lf 3825655861) (lf 3825655861)) (lf 1663131) (lf 1157564759124345024)) (node (node (lf 118209782145171) (lf 137999715794980) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 1062950674377605176) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 3408225)) (node (node (lf 126456052433063) (lf 129752774836304) (lf 126456052433063) (lf 126456052433063)) (lf 57730333745161) (lf 132507057823949) (lf 105564659515436)) (node (node (lf 7583686701) (lf 8707754990291166740488) (lf 7583686701) (lf 7583686701)) (lf 14564352197) (lf 1675407238955417652) (lf 8855401011470265925660)))) (node (node (node (node (lf 1138823) (lf 131952938975276) (lf 1138823) (lf 1138823)) (node (lf 101716973740197) (lf 7969822179145682452492) (lf 101716973740197) (lf 101716973740197)) (lf 65426915254295) (lf 140204310323383)) (node (node (lf 112711552966797) (lf 85221547048972) (lf 112711552966797) (lf 112711552966797)) (node (lf 2056381) (lf 8560118002699601379364) (lf 2056381) (lf 2056381)) (lf 6510338079) (lf 3424537)) (node (node (lf 1261056277933637652) (lf 1130522264866586662) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 13758963909) (lf 9076861041537218084932) (lf 13758963909) (lf 13758963909)) (lf 7986798663) (lf 3162487)) (node (node (lf 466953) (lf 8707493781512778776584) (lf 466953) (lf 466953)) (lf 13758980235) (lf 16175194347) (lf 1474612))) (node (node (node (lf 11074117765) (lf 112163071557696) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424645268) (lf 7969741115451901263886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076770979996205891734) (lf 14020088513050138345532)) (node (node (lf 11745353871) (lf 1130494775867523092) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 8781695104366632828964) (lf 8389140541) (lf 8389140541)) (lf 12986944728738600517712) (lf 3359035)) (node (node (lf 10551960982613777399830) (lf 140754334187576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 1108004263508508752) (lf 15503794375) (lf 15503794375)) (lf 132506789388489) (lf 3506559)) (node (node (lf 95119232770189) (lf 738665111048454152) (lf 95119232770189) (lf 95119232770189)) (lf 990904631520952460) (lf 1974385) (lf 117661166649416))) (node (node (node (lf 13355786375) (lf 1130485978969063432) (lf 13355786375) (lf 13355786375)) (node (lf 135801968418983) (lf 1153022669609173012) (lf 135801968418983) (lf 135801968418983)) (lf 1810643) (lf 9408965512754617893054)) (node (node (lf 10537312389) (lf 1130531059885998102) (lf 10537312389) (lf 10537312389)) (node (lf 4362592311) (lf 882806687403638840) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3293511)) (node (node (lf 125906229502117) (lf 1130522267014070342) (lf 125906229502117) (lf 125906229502117)) (lf 57730333745223) (lf 68727060930605) (lf 100066161770526)) (node (node (lf 96218744414351) (lf 8560117987306438590472) (lf 96218744414351) (lf 96218744414351)) (lf 62127843418185) (lf 140753663541484) (lf 1966192))) (node (node (node (lf 1006739467) (lf 1130531058946473992) (lf 1006739467) (lf 1006739467)) (node (lf 4362543157) (lf 8560181045397803286550) (lf 4362543157) (lf 4362543157)) (lf 6510321693) (lf 3162371)) (node (node (lf 118209782145159) (lf 1130531060825522212) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 9076770962947600744504) (lf 17114325175) (lf 17114325175)) (lf 15638241477) (lf 3539297)) (node (node (lf 319525) (lf 138005219033168) (lf 319525) (lf 319525)) (lf 128107668906183) (lf 132507057627309) (lf 123156845821996)) (node (node (lf 532525) (lf 1062924286098538504) (lf 532525) (lf 532525)) (lf 16443482329) (lf 16443662517) (lf 7379517371482252951582)))) (node (node (node (node (lf 1089541) (lf 100067235512366) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 8707754992490189996044) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748167) (lf 1144050111280365750)) (node (node (lf 918828892453707914) (lf 1130531059214909452) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2056383) (lf 891802891542118436) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 3522845)) (node (node (lf 1286299) (lf 1130534359494672422) (lf 1286299) (lf 1286299)) (node (lf 13490495621) (lf 1062958370958999622) (lf 13490495621) (lf 13490495621)) (lf 15638257863) (lf 3449251)) (node (node (lf 3154485291) (lf 7969660047360073564168) (lf 3154485291) (lf 3154485291)) (lf 59928551710733) (lf 132507192058031) (lf 112162400469046))) (node (node (node (lf 13221798021) (lf 8855355999663247949896) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 8781623034677966864398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288983) (lf 9445872513900345000124)) (node (node (lf 10134659219) (lf 137998642053140) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 8560118003799113007142) (lf 8389107757) (lf 8389107757)) (lf 1585320401323098192) (lf 3408193)) (node (node (lf 8191210140077751713934) (lf 972885282054144068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503909063) (lf 140753058463824) (lf 15503909063) (lf 15503909063)) (lf 128108541542600) (lf 95667980976156)) (node (node (lf 130303739076749) (lf 1153011673687425032) (lf 130303739076749) (lf 130303739076749)) (lf 16040681671) (lf 7584211049) (lf 139651399532616))) (node (node (node (lf 11208417415) (lf 1130494775062216712) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 9076861015148939018260) (lf 135801968320663) (lf 135801968320663)) (lf 1827027) (lf 141304358904033)) (node (node (lf 1237015) (lf 140754333909014) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1153029269094957112) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3211601)) (node (node (lf 125355869642884) (lf 1130534361642156102) (lf 125355869642884) (lf 125355869642884)) (lf 57729796874309) (lf 110016382146554406048989228) (lf 117658348077086)) (node (node (lf 855780147877691534) (lf 882780299124572168) (lf 855780147877691534) (lf 855780147877691534)) (lf 1513271053890756680) (lf 16577896691) (lf 2080894))) (node (node (node (lf 11476787339) (lf 1107970729612066824) (lf 11476787339) (lf 11476787339)) (node (lf 105565532897460) (lf 8560262110191096102934) (lf 105565532897460) (lf 105565532897460)) (lf 1843421) (lf 3293443)) (node (node (lf 963870385950048390) (lf 1130538757407031332) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 891820483728162884) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3260771)) (node (node (lf 466983) (lf 1071975468972752984) (lf 466983) (lf 466983)) (lf 119310502109321) (lf 139104127393965) (lf 139649520484396)) (node (node (lf 1466419) (lf 8781623031379431981064) (lf 1466419) (lf 1466419)) (lf 16443482309) (lf 16443547829) (lf 131951999451166)))) (node (node (node (node (lf 2483134469) (lf 105565196386356) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025317) (lf 8560262104693537964044) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415255) (lf 1024123)) (node (node (lf 1215997189164187654) (lf 140747891376140) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1400987) (lf 1062939679261327396) (lf 1400987) (lf 1400987)) (lf 1827031) (lf 3490079)) (node (node (lf 1286173) (lf 1130512370469748792) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 8707836089169320017990) (lf 15369543813) (lf 15369543813)) (lf 16040911015) (lf 3391869)) (node (node (lf 11745452171) (lf 7231799291609604079624) (lf 11745452171) (lf 11745452171)) (lf 59928551661581) (lf 17114718443) (lf 139650191573046))) (node (node (node (lf 1543626759) (lf 138554572243056) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669491) (lf 6789077440436839301140) (lf 135802102669491) (lf 135802102669491)) (lf 14564384969) (lf 14093884496544902398014)) (node (node (lf 14161436819) (lf 1071941933398343700) (lf 14161436819) (lf 14161436819)) (node (lf 12953559197) (lf 8560262118987189125158) (lf 12953559197) (lf 12953559197)) (lf 17248821469) (lf 3178821)) (node (node (lf 15101075613) (lf 1130533261996294212) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 8707908156658962727000) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 123155772080156)) (node (node (lf 1062952877763674252) (lf 7969741112153366380552) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16040648847) (lf 7584194641) (lf 1671244))) (node (node (node (lf 73735) (lf 1130511267736879112) (lf 73735) (lf 73735)) (node (lf 9076626847213796245654) (lf 7969822184643240591382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728715) (lf 141304224686273)) (node (node (lf 5838921751) (lf 1130504672546062372) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 9076689898154307928120) (lf 8523341871) (lf 8523341871)) (lf 7315726437) (lf 3490135)) (node (node (lf 100617059360903) (lf 118757658394704) (lf 100617059360903) (lf 100617059360903)) (lf 57729259970569) (lf 139104127639757) (lf 139648580960286)) (node (node (lf 1071961176664227982) (lf 1153029265873731592) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1728659) (lf 16577880243) (lf 7379472334386467536924))) (node (node (node (lf 42334217805837) (lf 1130481581190922252) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886417588) (lf 1153056754604359702) (lf 12886417588) (lf 12886417588)) (lf 1810637) (lf 3449251)) (node (node (lf 5972877333) (lf 1130504672680280102) (lf 5972877333) (lf 5972877333)) (node (lf 17248559293) (lf 972885277557784644) (lf 17248559293) (lf 17248559293)) (lf 9003074085041038983332) (lf 3195245)) (node (node (lf 7046897703) (lf 1071984265065775208) (lf 7046897703) (lf 7046897703)) (lf 972888033719779464) (lf 9298240007368015970476) (lf 117659421818926)) (node (node (lf 12148170899) (lf 9076861008551869251592) (lf 12148170899) (lf 12148170899)) (lf 990910679371776148) (lf 69826975162455) (lf 95669054717996))))) (node (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 1089971177462849682) (lf 7969732107153134878732) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1761367) (lf 140204310421687)) (node (node (lf 95118293049477) (lf 747682759690207244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548467) (lf 8707610890496253411364) (lf 1548467) (lf 1548467)) (lf 16980353181) (lf 3162383)) (node (node (lf 5972860937) (lf 91269867634726) (lf 5972860937) (lf 5972860937)) (node (lf 11953940561512800755716) (lf 8707836088069808390212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7047274535) (lf 3285391)) (node (node (lf 3825508361) (lf 7231754255613330292744) (lf 3825508361) (lf 3825508361)) (lf 1663051) (lf 69826438324271) (lf 105565196386356))) (node (node (node (lf 11074084997) (lf 7896107283534492270646) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759956) (lf 7969669057857863204878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076798002144061571270) (lf 2056427)) (node (node (lf 96217938911367) (lf 738675560972320788) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575925) (lf 8560262117887677497380) (lf 4362575925) (lf 4362575925)) (lf 17114587295) (lf 3391797)) (node (node (lf 8117414155484147122316) (lf 1062950677531951160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504451858438) (lf 1153051260267364422) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7584161865) (lf 3383707)) (node (node (lf 7315234853) (lf 1153003977105915912) (lf 7315234853) (lf 7315234853)) (lf 121509793800333) (lf 16040911023) (lf 138551351017536))) (node (node (node (lf 9597689991) (lf 698136016694919176) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 7305739396888977145876) (lf 135802102669479) (lf 135802102669479)) (lf 761939) (lf 9445881521099734106302)) (node (node (lf 10537312403) (lf 85222218137622) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 9076861025044543668262) (lf 12684992669) (lf 12684992669)) (lf 876647) (lf 3162439)) (node (node (lf 15033958556) (lf 108862053679174) (lf 15033958556) (lf 15033958556)) (node (lf 48933703852103) (lf 9076861061328427384936) (lf 48933703852103) (lf 48933703852103)) (lf 9224444023324234301610) (lf 94568603549726)) (node (node (lf 7449468967) (lf 7305739390291907379208) (lf 7449468967) (lf 7449468967)) (lf 130856783495310) (lf 141303419347177) (lf 131956428636256))) (node (node (node (lf 13422895238) (lf 972862740790706184) (lf 13422895238) (lf 13422895238)) (node (lf 4362543159) (lf 8560172038198548529174) (lf 4362543159) (lf 4362543159)) (lf 9224371956932425629850) (lf 1157564759124213952)) (node (node (lf 100615985488007) (lf 972867689868099620) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114341567) (lf 140749837041720) (lf 17114341567) (lf 17114341567)) (lf 7852564549) (lf 3440993)) (node (node (lf 126455515504774) (lf 138004547862608) (lf 126455515504774) (lf 126455515504774)) (lf 119310502125765) (lf 132507057823917) (lf 109962706092076)) (node (node (lf 532527) (lf 1153030365385375752) (lf 532527) (lf 532527)) (lf 16443449555) (lf 1675403390463279156) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (node (lf 101716973740181) (lf 8707691942095406694412) (lf 101716973740181) (lf 101716973740181)) (lf 65426780905495) (lf 140204310192311)) (node (node (lf 774704907278172292) (lf 137998105182220) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564851) (lf 8707691955289546227748) (lf 1564851) (lf 1564851)) (lf 8523604055) (lf 3375389)) (node (node (lf 1261056277933637640) (lf 1044926383417786406) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 125907840344261) (lf 1153051260133146692) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3228023)) (node (node (lf 860217) (lf 5534689829625983565832) (lf 860217) (lf 860217)) (lf 1925323) (lf 132507192090799) (lf 138550545711156))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1153012773601722382) (lf 1499191) (lf 1499191)) (lf 9076798002144061472918) (lf 114852565098911132447113276)) (node (node (lf 783713206178758790) (lf 828747553519894548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074909) (lf 1153049058962374692) (lf 4094074909) (lf 4094074909)) (lf 1585320401457348696) (lf 3522875)) (node (node (lf 10551960982613777399822) (lf 1130512371275055172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 140751984590928) (lf 13490512007) (lf 13490512007)) (lf 1080992019110461640) (lf 3539327)) (node (node (lf 130303739125925) (lf 7969732104954111623176) (lf 130303739125925) (lf 130303739125925)) (lf 1062970472097464460) (lf 62129856946281) (lf 131954818023496))) (node (node (node (lf 10134610055) (lf 738675560167014408) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418967) (lf 972858889278717972) (lf 135801968418967) (lf 135801968418967)) (lf 1810635) (lf 141304359002353)) (node (node (lf 12147990677) (lf 1071941933532561430) (lf 12147990677) (lf 12147990677)) (node (lf 4362592303) (lf 7969876246530466807864) (lf 4362592303) (lf 4362592303)) (lf 1925349) (lf 3342663)) (node (node (lf 125905692565637) (lf 1044943975603830854) (lf 125905692565637) (lf 125905692565637)) (lf 48933166964745) (lf 62129722466349) (lf 105563719991326)) (node (node (lf 131403384971431) (lf 8781478916191355863048) (lf 131403384971431) (lf 131403384971431)) (lf 62128917192781) (lf 140753663541480) (lf 138554572243056))) (node (node (node (lf 9597722763) (lf 1062934733338279944) (lf 9597722763) (lf 9597722763)) (node (lf 466997) (lf 972859988790345750) (lf 466997) (lf 466997)) (lf 8389369933) (lf 3187075)) (node (node (lf 819742003734659206) (lf 1062939682415673380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 1153040264211398712) (lf 12819226783) (lf 12819226783)) (lf 15638241445) (lf 3162467)) (node (node (lf 3825524773) (lf 17181139024) (lf 3825524773) (lf 3825524773)) (lf 119310502125705) (lf 139104127590605) (lf 131952938975276)) (node (node (lf 925741) (lf 140746615816200) (lf 925741) (lf 925741)) (lf 16443449541) (lf 16980549861) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 7527172397661583638574) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573461) (lf 972854491232206860) (lf 134702322573461) (lf 134702322573461)) (lf 122610110881991) (lf 1144050111280234678)) (node (node (lf 918828892453707908) (lf 1062934733606715404) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466539) (lf 8707755005684329529380) (lf 1466539) (lf 1466539)) (lf 1843423) (lf 3359007)) (node (node (lf 1302683) (lf 140754334040102) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 1107994367903793222) (lf 125907571875973) (lf 125907571875973)) (lf 15638257831) (lf 3187075)) (node (node (lf 11745468587) (lf 8781316786604770230280) (lf 11745468587) (lf 11745468587)) (lf 59928820162629) (lf 17114734831) (lf 131953610063926))) (node (node (node (lf 7231862348606289805445) (lf 117661166649416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93696104703966975552176150) (lf 9076770939857856561166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5973401673) (lf 9445872513899808129212)) (node (node (lf 12013707411) (lf 972862741596012564) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 1153022670817132582) (lf 8389107741) (lf 8389107741)) (lf 15101321433) (lf 3506497)) (node (node (lf 12953313437) (lf 1044942876092203076) (lf 12953313437) (lf 12953313437)) (node (lf 14430036103) (lf 1071986461069115472) (lf 14430036103) (lf 14430036103)) (lf 131957033582792) (lf 98966515908636)) (node (node (lf 846771849111306380) (lf 6789149491433807593480) (lf 846771849111306380) (lf 846771849111306380)) (lf 13624729743) (lf 7584211025) (lf 117661435084876))) (node (node (node (lf 13355901063) (lf 828747552714588168) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 738672807629848598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827019) (lf 141304358904001)) (node (node (lf 2080563219) (lf 747687708499165220) (lf 2080563219) (lf 2080563219)) (node (lf 4228309023) (lf 891813886658396216) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3244369)) (node (node (lf 125356406513796) (lf 1130537660177088582) (lf 125356406513796) (lf 125356406513796)) (lf 44535120437257) (lf 139104396091627) (lf 131951999451166)) (node (node (lf 1071961176664260774) (lf 7969876220142187741192) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728595) (lf 16443662547) (lf 139654889193596))) (node (node (node (lf 13624270987) (lf 1130538755527983112) (lf 13624270987) (lf 13624270987)) (node (lf 105565532897460) (lf 1153040261929697302) (lf 105565532897460) (lf 105565532897460)) (lf 15101305037) (lf 3318163)) (node (node (lf 963870386419851398) (lf 140748495478820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702584) (lf 7969885260326791331908) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 3178857)) (node (node (lf 319497) (lf 140751985139800) (lf 319497) (lf 319497)) (lf 128106595131529) (lf 9298240007368016167116) (lf 100067235512366)) (node (node (lf 3691421747) (lf 1153040260990173192) (lf 3691421747) (lf 3691421747)) (lf 14832672917) (lf 1135041812513980596) (lf 9372026940224896368670)))) (node (node (node (node (lf 4630618117) (lf 7527172400960118521908) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025301) (lf 8707836057283482812428) (lf 134702591025301) (lf 134702591025301)) (lf 135804116164807) (lf 1040507)) (node (node (lf 1215997190170861574) (lf 828747553117241358) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056363) (lf 1071946878650286116) (lf 2056363) (lf 2056363)) (lf 17114587351) (lf 3227943)) (node (node (lf 10478164998020038606868) (lf 138001057972280) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026932878649892996) (lf 1153040265150922822) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781959) (lf 3416479)) (node (node (lf 15772016811) (lf 7305586267904576503816) (lf 15772016811) (lf 15772016811)) (lf 100344827939109294114947084) (lf 140203773485231) (lf 112163071557696))) (node (node (node (lf 4764852231) (lf 139654083887216) (lf 4764852231) (lf 4764852231)) (node (lf 105015777091751) (lf 675621313334919188) (lf 105015777091751) (lf 105015777091751)) (lf 123709622509769) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 140747891441684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 8781623047872106397734) (lf 16980123837) (lf 16980123837)) (lf 17248821465) (lf 3195205)) (node (node (lf 12886196380) (lf 1071964473856475204) (lf 12886196380) (lf 12886196380)) (node (lf 44535120453701) (lf 9076843038133824847960) (lf 44535120453701) (lf 44535120453701)) (lf 15906726091) (lf 131951865233436)) (node (node (lf 8707709974640019669132) (lf 8560036922513145774088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130856783528134) (lf 7584161873) (lf 138552156323916))) (node (node (node (lf 598025) (lf 891797947497889800) (lf 598025) (lf 598025)) (node (lf 9076653869361651826838) (lf 8560117995003019984918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056403) (lf 141304224555201)) (node (node (lf 47832447049751) (lf 882795697320525860) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1153030368606601272) (lf 8523341855) (lf 8523341855)) (lf 7852597349) (lf 3359067)) (node (node (lf 127005875364007) (lf 138003205521488) (lf 127005875364007) (lf 127005875364007)) (lf 57730333810761) (lf 139104127639725) (lf 95669054717996)) (node (node (lf 8781505959233624260750) (lf 891787498379329544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 16309182643) (lf 94568469331996))) (node (node (node (lf 9887797121270128132100) (lf 698139315498287116) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516157) (lf 6789149506826970382372) (lf 516157) (lf 516157)) (lf 2072797) (lf 3514795)) (node (node (lf 3825393673) (lf 882796796832153638) (lf 3825393673) (lf 3825393673)) (node (lf 17248559289) (lf 1044942872669454404) (lf 17248559289) (lf 17248559289)) (lf 1892455) (lf 3244397)) (node (node (lf 7046750217) (lf 1130534363923857512) (lf 7046750217) (lf 7046750217)) (lf 1044945627757707400) (lf 9298226494919463764140) (lf 131953073193006)) (node (node (lf 16308936883) (lf 1153051256106614792) (lf 16308936883) (lf 16308936883)) (lf 1098999269854691476) (lf 69826975031351) (lf 7379508371979579588652))))))
set_option maxRecDepth 524288 in
private def p21896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc54c8a9300c2002c00a80230cf2281419386c90d9a1b2c38c86e10e221afc389868b18720c2455084c509ca2a741298c27025204c4515806d038a026a129c22f04922a8c301863b154a0bfc2e38252985f019c1bc8a990d1303f464346758cea1b2a33cc407081230ec07a46758e221a2c04d46718a1e011403681c5185e19e433a86710d621b8438c86cf0d421a24193815b01be026a644ca8b00ce0de454c8109190f2914642c02500c1320e28985309903117422b842698ff14c426c819f0b1e076a5fdc6bf0e3201145fd4c7d8046018263dc02300c531266248a9e98f3145c63bc37718a50e9e01783a698b30fc41f98c59152531d6124827a98e703fc0858a5718522a62638c53b0aa919fe29d867e98df048c0484c6d824604fa614c51506da30a2635c3dd08cd0e9e1d4831e87470e9c1d1846698bb13b462e4c69893a119a5e1c51306da2f0a620cc4115153186285832498af048c01580908e072a6c3818c6509b6145c2988535031a2a2c5e28a5718c22a4c2728c57153931861b98c6298b3139c55045d98bb20a8a129c6310cc90936126825305451c0e54d870318b2311e28b8c648cef19dc362470d8e2e1c32381cc6518c21c0c54c85150216311a633c51506d2314a381cc610a2a2a741b6833b0a6e30c420c8aa11546174c381816718c91c0e2d681c30b362a7c29d85090b161c0c378c7190de2132a630ca95031a2a2c6308c6582ee2a025fdc6c917f5318601d8517178a05a452b82471546143436487190d7e3184631c1011531318600b80f91896291262fc4e90a6131761b4852e98b7091c0b44c5989d214c462bc5c7154931565498c5389da14d2623cc47151531463488698989f067c1514c4d8a2e2f12625c3f106122a4a00bc019002e29141f88a92989317145524c47978a040452b4c4587b210c2621c4bf0885310607f8a56987f135c2d54c3d97d21bda61dc249154530e62738308885f042c54c442d885a11542174c378baa13dc26c4c358056048c602450d8a1a103c1934c338a3e097e026833a84bb0974147825e986313ac29a4c2f807a01b40024c2d804e0134032469f8d3e30ae388868a9853106c19d4c278016001c0774c25800e03c2116c37900cd08a611682870451308e089861f09160b7c31e8b530259308624e832b084d2e0602c8b8097170bc45c54803855a0a9c154880281ef008c030800d012503ce07b800f01e509ae1358c1c983f00b40a84c1d84e2207260dc3890781160605a80d28afb1604267857c98330f1c1df8077015d1b1e3638bfa982f0fac2334c1580de023a609c2e904ad304605a80f0981f133426785aa981b033c1134c0b80de02ba604c06f0125186e31186210ccd185e30b84d50c3505ae290816a8e570b8c5c846af85061aec3574715846a1aae39587150d55301e1f18481018e0ffa602c06f0121300e08d8115012130061ed85e097ff06640094bfd8c8616aa5fdc50f06491c26383870897f307ec1514bf78a3a13625fac49707812fce28e804b02cd2fc65f486d297df0d8c1a4886097db065c0ea4beb89b218942ed84668e3b1444298467b8e3a19ec37284ae97d31c5c3634be78092018a314c61d0c51175e31285d697cb13841aa830697c70fa423345d78bae119a5f0c19700ea02ba5efc5f30c69025e25382f30c95025604a8009012d2f7623e830d07592f6e311849f0c1e19225ecc11305ae03640964bd78bde17ac26c4bd5856a154c31646b78dd21bac35b4bd385ce192a33ec4110cfa1a6a31bc4830c6d2f4631086350c6e175427884d8979f009c27c8069843a055a033c069000e019a5e6c4b10c7e2f2e39286e28d1b1c543464bc985e219325e3c4ef0a652f1612281689787106419d43f587d20fd42334bc18a2e059a0e6c075039a02ba5dfc14508f604fa5dec20305452eee0fd8258977304c4057801101e12ede05a80f48c9b188c3264bb5806a004a5d9c3d908cd1c2e23e84668cef19dc3854bb189f600d418f4baf8dc21b125d6c13101de00440574079823601e25d5c51b0a46075a5d4c477172b0e241d64697972a1a5a5d3c58303b51a0e34b86830dc612c25d2c4f50af52e8e311816b0a3a14843264ba18a4205a25cfc5a917312e7605c80ee973702d40774b9987120f125cbc0ad03b52e5639386e29727033406380129723065c0ed4b8f88fa0ff25c6c6dd09612e2e31184a30b52192a5c4c52302d51a1636087110d091bfe38886fe970f11dc1d64b858c4218da5c1c7190d7d2e06291816896ff1bfc38886c08db31c9c36c4b7d8d221b9236ecb590dc91b6e37586dc8cfb19f436d4b7b85762db233fc4cb0cfe1af2323c6230c8d2de635f87190df114e60cb81d68a6f14dc266853896ef12cc3904b758a3218525b9c0d1063610125b8c7250e352dbe14b81de96db065c0de4b6b871a119a5b4c621059215d431c46b98c3a1ae2377c6ef05ed2d9e35a86918e3e1a42353c71f0d4d2d9606085e307fd2d8e0fd8b61832e0b041514b5f822211cc08f46ef96b21ad235cc4730c551a0634086b88cdf19bc37784ca96bb02d40094b5b87b20ffa5acc71f0e392d5e3598b558e4e1a5a5a9c72d0d3b1bac34e47258e4e1c925a8c07b03791a4e16081b88cff1c5c37744b58e4a1c9c35944b38cfe1a4a222c4b5088a12ca5a7c547053a119a5a6c38f077d) (ReplayFast.packedGroup 6 0x13b418f4c398b360f0a600c5130a6900860108c3897bf0f141c48bdb80e602425eac1fd017d2f4e2e2852e978f14740b48013040202fa393c727151a05e453f4005985600125e2c3fd08ba0eb25dcc6a50d812eb62538134871b0e3403c44c389860c1a5c4c39107892dce28d833a96d314142df832517e20f52556c5bf0b6e2ab25a7c39917c92a76279831e9537115422e83c08e4f063c0ba8a848e3f14740b346f588961bd2345c68b02b51c5e24b8c1a8e23148c19d47078a2a0cea37ac44f07811bce0278bac8dd7013c5dc46e98c4e2d3a370c04700c11b2602a86c884d70bd413546df8c3a2f5235dc62117bd04be23e8b72823f044408f4113822604ba317c61d0c5d04860888120825b044c096412b822604aa320c61f0c8118f630f863c8c571874315462d8c3a18b231fc61f0c7d0c261ac83088d2b1aec34a46d78dd61ba2366c6e10d991b4638f86d088931c9c22446a98e4e1aa20fcc70703f11a9638886d68cdb1c5c33644cb8dea132a339c6f30995112636f844883f31a940fc40058ce60012336c66d00092a660248c7c952b189460046378c4218da545c62317a5295e02a8bc49457145c5e341cd80a2073205fc119017d178631285e08c93188c324464b8c46192a093c115024d151e31385468c6b188431a46338c4218ca09ac117026918e631086388d730adc35c46bf80aa2a6a0e5c4a30395101628f84048d5b0154626452585da2f6a04bc623012d070602c8b888083120c5b440178d5a01040248061002e31540e086bf0d5a1494014843d06f51afe0e08a950d7e00fc51586ad008201240988a5700c12a061ec842694af002c07841c1808207043628a8a83832a7454041bb83760a240e04a45889e0f12344c59b0b95010635680411532311c35680411532295c0218c4115290106356804100961a2452b404194ae2a0462c8a9901fa291402086bf0d5a0094630c04d00c1316e2d7852898b31ab40208c4698ab019c3564c4b80520dac032430980420c22624c011011d311e35f8c4186de019a61dc53d0aed30be014837a985300945b1c04900c10e9e27983a6954b0cf403346bf8d7e2a760bc801695270ba45b146bf8d7e0cf43568a810096005c54a834315491afe54086bf0d5a2914502c0250e33012c03046c9816a30a235fc6ad1502012c00b8a8b153a1b2438c86bf18fa281400d830915262a8e0148060953b1ab43588aa30096005c54a8505064e14342038a57048a2a72545ca8b031e005a358c04b0d411a8e35886a29853095407a4c1784760a8a5f3c2ff02892f361c483ae9743011c031470f8a321c3a550c02906ea2f9a54fc53d16992a7635680f50016018254dc255174126b622e843091cb091c471c52102c91c4e1c483be8613138418443f787ee305a387c6430c2505ae02a825502d51c16282832481a7048c0694703814a004a362c24517011ab64d68191002d1a862908c5a8cf314fc233423383620a8a0e5c5a91791005e00b833d046626b40e5804d15361a7c5228c671526145436286a0846705dc119458b80ae30a2284c3bb08cd101602b8425067508ce54082331536072c28a8017067a30c4550805902d2091c55185d3045e059c0e1833b080e14dc29a85ad0b3613a454f8a9d0a1214ec2c587050e221c3c30042339516072c119804d080a2a6408488e3004a2912202ca9b039608cc0268c290d5908ce1198a81151605ec4d6432989162f32119c1cb002e0cf454d851500b208cc63c853509d619e454d8017067a072c5458c29080908ce4d68a9b039601646398a8a83971c0c01c8a9515361c4c4d680490096011c52b8a811456143c47285110a262a7c55181cb081e08cc19448e5802e2a6c38989ad152a31dc5498341045a2a62389ca9b188e239454a46fd8e321bf2194c32902b50f1e1c4846687870f0c22b83c689cf139c2f34703952a005c19e87030e252a962178a928d0f1c5c3434703953608b455246c5802e0cf454d85370b5a14d426d84e9153a06a41ce87030d8a1b8438085550a763122552c9ad1536311c4d688e59536005c19e834518a90ca635186b10d9e0ca2471c017067a018a389ca9906822a4c1a7842f135901ae035809c8e0713b454984db00420c2a363c13101e11ab65458017067a1012350cc7b140910be014806287670cf429a42838e4e1ab4141409b88fa0eca00bc09b002e01344d6805918c9094e28a8c5c802f026c54d8a9504a6005c0258a81008e28ac0e280390092295c2878007001a08b454c840b064e1b2436687190dc21afc350815b045e08cc13c8aa30a2631dc54980fd148a087c5508c3909ce007c1828a05072631ba00bca9b013626b400b8c648433125c260420f8baa184a00bc9ad00aa295c631805514ae094c28b8a950072005c07c8a45041e091c551842f0a19083e47288e304f209ec0b2820f04320b8c15181cf153e3184217c7130d91094e2178a8b0092295c1168252885f2a2c54a89ad085e2a2c01c8c4100aa2a0400b8105148a1b1c38b86bd0e051c4e38c86bf0e07316462544c389860c92301c37100cd026e38189ad1536180c04d4405880a295a34fc02500c51a2e34f809c8cf3019401284008c070dc43d8440580ca009407d8a4488031004226840484a7040c54c409b952a1c0c4d68a9b191230bc52b8c4d15020114287806706f2)) (q (ReplayFast.packedGroup 6 0x220a681c0db02551aee23f82c50d75035e291805901ad054e10e81529a0301f40904cff8ab2159426c4cfd89e613c41fd4c39865602b461c4cfb88da2d2a67cc0e301d2004a67bc3d9087a0ff267ac19d03b533ce2b1855709b12f8e16584870c4215a41c4863917c60eaa678cb7d096133be044812699db117422b842a99d7044c34bc697095d33a63928b5505be335c089858301320f224d6c49d135a0f22611c3d9093a0cac21e8c21085217e406a8c2299cf2bfc4f583451625339619f8357138d333e26684d30afe172a5aec2cb0c692aae2438cce950f26cc555817f150d07762d481d983ba0a440ec46df88d22d7436f4ce38caa16662cc82f10c95334e23c8cd299c30f8405f4cdf857e2e1266ec05102c5336e5c083c299b31014388825899af0b7c249863e99ab0e4403c4c2b818230aa669c65f170930fe26a8c3e99a311bc31640b78bba02da5d3c099174d333e1658b84999b11bc36f4c1382ba304a665c5670ab61362664c2d30c791b6e36d8410978f0b245e34cc78b0a18fa662c1fb044d330e2fc80d504b91aae23c8634846b08d4355863c978f11e45e34cc18a3a059265fc05103b532f6392863e9977080465cc3dd017d2f1e32d8bc6996f06dc27a815699570adc23985490c5931a61ec842898cb0cd426c4c2b8bc6089a5e9c051002518a62a58628978f15ac5c24b5d8e421b5c2554b4b8186047a5a4c22b168f0a5c0dc4b43852206e259cc2e303b52c961f38466961b17fc31e4af38a2e059236dc6db0e592b1e1ff8ab187f62a860198a9c94f713c42fb84d70aed29560188150947303542fc825a944713bc0a94a0589de009c0aa49fd89d6260a4c2c04f16b902de05b8206930714442e28530904f13bc298471f80a21c7a3e1c02d02a91a8e01886a281af13ec01a80d68f4300c427c822102ad1d563d7832b0f8515160d082a2882f15140d04415882e10542334509876e1422367c12318291a8e27786718436055a1c5c38b0a8d0de60fd825a864714541b48c30803b0de43388b47003a27f40bb818d03062b1c5798ab10d5a00c41918a7a8d17145433ac36d0a6919c600e819113f919b6291816686f300744fe837903062ac21bcc01d13fa19b4579837902ee2b1a336c01d031a27f21bcc01d13fa06445a384ef0d5a055c53d821b064703e452a401d803a019c1918379168e05e43368ac686472ce4511801d06462bcc338802906ea019401c804d0096011c5928ac7147205b40bc806d15622d1c34584ef0a6e08bc29a827b0a220bfc2e64671944619c453d8b0d003e0e64033801d067a0dbc1bc8b25168e010c2df84c28ce3288c00e8aa1161a019c19e837916722f1c5a3466d80461c62191c32302ea2b1a191c323031e2d1a287c4f902ad0c8e4c2898306460604558437185822db2191c027009619b20e1c4ef02a9027e1ec8c6880d711f45e6401d803a01ac558802716c501ae0c2816d03022d1c56386ad15e500760358b25009a0074655406b86e20074511802316860c84216806700d62d1c04f8179158d027e59c806b168e29ec20585bf0f86172c2cd8bf280d70cf453d840b064228e401e83230d961b3c1e18c2b0d46144404f8ac700960c841e18167190a070c035409f807a0714287809e86e300746568a22864f14445e9401d94f62d0c00e8a39064e011c65c436b804e06ea193c01d1472011c03d8327164a0dac1b88b0d168e2ce404d85bf07321eec2e581790e3e2b1a193cb4314f6007451c833d0642010c205842d0cea2d1c2828671187a0c9a33ac07b06ee2c3459c809b07321eda338c047031e05e40c28af3158e2ac438f8bcf16922d2c2da8c64803b29ec5a1806d0f420cf400e81290ce2321401e804d00962c94563840b0a1e071433a83268ce332dc53d466d8a2e13bc06bc16902ce055c5498154803b1e8419e806d14f600f45a1866d164a10b420581030eaa2bcc07e80d714aa00743388a05158d0076012801d003e2ac4586821b0f5b13ec0ab466d80f60dac1b88b0d168e2ce404d801f0732209c3a986bd01ae19b23d0c09900f629ec5a187a1197629ec3d684370f891eb63d680db0ea11e865a18cbd0f623244142829105de0b940de84370ed61e840f1877c997b29ec5a18cbb885a013465cc063004a32de07e8a54996b0a440de4cb389f60552658c047195132be0238aa2995b011c63e4cab98fa288a654c02700c1329e2b685ca8e3f074c38f4ca585d6096a5bcc4e116f2209a5e3c399104e1b0435285bf07a501ae01f83230d962a6c615806b178d32360d885411919328e17083009943007c1cc84c387a61b543698b8317d2130a64fc52102cd32760cf84d89937115422e83c4993310d43e24309861213845bc4c978df214a264ac45b08ca0f02649c4d30aed32462528134991f1514646c0710341322e413839917712de65bc852899130bfc342c4a9028901fe272806d003e06a403f8685060d321e28884e90b8214c25dccbb907a531e623e8c7787120eaa0adc2ed0545027e04f80d902b531ce254814098df1bd410c4c6589be14a22dcc4dd0b7214a22edc5db0e1d318e23a83fc98b311dc1d54c5587122f725a7c0c9017d209e00f8b4e8fe3175438747ed8fda1fc406c88268fdb037406d87ec860b2de41824c4d894a0bac09a468b8a1e07143454005800a0272623c0291883) (q (ReplayFast.packedGroup 6 0x224a439c46501de116c30183be90b722340d280168eab1d5444548438b8e14c240fc119023600a40094755834a237a077c8a701de1d5403f880988ca116c64383be8fff145c29847e38b6e0f4a3aac1190236045c449886b0eaa06944758013006222e40bb818d01f2243c49389228eab224c4358961129e1d541a5846502320454229811b030623ac5da83ad06fe1f8c40480130062052c45c80c3103d1d5608c811b073224dc5da8153830623aa077c8a701de21ac08d81191156004c0c188eb006222e40a980f91195054e08d81190026060c475803111721b1449840ef80fe321c03f84e91156119422d845308c203bc1d681530d8a1a2c350842b0e0e1ffc3aa895d0202231a3aac33d108624fc49a8943118a16dc20687550b8e2512421c84311220e643de4843908604044684843867a1ef41cc889b110216dc20687550b8e22723ffc45b08c210ac2328453075a210c431885b1096219c43a8399081a1eda0a9c07f09d222ac2918153067a251c077815310f225141ab896e82a701fc0a9836d0ffe21cc2e3892b021625da439c8ab0a46317c03f47ff88ca114c07783ad00fe210c431887310b616dc1cc88fb0f75054e232845301de0eb403f81531086218c439885b0b6e0e6447d883482a7116c08b88ab00fe0a2c08a829308a6054c5158b810b8e252c3eec4c111dd054e14e828b036e054c2c5818311b6042c47341538ece054c44080ff1111054e0d288db01fe230a077c07f09d2046c08c88ab00260a741458299176a0da401981b70e22242c0a988b31276088c43f87dd034a03ba3eec1150fba1ffc06188b7021622ba43fc87f020a222249dc45b08c21b14600842a9167148c185415380fe22ac485811b0232004c019893b1166054c2c580f9118d24ee1b0893a92970a4c14c8bc30b16096a49dc11b02322ed4291893a928f171c297493b89d2060c18588e69217148c62e88fb8b8e21e2455c8ab10a624ec03f84e90232114c230811b02ea235c42b8bb50d461a2c1fe48ab80fe24ec2748177031a235c47d86a30d1622ac083890a9277229c4358177121d24c60828922925306344914927984e232a479c8f312321d940f287a29233078c0f5876e91e71d7c3bf81f10ef123be1808142919f0c0409f48a7914e046408d88cf176a23bc1ae8363126123be431835510b5233e0c8884e917b01f43af48a7832222f443985b5114e216c4218c8b10c522f603f88790b86229c42d884308ca114c43183ad0b7e0e643dd48a78232046c5da884f830a213a2c0c0330b01227e29e8bf68ed7046408b841b01e11c062888515077d1ab6269857e86170dcc29a407f9a0e0a2c14e81bd08ca114c03f88970d5a0ec449d830b10de009c68289650dd30e643b4430b80fe0a2c14e81bd061606444bc430b830623bc2778465053a0a4c0bb818d1226249c28b8167061613642a3871f18fd1ab601a802911de060c4374323805200941fe407f85160a740de8d0700fe0c8c0d4846508a61ab41d78d0d10c51ab6191846508a600a41d880290ed50ece0d48bae8647119422988430052009c1d88d051a12202a03fc07f1a0e005408c811b111a16f41918bb511163424272835717720c1a191c07f0306220a03fc07f06460e6c0c8896080ff060c03f432383520a2c14e81bd08ca114c1d78768845b08b44a38361129508b61a5834f12b9054e083895c80ff01fc02d88d71a0e0a2c14e81bd0232114c230811b176a00c4277818d045a054c201422d82ee23ea03fc18d045a14440d4828b053a06f4149871f02ce0c8c277807f09ae31fa191c28b053a06f42328453075e343400b407f8e3e144408c811b176a13bc5fb830b113e24641ce83b300fd0c2e14c84610d420c8a116c28b053a06f4232845b0526114c23086e90e02075c116818303220634185829908c2220c449888909de145c35086ac8617114c2328d07053a0a4c38081d7045a060c18583b1051606f43b5cd0903521da2356c4d90647054c2f0430b806a229a116c29d05261c040eb845308b6119423086e91a0e0a64116830b0606343c0c2818110d6215c28b84ed0d4213642f08323077d0c2e116884303520a2c14e81bd08ca114c1d88baf10b508b668380271a0a00a4145829d037a0a4c38081d7117a116c230830b1a1e06140c0893712321ac4356822d1286231449a842b081a1daa185cd07004e341401480150b663424272853b0616155245ec87311e600940c28181117a25f449486ad119e08b407e897491e721cc01388f29a1f343c01a8029109d343e42d802711bd309e1228c26914f00cc077c8a70232045c08280f911b6230c12280ee8e031c046878d111a2533ae2468cea9a27213c46b819102ce145c4754d119a1e1c0446b8183030a059c28b886a9a1f1c046878883030a05b44498bc1110d343e22984651a0e00a41d8828b053a06f43808d050052343c5d788de9a1f00a40c2816d0ed20e7449b8bc111fd34361cd87688e03114c232811b02322ed41d88d07004e0a2c14e81bd0e02210c0bb888702ce145c0c888928e0306a43808baf873a1da2380c85b02ee23fc0b38517032224da185c701175e0c2a682cd0d1a0a225a686c1a5035223ba685c2d105ed3426684839b072e222a684c88d073a24c246bc8d702da060c42948d791ae05dc4274d078232046c0094d05834e) (ReplayFast.packedGroup 6 0xadc680811e8143029c0504d03819633ba680cb770d71334e0a58c0499a3302c0038c08998f2d341e180a3034132fe2e984e6926f0b040d68936996701540b344fd8a5a053427e4b7f96fe1552652c0c50196004a556c47d155930361618c0c99430b0414b8213036d32562fa84d89917033c0a34ba38146004a0b5c16b174601441d24c8385da128c3244289852e0a2411240a18142004a273c4e7004131fe11282270062055262ec2f112f2065c05688d10d7e077a62dc38f0a8d311e0fe801298572d84601c1ff09b1250e23e830d12860fea5f2c485024d2f8e448822a97a7178c11549758c1a25d25dbc47d07552ed622e83be975f075c5d681da838700b40e14bad80a205a25c6c1ff054513f618985f509f92da626884cd0c312d76240812692fb0b044be4b4b802203d2586c04b02c52ab618683aa945701d40d04a27887a31a24bec1b9041a0a8a4bcc4a705e619324bbc0cf024d16962d284d892eb181c26c496f83360e2a4b2c68105ed253e046806a928f0bac151494581be1244096494388ba0eaa49fc2c1019e0234093493b8a96334249bc123044524d62c6859309b124c60fd8ca4925712741e24929858205340cb81b88b1f163c2ca84d88653187c19448ef890223ba493c11517c5221e16e8cc68a03140444349238922340a185c4ed0615244e1578b4a8d8f013c36348f7856623da473c49311cd236e16c88da921f125c5cc48c3892e230a452c2b71149143623b8bcc8087010c28648d1894a2342485c0351965241e15f8cd29207121c5ae48ff86ee311a388c0590e2123ee23483cf096123de2388d0091df224427a815711d7033409348e785be18f246fc2b708e61a445ac811f18561ae246dc48f1619235e24c82ed0c91234617780ad0269233e28f841f0675232e0fe88aa918f122423684ae918b03ac62648c388ee130233ec67d025922e624880db025922de2578bcb0c7922ce25382f30c9122be2cb80969157075c0ed806f17a5229e1608b4704492296239812091371024513489782421a54391862c912710ec260488d911a0f12341c683022522366058053077d0e961798bac87430e841d28466847313c444f423784720a0411b488789ba316a427c47d0712027a423c049176d207e06d80dd0fdd1dae02b876a8fbb011c1e047018aee022c2bc4461805a004a0a9cb8d0c5903be03f803901de207c0a98891002a016401c80ef02a6224400a881f00a211820a9c19102a51186077846508b611841e440ef80722234077886b1122213a230c039103e14741498a570322060c46588eb09ea224400a800702ae086c07c88b88527064449440398e02144c274853100720a2c08a8293022e171c46740398e02144c3ee84e9112e224400a800702ae00e444680ef08b60a4c2308c871906300442188930b5a211c19e864b04e6185c1998429061605dc44389071206328447f47dd912e2244643801500ae119422d804f07911c06232845b0e02225c4488015000e070c27481570532118444d87dd043a178426c855b0a611f76149845b09d20a2c08a8453022e14c42e387dc913713a4232845b190e14d41b683be912300b44484897911a235c28b8897108621e244bc88d11ae060c28b88f7108713a44214893853a0a4c4728cbf0d4119de02b842689cf19dc273489189ea06d40aa488d911a008c0038014911b0184232845b1013011c4044889853a0a2c08a811b0122025401681b890df046408d8059002501fe437807f112e0a7414588818372119408a845302360254047802f075521be03f889708ca0464229811b005a2224440846508b60f04023886e910702641e04881809a21be43788831101222e0168d069107119422d888b00a2220a445c07f112e046c016845308ca0464444cbb50756300a03fc07b11122294445807f02ee21ba445c91300a2005203fc889114a01ec023807e91132224437809908ca01ec22d83c1009a01fa444c09908ca01ec22d8881002a220e02c83c0910305dc489406980d2055c10d83fe90ff124c089487388e60adc316466d80b219b2429c26104f521261a48b68908f045408b813e903f05dc0c8890e901301341e0475588ca116c1e240ef802a001c077884700a21d54145829d103e1d5400a80ef108e014c4044755802a03bc42380511092214a077c01501de217c02c88530eaa21260bc886a8eab0054077885f00b2015c14e887f1096001c145887309d21d5442481b690ff214c0ba885690931a2c351886701fa2122439c01501de217c02c829d000e0a2c40fc1bd0eab070c46b46e9822a045c0a040ef8642026464a401580fe00543aa80ef190e2582077c0ef0232046c374885b0eab21fc2df807f01de207c00a8c8710e6046408d8013004e220464580270ea922061aa875490ff01fc232845301de207c1d68015190e21cc14e81190516046c49b83990026009c0db88eb034a202a439c01500fe21cc643889290e703bc08c811b0dd20614441401590e603bc08c811b002a25840098875804e216e0c28016802b03bc08c811b002a1ba60138012802b03bc439801508ca114c40f83ad053a0a2c0db88750dd21d5649b818511bd00563aa801510b51d560138d06802b207c3aa801506aa224c0d288ea802b207c3aa81190236004c00a8875034a0e644758aad17722f9243ac883030a)))) (q (q (ReplayFast.packedGroup 6 0x391a725c023180939261de837a9c8f02e4722c5dd040d390e1638be49c831204475c2c7010e23aa71fc055173923be47781b694730ba451c4e3d85ea051271dc0eb11a138e60178c089c6f120404f4beb8a3e2faa71ac087024d0b2616482a29c6713d42bb4e31822e213a717c5490375177e2ef83e1040d29162258a448e5f0b4c39745e187c61782716c625040a0a8a715c011001602425d3cb550e4a2e9a714c2bb0ad6197423f8b849c4f0cac1c14e25856224ea711c26d0cfa244a710c2e51c3f09e4180471581ba1c5270ec5d50c29347e1768d1e9c37145426c4e19890615a45e64e178c9e22ba0e7c297039d365e03d8d9683a30f741ed820680eb074403a471585b217fc38a88da9c2b05740ea4e1384960752708c1b91c1f00b4706c4ef02ad382e32b8b8a94732d543928a39052e2e9a704c4ef0375381e28b8bac859b0b3417b4e0385c6380a5d3c2df174d380e0cb8e02928b0b5c4a24e05899a17da701cd690b5214e2700c1971b8f0bbc6e34dff8d22047a3d6c0350f5937f627585f69bf70b8c1804df98016003c030462f88e60adc31788a48bd300b428745e5830a060c4e645a5805a00ac11144c58bd213142f2459f8b3e169269ccdf31a72024a6d0c2c51b4218e26fbc51903b137d60918891045137ce0068007012537c63298b8a9bdf124c16f812c9bdb0b142f9847f0c7121fe16f887e9bd714ac196837e876311f41d8845d080537a62cd8b98938705f44e14de7971a13625cfc4a7015a2e7a6f2c19d01060e326f1c4ef09d608a26f0c32b1a4f12746934ddf89e215fa6edc0ad1bb537762c1809903b1376e2cd81d899b7336c0ec4dd989ae134c30c4dd7887a0f645c7c30d171d15e627885789bab148430c472f8e5e18fa0e7c643039d374e0ce8cd49ba307ec6d94c1382ba304c02781d89b871c0c6e14dcf871e027a6d9c2c31b6536d66da82229b1b363431f4c4f8c4e313a0e7c1cf04b116862d085a709b137361ec843d08fa0c341fd4dcb89a615e26e4c0e701c2004a6e3c0ad11a236fc02a81d49b8b0a5c0ed4dc383b233d40ae8012971b18945c64dc1805600b41144dbf83b6075428e8168882f11f45d9407580ea105a6dec4250785340e24282c31a0536ee6428c7d024d36e61ec840307fe10f41d3469b8d361a340864db7878a0f0c1c78c649b6b36b40aa4db39b6225da51cc49305be28e26d8c2c3024636be6d687c3044528e65aa8725147136b611184f9044d36ae2fc843080ef12941e183bf026601da6d4c3910791369e1c7857e9b4b015c07a4cb9974607f465c4d8b87120f142c68d8a9b4715245e6494783f6251a6d0c22509ea31fa6cfc30105ca05026cec4830ad218e26cdc65d0d7536660758bd29b2f15240354d95805e30526c9c4a51731364617389649b1f148430a4d8d89661cb234ac2e70cae0c02317c6950c5d356e1738d5a80ef118c03b838f0a8906264db89a9031226fa6c5c3c50b26136467f8d8989ee0eaa6c3c45f08a20ff26adc65712c92d9e2888d5a8cfb2d9c17b4491892219f26c2cc0b000e30126c1c0e701c22ffa6c0ccd50b4e004c0b081de9aff011c02581d49afb0a5c10a81b89af70b040dd8221024d08ce0da8126843f1884160848712062aac10f82110466049a696cb631a5a01826b2c2c1041a3592697c2c1029634ba69fc2c1029634fa6bcc6530d7516ae28e85aa8c67128c32586490b3a25d22f8c2c10be215c43194d77801a058a6a5c5131a96185203cc08100f135d60c6819102ee2ad25afc2b716bd35ce19683c29ae315b42e64d6f9996316e62d84d896a70b7c2498b5319ad35b64fd8185136935ae149886b031e215a6b4c5a9039614845d74d678686277a6a2c9c302f227ea5e9c1fb04ad235615b8bd2918301ec6a2489791aa03e44604723856e11cc44b462f8e4618ba6b2c1af0545289e5d18c908c8b18643228a269ac703245d14d6190b2063c4364d5f8b8a0f0a6a9c2c11aa535761c483c89ab7144c3264d5997c2302c0de4d57865612741df4d55852e06da692cd2513852ed624e8bb49aa7053427582249aa3148402881669a9f011c0308d4d801202ba06fc49105be236c06f8b529a9713442984d49870e0e7a6a3cab71386061c5444d4589662292065c2c10296032c1114d4395de29dc07f89f69a6f021c69b4d418a3230fc30a4d3f804606da320c5f90c8134f60278be09a77145c0eb48a7829a229a69cc00b01e934de16081230102311c1114d358bda1362699c0ad0e5524fe242893e972f065c5cb4d3185de2d82494c56712512e5e1778b969a5f021c0db4977890225da696c0471921347624e82ed0c1e3472237c46f073618b2695c055135934a600381629a4f2a6c2144d25936a05cc4fd4d23859a099c17b4bd396be1ae40608bd29a4307f405a82229a3f183c3264d1d8b2e193268dc93705452e5e2cd8b969a33067c62d4bb5976a10a268bc1cb175e14840eb416b85e6129c660816b12f13426318822892cb165c68446378ad218da397c9650e5d345619583c291970a3c14b88ca96a72d4c0964a3991ce28e40964d11894a166c6884d13889a11741d84d11815a2e625d3ccd7174e21fa687c39d159931762d48c5c9a1b189c0cd82a297cb02345f24d098946192a5d1c0a91745341e239862c8e0702ac3814d05823207f45b04d0188e6) (q (ReplayFast.packedGroup 6 0x1de26b80770b8a1c7c560407780ee135c25483bb19e61094333855901560b8c0a0819703ae24a416081150ef62e344bb81b51a6d25de2e585171add156625480770282135c2ac85c700ee1dec6058051158115661dd82c100ee135c2e58d5900a6112c3ca8559129e31ca2acc4a919e6109433382c11ab2013c592814105f60b0408a877b0ab235d468d479588b2118c1df4559819e378c3bd8b49181a06b40ff8d6f0a560c7c200840308aa2d1a1ddc07709ae1094254879512ee05042e5877b077617cc2b48c9e87771dec16180a50156172c2a480ef0cce0bec5a78b69071215942ac8c651a060e24186837f1bd60eec67f87b70c4a0fb25b4c6ad181228642d24b4f8ef6120406782c31b522f941d38d8707fa027c22a83dd0026340c73b497789521e5403b81410b96033c240877b19a20ea4605838900a622341bf8455093a110c1fe479580ee135c2e38977071211f45e68bb700de0c6c1868c150f2a02ac6238db28f2b2234605849d00a2310c48588370f2925de25484250b8e37b433382fb057201dc26b89771a320504067877b1bc6327c60485ed0b4a136414b8d3a94330a5c0fd8bae92ef12a403b8cd10ef605020fec00b03fa03246da477b858625da34bc667028e0b142f98df512ed01de03b8131026602a405684d714322b0203bc131094a135c21284a90b8e37b4333877b0d2e2da45a381370572129409880a3022e0db403b83bf135e117423181bb169e052c6be4b47968e310a5b4ce611bc52d1e29a8c01141b145462240778152028c056811706da14ac296807716d2311a3bdc4a51ce91a5e25484250b8e37b433381370572028c26b8697135e06ec0a5877a935f02440a58b470b491dee6b18c948d2f171c6f684a9084a199c09b82b9094a04c409980a9014602b408b84d714321dec34b8077077e2ed46238e63106e00d43ca477b97a6171c6f684a9084a199c15c852b135e326430b80950ee21d043bd81e100fa1ddc1348a0c89af12a426b8be698cb110c24e884f077e1894632443988721ec2746c3dd169d3a2e02f810e952b07fc54a4cc786ba2bf25f2c3851cca0c54313854117c926be252811707b20cac6108cc7171a18524a3c117128d135e25482ff09ae26bc0a34e898cce33ce2b58dec935f033c7208c9489af0bfc21284a9028e04cc17f80ad09ae3a2416189770902033c17f86671bda17cc6dc89af19e6310c0178dea9d13199c1618977019e37b42f989af005e10026b0cd61031a06444924e8793d229bc07c8a4e9d0b13d42bf4e838f820f2c3da4c9f9b82302250cccdd193e0de23a3c1a7034a2862303c6070e8d3a06740818d031e27c2740c9cb03222ba273fc0ff14dd39e673c87b0957b05dc0c88abc905f17fc41741e38eea1e140f187a89afb0b0405482e517fe2f926bac2c11af9300e17f866696d32c942528077169a300a225c44b16d122de24588b6958335d45608179031e26da560cd75137e05d44e64a8389060eaa4d7c4870ad615a460481268f6f0b0c6238ca5044d1e563ca89bd02da26ba3cac18302ee2a0a3bdc7c10f2a1edc3bd85ff02b22b0273ec48507551d4e3a987469cf72ec411447538e6223dc3a94e7987961ef273bc6ad06760efc5a6845d089e15fc2fa84029ceb0e245db8c67077d2d3e0fe8b4e9ce715fc00985f50192100a356c4cd0d591a5e28a8c670a6a17d420080d11ccd04ae2468697025539c635f81d8928b0874201477d8eee25143be422197620882737c5f5044939b63a381ed0e9d2a562f68a949cd711ac23487be906f10d421c88369cd3242c110c3fd04420fea733c0c9002539961c2830d062615fa592c009000e02ba1f6c3ed1649398e227845d07fa39860688d629a1f343c5724e5f905a201c47b87e09cbb1a4447b4e5b96222ca41a889e89cb313d472c857e96930b045a44e59858206bc0a58be4950b123434b812c831325d4326415b8c4607ec0ad4187830e396454281730316062272cc187032605f40c44a85935605fc53f4187950a39640b781870311396655a817113992a165468a8502f626c2553caa71cb205cc0c589bc9cb326bc0bf8a82954f2a9c4f881711579107e20f85089caf013c0288bd2884b109432b8e558952051a728c36706da100c2e585f50afd36f672b87a49b5311741c48e3907f9301e161811517cb311c1514abf8392071455f4b898ada253a5b4c44f077d28ae3a481e70e9d135e161811509ae28ac5c64607999a1d6a212c4250cae1a12212c2c30b2e128c2548979171236a430380cf09022f9464a83a5084a2da46de8c07063e10141fe845d0791301e6b983c30c3236942f68c069b7b110c6b983c50786186422e8367197317b42014c95826232e2303cb890586188c08a82f30b2e25e40fd86070c1a0a8c68682c3019e25dc0d68c95045536a67208b898586165c4bc84a31ca22e7c05688d11b7a10945c48da89b7b165c72888d112f236f40fd8e549ca3395c7284b898b2e128c5c44e5783ce07b43af4e55849236ca5c4c3a517123722729c435105d36f646880ad1b79394632b87a49b532d2c0498976884b10946d48cf8969700345a54dbd8b2e25e400580071b7a03d2727c47f17ae18d2683c2b70d222d644528d0700f638ba5b8c88716e224ea726cb710c5917de27c85f6839b07341264d4d808e35340314e47849e) (ReplayFast.packedGroup 6 0x310c42a8d2102f221b269ac17910a9346e68d835506ba0cf461688649a37348468d886d067a30b2690c4ef19b1346e1ab89629887189c3128c4295630fc455845218c4a188c29086128833189431184189a330d0c01044198a3e10643094cfd8c4a188410e85f699f70bfc30d48bb81f222ea674c13b01e5336631386251c35334e1ce830684630a7c14a81d7120a255411881c710292506313862509f6136226fc4e109be250264fc2bf193d281e0d38a068f7f13dc5ad4153879e152c0a947bb8f7e1f3c2a987ba8f7f153c2a687be80030cfc1cb84e5064a00041834cd1852e384a166c6b7059933262c28328936b0ad42a6815283130ba40c4470b87121c2a2f4c21d0bd105be6a3817b02de26d265ec103134d1a7e025869e979712342588bcb11cd113e22e844f07f51ebe22a84c08f571ebc1e587ba85af0f443d540d981b20b5c5424c9f8cbe18d264ac47b024d2d6e23a843b16b519e667e85770c4e19e2628c91318a222e238ac1f70e29232e0ff85a11195322623687408abb0afc32e8636871715741c5456f8ade17bc31c45258ca614925e0c05117812af655e83c297cf0b7445b4233822a35942288232909300fc4244bd3855e33ea2f0c0a51ba5081610285e096a30a740778549051606f255fc49319d1130e19f84c282a711ac0a94a3580ae3362516c3151d1a004a0b2c2ab02c9253e08c8e2c914f13ac453467d89162f4c25742d593ae0d544f84221957e28b40e38a3482430acc09041658cfa048203bc221095205145a880770b1a164c2cd85c302ca088421284a90cba0b541c48d031cfa253c06783ef06322f9c63fc15504510b5617f82c308660b540fd80cf181a36b469a4c1188b20f0216ac5831cd60b525a8c22118e50b564de8759095e1b8c5aa872505aa2f643ce4ab187de089a4dec48b091a1d7249bcb7719990b4616888b88fe30154608477d91be229414b8b508eab1df43a44077844212a40a282fb02820b0c5f3875500ee0f0c2e5877b019e2244111829703f6076c0e08ac08eab059403b8d5f06da145411084a917ce1d5464d8a4508860504374892b109e033c1c78de31a6a2f923aac45908c60f122b4c49d085105963aa822100ee12a44de85690b36164c0a082ff05f62b04336816702ca01540fd825b1a4e1fc460645698eaa15a44de82ff00ee0f0c395866d15811d562b4822100ee12a42e285c70786291428a814505fe0bec3aa8ab1028204540918936956306ec0a68534926f0b046f1812706d22ac449b8b8c8eab12a4110856900ee171452283c30a2a051417d82ff0582171c197852d0eaa0da45588b8d0282066406589371af61eda62dc0570675023e0068007011d310e29184d88ad3088403b8425095215a42e18ded0cce0ae42cd85c50b86050437482fb0902033c3bd8c8f171a310c62d83891cfa0c6449a4c5b981237cc54d83d916e5310e1c28313126930261ff83fd0bea2d1e017831e8ad32d1c11084a902821dec067848100ee326c1fe83a70b9601dc1e18b47044212a40a080cf0ad214546f18534968f088425481410ad201dc6b983c306562d1c64c8e80968f033c2e38de3156236ca55ec92b06752ac614b81ff18b51afe35f8426937b088434245699912088611085930b36171403b8b470ad2109425489bc86d313640cd8d6e84670b0410d8232844301dc2b4842509520da411083c31d120b94648841b088526f617f8e8884430da403b84a5173215a41608425095233cc33382e505fe088234bcabd13e205e44de436980ee12945cc85690582045c21284a91ae60f141e18463071e0e441978c090cba0b9417f836906da172c72c8ccb03fe17b411243698952109403b8569094a2e641e183c508c60e3c1c88c0905ca0bfc16081171922197419783690b8e39641c28d21062a004a2b4c077084a12a462185690d2e170c6f6858d0b36129408b866705720b9417f8c910886106c60d83c1072233e40d080d1171a2ac42fa8934956311742278be48d2f01dc2b48c4309521a5c1728c910886106c1e1469780ee1094254861b0cce2ac434b4be59cf6100a34bc6670d2e37b2558c4a5078a0e441e18ded0aae2f922b4c077094a310c2b484250952199c17f8ab10b8a166c2c98b47968e2b02558c4a9084a01dc2528c430ad2199c17282ff05722e64110c4a519220f141e1845d089e0e4402b82211a42004c06883fd18ca088c18e85ed03f636dc6d245699bda17cc23f85690b860f1422e8ab118c9310e03b84250952310a632c45d089e0ffa621c4a5022e302415c865d05ca0bfc632843d18fe17142cd85930b1a310c1e0837f07220c4c0d08de69887164c2cd8c9118863244268870f03fa2d1c5dd8da498ff2e641e283c308ba113c1c7839106da0cbc1b38e510b9603447394c65894a0b9464882ff0cba0ae463283c506d20e3c2e38e6498cb17141c2838306260cac621cc430bda24d2621c1fd18fe07ec6d24369894a172c6b983c5078614b41b4845d089e0e3c69a83fa981312943338ded0be611fc2e183c50786117464583ff06ce100a5f2c2c517ca076436288d097cb06844a3827a97a732f43714b69891633225a7c39107812d26147828504492d1e660816705d6039c64849778382231438845598022002c04942d599ae18fc3a482d50e99135e16081b919a606f21ddc4870c71))) (q (ReplayFast.packedGroup 6 0x7e00f80010f5a0a3414d8ab0803f00ec4b88003800200d42318459003e000c1ba880900c9000e000802100062504021803f0a461e52034c2b70dde21ca021c003004200044a0851d007d000e00f800109f6114422f8002807f05e40c788fc8043007c00084fb08a2117c01f83750042000e5e780028043007c000803f06ee008427d86270c4a24940ba8bef122100fe000801f004200d423184590fba019200fc001003e00fc0218d65000225044a8851702ee2412021c191007f000400f84fb1a6e218200fc3210c4e000431284fb17de007a01dc4bf19f5007e0008941003e00fc01d85111ac500ee01d8001128213fc1188177122224540c6832511fa1b2c35186a5115a1f8c0838393121a0dcc5d8403f8642300c436401f832234d200cc00109f600d4228845f00d1000e33883fe8003000401f8c4309b6007c6908043000608c404e893900320e5c18385bd177102760c88042807f010c0008d210322358a00fc0011a42010c1d68625032205dc4bd8911123600fc2918cca8003010c000801f0322254200fc043000224bc00c8003046213bc04e895309ca0e5c18386c10dfe007c0d1814f0e0a25520a7c5b118e1007e000892f000602744a983970086006411884e5060e1af427786270c4a288c26c8517003e24144ab817b043a2472021c04309de34843828794813b000469083ad1236171c4ad40438002010c430802700c2118c22c87dc8087010c0a7809d10e213d46218d34813b027443441558a36136204ec04d004e02720a7c04300060eb41188627053e189414a845108be25ec49c886d112213d444a8c4309b20e64488851b12fe075c0e3881706de05d44928cfd07f5010e0108042813b0dbc0324043800608c4436885d09ba0e5c02183050b71010e43685070a06215443b80590d423582010c02718c1007e27f85110a2625544ac853b0ba619ba001c001129234844b1800312ce13d462181791211000e00089491a42258c0a88001129234844b1801f12d624cc2708231000624245c080590d8a08bc12388c912da174c281802112d216ec29486f70e1a1804203840d16e6257c1b7819110c9008628185d309c214ec28086f10df1000e0008949003e25ac00189330042053c690896302fe318443240219a42258c28384e10462189c2318625054211642288beb0ce213644b688b50a36174c010867f12d1007e00089491a42258c27c8c4319fa24240be891e80070eb4001888f007e007c4b3403f8c4e1884742401f876624ca001c001129234844b18933075a08c4448802d183e259c0aa820909f225ac00f821b116a008400186c30e1213142a5854d1015007e00089491a4205444b1400389c200842738b830992325a000c23109be000400189630a0a138401f896b013a259c021801f111e307c0a8821b116a34645c186f90b7614a20a8c18f123d007e26f80010006258c190803f12d60274021896709c208c42318459003e2e0c37c894d14aa086c48f817d121214046168968813b08c444884f50322063c0bc8865123e242401386b10ce205444b689011169010e0d184df0002000c4b184e10462259c02189690a7616bc04e888f073a2dfc00f409d8002000c4b1802d032205e443287191211010e000896709be000c4b184e10a0a08c40c8818f02f216ec432891f12121ac428e896d14ae23242948c3d008500fe0c8818f10ca2f3c48f4003864222843ca40018c4e1894552800109de1bea000c4df00020e5c1cc8c1112f6224444a4001875a0c841188001123630444bd86cd0b7a20d4658837e80032a945bc8001112222544418bfb10f900062d68aa509be08c4608897b0002228c38f891102ee32c4436400189ca00fc1e984c30daa1b4c00186fd17062fa43438001013a131c0f0855498232a94190846308b20f045fdc71f02f20644658885491070c84231845911052de62d68aa509be0c84118846308b230446168b7912f624442728bfb003d2de626f823116f1304626f85ad154a08c42e1898116f314145bc491b8c4e18847194901841232fa26fcaa509be24e4450c4ef0e0b189431386fb8a221362366c4631821137e49982310a0a240445087050d9a1bec118818f032216fc48d885d179e137c2944901864232c442e817f12021c7c3ca4705807e1c12616c71f0781300e288879497df2fdc3ca401f803e334a552c3210f292536228845f080519c6018867090d321a422f845107f521a63d08d8684630cf45528231176221a44a6834b068a24ca4a6c865067e2172434caa5067a08c45d88c2d10c224bc1ab8948875b118c22883ac8463118c2288231075b0eb444883aa846308c45528c2d07e221a4430894906c22532118cbef09de0cf414684510c42188c14d845f0a6e14d42888d1b1122383c69d85cd04620ffc11384bf180508c65f7833d09de14d428885130a2e2a946168295053608741f7825910d22564118891c90d3351c432834710d1351e1a5834f12bd34ee5f7833d0a6e346c448846308a20eaa68dc46308a2346c48583ac9a37118c228856d075d2fbe5f78aa5185a21b44a8834b12c52fbe6168aa517de21941a88948985b0cf468d8c2d1a75054614f828d02a2055c27a81bc9a37346c6908d471272359669084fb1886358e0bb89109a8f346c1b1817f126613ec62189089a77346c42e84fb1a6f) (q (ReplayFast.packedGroup 6 0x3e45294453892a224a228c0c116b50fe6067813e87570b0c64a42a18076213a0e4c4870541071e0e481c7145d0dc61f283a2853f110410c4293951e06945074239855e388a11ac427085217e406a8234845b183c0e54229850a095a113c2e9032e076c08a82c7054608041018529042702040438012836b1eec3b4876f0a961dca064c1b516a203241718d05032e0ae414c85a511560c041098227044627f44458d7f1ad506d606482e3032e2d84116829305c60ae41808213045a06d41148197171a13c4064823909520a6c14f8d051156021c0568c72853f06d411484f10c62341429e85c30e0215dc050808d02810a6e0ed889f03a908e6116821305c60ae41808239053606d4684429b9bda08e611682e301922d840cb823905271a4c0a6802d119508e611682e3032e0ae45c680c9042634140da822909e208e40458561115630ac44f851109b908e6109822d036a08a4278823905c603245b0857709a614f450c4239845a01ec171819705722e340648d050602197433089290b1e1cac45580870116370426b87cb0e7a178c2a4862e845b032454982e316c2065c15c81b7029608b462380a51b7d08b615c8197036e0b8c1b884f5171a1684395805109cd084e0cb80c905720b8c1098ca116a20a8a109c0c905c634140cb82b9060200ac45582390d2605344c182e3032e08e434982b90192084c151888b045a014c02c81d4845b065c11c869305720b8c06482130546222c229829b08ca0eac1f88d7f0a760e0c149822d10c6219c1af886a85270b8c0cb8d7f08b6045c560829300aa212c63487ec85370b8c0cb82390d260ae406482130546046c09189ae847303242a480ef15260b8c0918197047213342b98c3503aa00340b4418f85360a7c0c7818d13610a7e14d8a8d032226aa14dc1810bc908e617180c90a9203bc5b0802b1195032615c829b0002088c171829f047206dc2d2822508de13c401d86270c4a0fcc1fc80c9115613640aa851106f508e615c829b0002088c06082250bc6189c14f86250c420b8c1808239027a19842bc870501a2032437d86470fbe34043b9423985720a6c0008223044a189c14f84630c4a114417186fd024619fc04a81db03aa2fdc11c8d888dfb0ae4310862305c60c0433182b90536000411180d105720a6c000822301920b8c14f87050ef6050437e80a103b51c1615c829b000239ba37ec6250b1d1bee33f88ab17ee0752006c00d000e024237cc49d0656306a1c5c19f07151bde2d4872a8de310d425746ef8d3e192236ac60b0c0a1362369c435118d1b36241856f0c42045c252870b07b60e241e28c1b0d9a05541f486388d9f0b2c24380cd19dd1b361c483c5183605545db46cb865615a2362c2d3059914a60cb81d516da14a40db46c3832e02040528cd48d8315246a4458187fe16041fd46bd85a60a9c2398e228d371a6c09646b78d222d645af8b650c551ac624c84790c921a7c32541b38b46167426c41af835e06cc15146a580de00ac4c246a38be636e46f6469f8a322e1429e8bd082ab14f40aa4687892a2a0230cc61902b6184a264c46b0916132233fc02b0d9d19ee0988d4c81a702d4069466f8e4212cc5e9403b8076019c000866f10b20604428466f8002060c0c688dc8c03189c310845989d215da217c04d154505962398164807718042318459101200ec21786018c02010e000866f030a010a337c8ed03222142323c0010c8e19bc4784647834e069444c4043830621b201dc6010086191c01d800111da060c436816d12221a7c6c340438002216c323867b0cfe16fc000818502f2236434f86b1115223d4021803b11d119fe0008191030a214233dc001030a2382337c1a911091806323866f0a2a114422f803b0c0119be32386210c461e542e282ff0cc9191e00088f900ce060c43d460198ce30c41fd45d3899a184a2dcc26d05a116c61ec843b07f50fde1fb8b948b5f141c0dc453b85d2065c0fd8a931a0a046c5a885a50026395c70a452989ea227a283c88b002914160058c248a07140c2828a17072e2842282c39b073a2bf2281cb2b143e0e64583450189420512166c2a705990aae155815089ff0bb432544e185c2138227dc48b110d13e616e8cc887a70b9c1e944e785c614e2272c65315151386139837889bf34940b8818b158913763938181030a05b455a44db85ce191a264c67b0c5911be14f846e898f0d241b189d2898b060c0b68185137d130e53f817713550a5615c8294895b393466b446f800206e2146c001053e0a340dc43d3857e194c18043b3820a2902183c46d060d0b461688b571a150b5e3d583cf05ad0eb61a889d486ef10d406d8a8485ef1adc17b4375884a25921b7ce5d0dc90c2617a8e54860f12b4182cb7d17a50b3613682f685430b2c093429584e6328a12cc2ad1a45091e16988b6847f0b8c5f64231834a287a117c267055a0b3422241e186ba359a06bc0d716bd075e49b88f682fb0ae40fd827311bd054616982f6829f0adc3488b5908de229206bcb7710e50276311884e80cb01ec39140438a060d64184403f847e305a010c37d0a69007e15a854d08d618b200cc479193d000e01a800110de035a000c0030032247c00f895f0002250422c82950536117c01089631a42144c28b842704b2040c08488c9021622d442388648043000c0a880198032) (ReplayFast.packedGroup 6 0x10cc04c84a9121239ac1ec891b048e04ac2fc85010861091e3ea82470f49246e7208481058e12a409380c7123524762548145026205b2095c0d5120204ac3ac491b9746051248bc1fb04c115862b9856109b10e361c68012896b12d45b44193832605ea1d6cce703c20eb457a490181022402199c3d906663022484c08d022a242248ac10115c124465d183e10a1215a2486caef14c604044e8450f8f5a143c1fd4909909e315401d438d97fe0e32482c3d9094205b421884330bf222da480c08719f1009601281c891fb0804164456b920608ec2b5866891f3065c0db48f58a1236aa478c7bd01d30f3c3e64079974603a467c8bff00f123be07c8a4c91db048c15f8197019223ba474c58f0b9923866ca8c76910b0c34220837c817302e40ea45d78712175c6c547bb8bc2004a165c4a70596045431086cf0ade1eec44246cd8596045431086cc871712941c5455f8ae2157c26c424d849a17746ea48dd8a92344a46ccc670785221e31184a70f76221a465c6570b31232623584b10dba33323bec6910ef9064e0c989c29183166c2e6855b8ab6173a384c067030d179e27185e70e12132a37fc625177919ce31287ba806300c40ab45558aaa1bfc33948b58b36230c3f1836d0b9d22b662480f08ab7152407784e9057616c40cb872b09ce156c28b8bad09b2189401f48a999360f7438148a7897e2e2a397c2eb114e3242133c2670e5d229e6e48d8300f30e4403c4239859e08e2451c30d0886319230ccb8d0c3120de2198065106d2286158815288c3332c230489f80f60722366c6b10d9904be2f982c5025e2e8c36642898576056c1398975029a0a2205cc0b900aa03d244cc56b094a188408b804107120fd454146598cb22e2a1b7c36f11f5225645288938c5a01ec6d1463d886618f2369c59d0da5223e15f8e4e911714b42e8488786320c6c442c1b30d622e62039c07300251936251864c8d4b128467c81348c7f0f6437c8389171e1a945ee463d99da24aa267c32b0c7e18f42c185f9099d220e289887d90de14c243bc0830112004a437c4eb09d208ea199c33302d921b62ae814490d3142421848618392121c6dc823a8d47033c35181c8903b127c1ec82f319f225e409a83bd0861186e243861a8c9b192432685970cd503161f080e3018a2f52358c6b10e151c0625289268d630f745d1466788fe1ac2323c4a309c9186e25186b08c1b0ee46358ba288a32d643488b5f08a21ae22d2c31f01a5167e178864689bf0c5467b4065861a20742f18943089e15240328bdc862f0cac2b48bb51a4e0f7c1f085c51c9224d418b8ba2899f32046ab41ad8a9621ca0b6c4a118d1028615c8bf880e30bac3bd8137099e04e409b82c303f6033c3bd886109020bac08a8c4f02da251c5498071014e17d42f6821d09b2057c0508023035a09842cf81310cce076428884de835b1834289866709bd02861618481019e1dec0fd8139026e04541758c4f02da251c03885ed0bea13640af81ad1d1a09840508df6899f21a44368dbc82db1894000861b0e0208ac0b681850bea245c4c0851709b106b62d28dc8814f1dec06782c31b6606b4111407180e20bac0fd822b005a06b44858dc90f86100c74684cf08aa004c0d080a70269167e4bc859f191d21b6043886490d31dec2d28dc9010e04dc6de45a58b4a0914098877b026e0bac040807103aa36f22d2c77b03f60b0c6d985a501023722432ce8d144d21866f685f317c51f0e0fd87c3045505ee57889fb02f62b12230c197050e08040dc846116d921762408b9308050e2e1c482cb0ade1b3c08a847f0c42119c3dd85a107160f7426c87031bca357419c80128c9f15ac3278aaa903b11f468086b901821c844608bc484cb0994133881c90ab014c383463988f218e2428c47f0d95139617382bf09061392423c40d0812296241ac0311c19205e38181de90132b640838a46851f0a3c5b747ed938e05d44dc47e3892e1c4a2ecca5914c2102452e442589e214fc26c418b8bb218d20c0c175030226a20b9c425115d05c65438173158605c44fc4173831605cc4e0416f82de2adc548817113a1137e26f8d25151205fc55742a18b3604541c48d5705411f7e23a8441098109463928b550926094409646bf81aa36aa128ccc311cd01b65c086be807b094412582a2800b00f403680048fbb080467047cb909e1c423ddc3db0e150eee226832b18721bd4379842884770b2c1dd40bf848a08ec05f45798af22f4a3d5cdc911a11e8652480f9139504a60948795895238f20e7c2ed039d1da61748dc2835f00040d746a388fe1a8a2dcc2a70b711cf608b8d3083c30d540f04727851e334238ac2650e29114e23a8452853f11d414f468788761a1a2d8c2bb1bf5034e23a85b0805700ac069456f890615ba386c56112dd1c1600088508e03000447c46458c8a185237ecb4b1a711bee1788d6886d324d41b4421f822a087a377c4e9114d18ce17686328da7127c36a86488d97127c358c2bf05ce1392349c3d9087a1b2a272c6530dde13922bac0410aea023472187a10375194606a89ac85ef0bdc25746478ca21ac20e2c1c71476071456442c98c420b22317c2f10545130e261816d030626da2f2c48b19e115e634886e50da514f61758d9888a3178c228453b8a120cac01d44d78932338a237c87f1bba335a22dc9f714ee))))) (q (q (q (ReplayFast.packedGroup 6 0xac32b8e290fa611ac0fb851d88721f54230cc230eb107de0fb879887031d7406c879c86670ccc0758693001e00ac250813706660bfc46280eb0cae1f546448439102a09742fc8be70f010cce007802b05ca0ccc21e869306561bcc6af80288667003c172824904f2045c01d806700f2213c73c42f985b21f02124ccdd0f11091633e8cd705ba1d220b7c7cd0fa622843c641638c8a0ccc16f82db0f0900ae007816f02c60b8401582bb07b207161808163093a19b44728245086105be24e84a90dd200ac00782bb07b2147421e8c21038a367c0b784810dea36ea0e2c3d9005612a4374851d087a3084349800f05f2092413c86f3070235040e2878087031a4c21e832b093a0aec32586ef0bba0c4c2fa85ab070105ee3cb80d90ead05be0bd846102dd16ae61484008a3b019c01d884f05ae183a230c513104d028622583228057003c254802b07b21ba417d84610cc6188423f86d30b56127433686e90786028440a446182c612743368d1f0a3a32cc23046ef893e14dc5b3843d0a6213bc40e84e9062613ac0dc84011b9a066462b417f99561df2015c4a9001e0bfc24e802b02fe2b0426e80670dde32a20bfc6e90cc6188417d853706561a4c21e80a102fd00ae24e800f05f60bfc0158ac100ce1f74377c43d0de900ae24e853716ce14c4349843d0dde207418984eb005610023c4c8c51aee1e223eecca918fa219426e47c185ba1dda199c3330c891b4e3138dce8c9f291420146458eae1d2427c875c8a5f21bc29746438fa20f3c3e045df832205dc562455b85c6065c49485df0b1e156a294c72b0b2a0b8c0cb82bb0a5206f466582790c5f0a344be46158322060c55745298dfe2e3413c43e19c86023432243df832e35fc1ef40878576065c29482e3054600fc04384e709ea16821efc1970c5e193a119c28d0c0221ec0c88980824b12742d882e3032e0aec2ef82331a5e06dc381812507c210f433c40878282021c1098c07040209e211ec6211556121c30a421b8b9e1734274821b141a14d210dc6090c2208f2106c3df0859052e0a5820d043633845d146158316157a2efc28d057625f418045dd85ce1b4a294c2e10dfd080e0ae82030a0e0a8a230c49f0c8610c20dec2e305761cac11f852902ba06f2113c23f02ba089a016c197057600b21dcc59b0772029439544278a92222201ec2ff01921ba4171819705760504361803d0772198c16483d9087a1a4c610824f084d0ee6195849d05c6065c15d859b0896355c39584e70c16117405582a304062e7447185dd10d100f636182ff019212741718197057600ec151803d0cc6166c39584e70156080c2ef8e371c820edc381894f11c5080e101815f08c100f615d82e3032e00ec15186c3093a121c1ec8e371c820e3c30a80ab0a121c0c1dc8b93129e139c471803d0fb9238e5ce8d8f0861185639585a717ae08ec4768860884f127421385df0bba391c30a8335085122be007822d1c0510ae31088ae847b08f421548af88fe027a432cb670a6220762748e0890372b0433683828e3b0e0c1be84ed0e390dae54c836b16c502860988b2505761bcc69e804f014235646058cb6902b19b46a88c448f13231469486a4840b08141b443df87be1852031c3d90646018c37ac049009a31a236ac32b0de906f646281410327084c09180e581ca1f720bfc49d07860f04640838f0a322ff2016cb7b005a06e20bace11037901e603c818d02e900a61bd8383005234b20bdc17b032627440bf8ab68d4723bc53146839c763802338c197057632dc5bd464f995206da2ddc4cd192516d62d98b310b6a2cda2d9c5b30b762cca194c2dd0651058e0e08cdd1982058c4718d2a8653071c194417582ea26ea0bcc9bb02f227aa322c1b709ea19c2317cd7f18f913d60de84f5036d183e55d817713dd18367078ac0884f177c24e8c21084e00ec15145df88be177c151460b88c6355c01d442b9a1a136201ec0e517fe00f2213c5df084e10ac19b8b9c8c0b0d941ac89d48b2f127c2cc456b865601dc61783168a770cac5da45018c1e097204dc31b0116026a016c02d180912d618a837a862f0cac24e831719f2028c5a7438d80522a72042cba30109003e0078e54810b0e34042801284cb188c0cb862e825709947214079939205dc559400f8952051408a812b0c46127c1ec848108ce0e441c784b51a3a165c427864f1c820b1c1798c5d115e01e44bc86a519f221940b5800f018e181430586d50a1209dc093864518f6140442e8dfd0bee061a280cbb109da061a25ac4a90256051408a8623093e0f64240846707220e3c72082f3103a1a9403c860b0c1a031c04b866b17ae21821fbc0fb15dd0cce246868284cb0454242808d07120fda03cc079144d08d611a8265104508d61328234848f03b40728012846b09b440d422f902a096440c412b8faa12a40a284a9025615ac3518e4107b21e9416984870c42242408a84a108ce0e3c1c88bd719f20cd4482843108d217e425a82cd0f1107de06c8758825707dc09584a91212140421c8e6b048e1ea43eb87c10f6a1e741e5822e83ef12a40a2843d07b204ac48484a90942231419987a50faa122c16987990f1a09940fb832b04690cce24080c519161dec4808333042514064628144848f122c25786ed0d021e943e982590f3104ae095811507b2120429d412b923a) (q (ReplayFast.packedGroup 6 0x28409b8756838f0eec03e846900520ad43c181d7199a356c39a8b590f0a071c09b8748856b0eec0d180e300fa11a401482b51ab61f5c1018e8303ae1c6c390874516aa1b5c05081370eb90ad61dd807d05ba1f4c24582b5199a154c38d84c90e4a10cc26784388143123416d8113025a12bc04c80d50141038e014807d001e0eec3e988c9091a1d6409b80e28777003c3b8439f8f9e33343b74387903233343fe4315888a1b94348831487031d8c36f879a866f003c071431591ee1b7c3a142458fa633343b142038fae33343ba40e38ee21f4c0eb8740814310cc6f0407d840610e40148203077611a403e83cb001e3a0c3b3848b095e1b8c372869111ee1cec09b8751029610c203ec029014219741dd8469088a1b94368807d026e2aac48185490aae223c12280e30c220e02122c0a10052197403e8aab08d209144818549088a1b943688be70bf2038e310825102960e1c640839f07e6227a03ec029014219741dd800f012a038c03e8a1a81c712a401480a10cba0afc23f86350bd62e142b1855709b2366c122800f0c4211a45f385f9093a0cd46228141022e0b9407180eb013e081c1c88544848b111437183bb048a1e140148137029610c43a44245888a1b9436880290142197415f8469001e0f7c04a889d08fe10ac3608b848143080c21c80a082c70f2c1e7883881430c5410182d7088a1b8c1dd80290142058c2348137029610c43224163888a1b94348800f07f5028610182d7088a1b94348800f077611a401484f9014211a409b816302971884128839108fe04543698335066e2f5c0a5420380520afc213865d040610cc23f83d9170a30842ab869f17a2085e29585ce8407085c213832b093a0eec3108469005238a44de84af0dc61b9439286910406091421885830e921d4c68a8d57089630645f3811508ba013c47a420388d20eec10b875d04061e1210bc427077600a409b800f012a085c0078137022e1974195849d0c4211a41e0848b095e1b9434880a105ba2f9c33e85f90b060f821e0c00f00fa0f02213c8f1084e11a41958315091612c437184310776191210bc433042d10c63928b55093a2afc6f7843111cd10f624584b10dc62d5424e8abf179637bc218c45d0d7d058e24584b10dc61c9432282451796160c2fc848b09621b8c5aa81630c8a02643288dee884f003c014843d042d0fee39f88f70edd0f8668a8d57089611740988868878310f4510431587761f5210bc3d918421a4c23f82bf0c42045c17280e301d610ac3698391034233e415183150782391410b83fa84070b6c1018a848143028439a43df917a1cd203ec74500fa1dd21e0c47f09bd0eee428802887730b1c1f0436b887a18fa199c2ff031d008661f8020862f16f42d942f98ace13f2128c1151c6d092e33088c08493045c44340a7852e029a11fc24b1c7d08ce00787c4843f1c0c6c0421b859e0b4c3c2420381aa1a4a0fbc46b055a0bda0e3c48d0e521a6437288e719ae37bc43f84af0bf2160c06a80990c79071616f832b093a2d543928113025a026406a8d151536160c320843082972e4c43040b1801e052a002c0b10009052e0a5879e837b12a433486ba82971e9c4648764824b357c25a40a191ee1d7a043cde30a61009601180248053003c6de4021981e0552007c00f004200a415d82e30602065c254808707c21a0c0a04087801e008401484a905760b8c18080a10b2e04943748529172e029405583b90076021a092c0210052028400784a90dd20aec1718301032e166c5d784d50ab609e2050c00f004200a425480a10dd20b8c15d81970dfe06f418083df1c7602940558233010d02860078021005212a437482bb05c60c040cb814b015a029405581410142087c6978c07024a00ea0a5c02900422e2c24e800f09521ba415d82e30602065c395823f0b4e02845c68a5717022dd462240a18052008400782bb05c6387a01ec197040500a600780290042195c2548b97007900a6007802109521a0c0148653007900ae077842716a100a601084a9115e198a010c0210142003c0158d910faa00a42308438805300ac0078e290142364401087d50b5626f41ec82bb095e1b8c39282450eb21e0416f8ceb03ee026417081c5038d0086007802b01420b9410d82950942052c21e869306561bcc68a80290782164c2e0852d07220dac01083150d49052e007802b057602841728301043638a46c882950492098c25081371912045c21c803b109e39e422286e504a21bcc0a5831705f224141de83350b9a173c194c5670a690c5e3eb8d070e89094621c84450dce1a3409a80d504a20ca43c042519d161ed210dc0a1001e00ac250813707b2364410d843d0d26308407586f3077634542c085931c39086e007802b01423644250813719120aec1728301022e094407587d508721e0416e867d0b06086a128c00f01420aec71040a1814209441ec800f00560aec24e807700ce10f4349832b18421bd460c85c30b8a164c2c684fd1ab20dec26c86d5186e18245cd83fe82ff2d640bf40a184a200ac03b8067087a0f6403b856b062e0cac2e280a084a300ac0078e290666195c3ea85ab08c209422d5cc89171239aa128c02b001e10e432b83330faa16ac4de84af0dc61c9412285830eb20b7c5428ceb01aa026439288e70bf226b416f82ff0cda09422d5c333001e) (ReplayFast.packedGroup 6 0x1a043728b5902e6200c69183c1059a0b3c1c38ddb11a209541e580d8821f016c05080e308d2032c62e80290f8a10d424484af0dda1a040f3817d045d038e3ca805a81b3203c12c880481970c2402d40b18582251a03ac61900ea06845a583a480b71e94065805b014203646bc81370142058c21a84891ab611a425786e516b21a441fd83cf062a1ccc0588772810f01d404340d98142032c02d81631af211a421a8489095e1b945ac86070142356c2348435091212bc3728b5906ee09fc0da862d0fa5032e12287a5014200a43e2861b0912356c0b7405b819603643d280a10052016c09b84690f8a10d424484af0dc62d540718e030ea9038e036875880b702846398c5d014235e401480a11ab631cc23487c5086a122425786e70d1a1b945ac86e30d52050c06e805b116617e413480e3046d016e3e2814301ba05ac02d40879bb225e202dc4a705ce09a4086810f0182016c17f8ac116ce021a0a1c7390f3606b43cb40e382b21e0206cc7a50196028407181630286054c09b843508d2382c06c817a82a709e41e940d988d2122421a84af0dca2d6406c874b1c4a1d6a06cc435091211a41bb80d904fe054c3cd41438142317463940e38052080c11687c48197028431184a9044e07ec06580e315261cf408a81428197089c2348029019606643e2877900da01c43a74199819639520bfcb590d222352065c2270582028413981630d2a05fc06585e3026e186c2348435091212bc3728b5904ce1d5c314875a81970bb431182c103f6045415181991a1a09cc06582890f6e138402a8bba82ff0284113816302fe194c2f8863282ff09cc3a08469086a122425786e5058205fc3e94267891211a41bb806d04fe1e0c0a9877e844f0284234802904ce09143d28623044e1f1404c8489086a12bc3718b55124603a2101c0a10052080c3e24267805209143e287a5045b11a409b822c848b058c1228469091210d425786e50d221e1c5e987e0848b0284101c20318e508b63ac822580da1e02101c4a70cce11a42448435095e1b945ac869104061cdc3c781ad1ab61e2a101cbd30e8106f628c861881431f5405081bd03db07b43b841f983f2132a0dec2250406028467982f50379089605080290f8a10d43e9846905a6122c156827105ed080e05080290f1a0b4c245846904da0a9c64c82f6838f1c543c9817d9c821cbc09880a901462e8c5c98cba81431e943ea817d0141067e1cd898a833b17fc36d417d80521f14234807d01d1053e071874a81d304dc3ac40a1829e03a40b18435091611a425786e50d2205f41e783fb0e821a4423488f71b3602820bec16301d231cc234848b086a12bc371872511b61b943a08691057e188421a848b060e23dc3b0876304e607ec4a38d9b0be637b411285411749053e0748163086a122c23484af0dca2d640be814f0e6633343a1414f8d22053c47b877282fb058c234848b086a12bc371872511b603a423484af0dca1a441c0831501421ccc0be877281d3067c074819c838b1cac273802d02be157a0cecc7302c6067c23481c5032e371c245843501c606720e2c7cd09f21e020cfce29033e058c21a848b08d212bc37287d3029e1d020cfce2902c6067c245843508d212ac371872511b61e620cfc163091610d423484ab0dca0aec0cf82730fa605fc3a0419f886a122c0cec741060e1e320b1c0290f890396417882280fb0b7c1bb406d85b60dda01ec6dd003d00a63de803d005201f425088d1045a072c056841d084601b40ee40b1835a1dba03ec03d0052003c03e80b1079e039432182d70ede02b471d848b055234543cb858304cd039607280b082a30f5c22440b180fa003c23487d5091612c437686810ee20aa4138815080fb003c01e802900fa02c41e7864305ae1e8c24580ad1c7604dc68a879707f6160c16c8d8c816302c40b1807d090e00f409b8621001e128408b84a90cd2240c55584f10af614fc5d94163877611a43ea848b09621b9434888f70e8102c601e8337026e1ea424580b080fb01f4072c03d005230e473c407d807a01f409b87a480fb0cdc007803d005211a4254807d057e19746cf811708fe1b4c0ce8dda81431ccc489876080fb20cc2f28e5e807b1d6401e8029095201f40a2849f119623c203ec03d09520514246846909621b8c5aa8bd9093e003c01488cb00fa0eec1b788c90fa60284292873880fb1b945ac81c70a4a0e7a01ec0e500fa058c01e407d8eb20394371819f00fa31ca0cfc48d0c86071416b407d833e11a403e87d4833f1b945ac800f0952198c2be839f036a0f3c59d40e5856a1d64254814518e61b8c5aa848d17b203943ea865d090e337c2ab8029057a37ec3718b550e4a11bc0cec65d1b36223c0af827881cb00a417186e516b21b8c3928b55001e09141018a3908de335c5d3815f02ba160c0ce819f05fe0af41ec8481172603940938013005e217467b8c311bbe172215ac9bd08d2147425742178b2a085a01ec469056a00f424583cf0fed00f6258848b0ff50006000803c8797333441543c1904233344004163891a058c47d883e856b23ec3fa426f84de30720e3c6e316aa2f644144163891a11a42588c2302c5052e24f88ca81c709cc06440a1890e1b2a03ec14b087900a63de802908d201f407183cf0776068c0e382d70f9e1dfc1cf81d70e361c8439f8b550dae))) (q (ReplayFast.packedGroup 6 0x31406482b9022e12a407a81fb021e198c0ad81cf1ce225e207ac163080e082406280c9057207f407a805501920bbc25481d5052e043c11740b9852e02e20b1c16301c61f12117cb9f0cc508465c68bf6841b12d437041f5841202b406241e5841a10a2072c3b3134503160f280c50f02010407241738c46128c1e340e580b610d415c817300da11ac23680e505c209cc0fa8cc50be61f9c49f823a81cb10d40b982db01b601b422384910bf211ac02d8407095203cc072855d042208b6116884084230ae4173865711a629dc26d86490886164422b8aad17ba33fc6468b8c81cb01b4235805b0fa61aec32980e505b622e434e872d00da11b420382550fd105ce02d84a90422091413981fb00b608bc2ae82b9047605cc05087f90dca237c3ec4245845e356c073422f80b612a4108822f0952050411dc2731ba108be11780e78fde039c3fd422f845e08ec02d893f18e508ee23580a10dca2d643fa801f0fd508be6bc87f8842324fc0a041f581820b6c244840700da036c223869b0922098c2fc83790fe22eea0f2c1e50f8900a601484a90dd2026a0f2c041034631ca0d9c09b0051068e0828028834301bc009417388d611b43ed412f8aba016a082c115013503962ba8d03057217cc35d856f019e0bfc63f40c58d0a010602087808153135470240a387122ab2020c0410f190276351810501fe290a043c9a713a203ec4cc407588ba028a020c0750082021c09b84a700b613941198c8901421b945ac8691094e188c08b870b04921d0404b87d280eb01040438075026e194c02d87d3191205cc04e87c501421b943488b59015222945af86b910e601ec06085e30a920942054c733003e1cfa04bc8a510e601ec46e40758082021c15c8623022e025c459859d015209cc03a40a98082021c15c82f3060101d603a884f0051028e23e88a3080501d628c82f3022e01d2043c041010e12a41178146810f016c2548147018a01c42538389022e188c24284671a060b0c17980e5014602a404340e5894e0bcc08b83a5169602ec6d28d5d0b3a168c0d08619171a19342b781b2818b188c1084041808208ec3a08137018a12a4122805a818b047c0978e55018a03920cacba31b2503963e28e5300b6039c0ca82dd17ce19f42fc80e50b060bac0fd8d93094a04c4389866d04c106562358071104904be08f8832824317fc3cc411f826e1d02059c09b0f8901de39f8743003e1cca020c05b00ee038c059811f008207943e840418be60104408411f88da038c64c87c5118e1b943488b5908fa210415b8894816702cc16e846d023e17cc02087c5086a19f42c2880c823f0b74245846d0f8a326433e8be7095e161c2c485850bf61b945ac883d056e13242f3862a81670b7423680b3023e19f42c287cc823f129408b86210e160f74219812e81670b7423687c5193219f405985850f9d038e08b809b909e00ec1b5869280ef047403b846d047609e407187c50136047c15b8435118e1b943488b59114a365c316411f894a045c409856d071209645568b990e2621542e54077894a045c44c807681370b742d6839308da1f1404d82b7086a231c33e8be709921b942c385890bf6099a04dc389094a045c12c8b99101e15b4556809b0511038e252811d022e068c03b87c503ea1f5c159846d08fa10d446386e50d222d64449812081670b7430f8195056611b408888c70cfa2f9c26486e30dca1bb42c385ff0aa20a0c34880e30166047a0fac2dd0c3e045c08e84a5034601dc3e2819505660e24236811104b21c4c3e98837118e2f9c26486e30bf217fc2a482830f4a1e6455681f505ca09cc51a8930851300ec3584279894a045c42782590c15099e5ac862b09c61552122c2c5048909662c983890ce624d467f8319176d027608b809c81c30384746425589f620a446d87e484a309241d842458be61aec6ce86688477079c3c0407789060b1431b8e191b3a01dc2eb823780463052117c93f00b508b6073882a818b00a40628d0300520e245d186f900760942108ce3100b5059e114821080a319b40b38051078508a6114860502b108a61a9835f06c22762113c9eb1cb60d344ef421185aa27a2103c033063d015e02b80f08407326c32741ff83fe080c084810b132d080e528810513e907fe5758a4b020e273a0fcc51909b107ae2b885ef0475077614382288393036c5a941c5852e07fc14d419d90aa0f120ccc47507fd062e15b86b682f70f141e18391065e32920b7c1fb045505ae00c890709e2197c15f84790c420b8c0cb85b100560b240c5813d042216840e28207001638ac338415995fe2ca41ad89ea82a7065c17488fc828739045c98cbb0025021e60380870341039e21a848b05b217fc0738447116d043e23f85f31b41016e02d87bc81cf236c06e819c81c7187c16e8be70d5e17ec2fe81f881b3329409340cb8b361da2050c4890de1016e08780e30196028406c846900521f1421a8489095e1b8c36c84a300b61e0446881cb0b5202b406a85f90826104419083d707920e441c780e70dfa072436481dc81cf072c46880e70f5625d418e85ef10b9016e08780e30142036470b891900b5043e05080e318ba036470b805b0f0207ac3e640d980b60bd405084a9021e03643358b8b11e50366087805b05ea028407182f30952193423480290f8a10d424484af0dda) (q (ReplayFast.packedGroup 6 0x2d5409680050225043e18b85b50b6e16fc5a240e9850e3552007c00f1091038e00787c6818b003c3dc40b3801e0f52056c00f0ed9028600787c8813702b409f409985a6059204bc4e918750226312862709b101f60f481e70f4501d61428cb480db0a4c0d381a91401016e1db84148083059c0bf804102b20d5c582404186c6331a01ec5c702e900a6000859b0156336a00fc49708cd004e09087d4801f004c3c6800f086a00a43e2400f801e122c01e801f0e81003e020846d055e15e402d80c3021e003c3e280e30eb90106007801f0fd100f62368305095d007e01e801f00b601d4688805b022a026c020826d0f8a122421a806d05a607dc3e9805b003e0e2c03ac795008101b6007806d0fa2010400780970fad01b603680c5001e1d72036c12900830104074806c808301d4044846b003e010402d807d05421f1203ac06d008204bc3e9404180821f340f787708083004c02d8041003d01b6036801f0132016a036c06d086a01d2036c06d0562022426484a90f4615343b28233038e051204ccd110d0901b6418805b003e0e2c3424041858e065c721808d036e13d40184001858e0454361859b032e0ba437f853902be000466581b8803f1e0402d806d022e02cc0368099003e010204cce5500b601b408b80b300b601b408f8701013211ac3e9409980da010404c80a10dda1a0436287a4823f02640368041023e2f4c347872509f61f3208fc06d023e1d0402d806d022e026c04c80410f8a1c54479806d02fa1e6204cc06d00820264007815100b5026603681370132003c02d8b8903c5026604c800f00b601b4020811701361ea43e887c5012f025c0f8877481330264007805b00da01040a8c1170e8a15e40594099813204dc036409980da01040a88c890131054600787d700da03160a8805a8133003c3a282390f5101b63ac8c73022a031404c806d0fa503160d987c48133016c04c80c50eb101d603a805a818b1e0402d84a9018a1ba405940c581121f342c281c881131f54007c00f018a0224020415b858e084c5b641498b520bc468b4147839616a40ad409788d61224153805b04da10d40508e43011a07dc37280c105021a9c5ac820b0c5a0524717400f801e12a40a3809700b60b2c0624097812e068c06287d3056211ac04b87c501421b945ac862d0a92016c1c482491cf903160078684812f003c72a403d80261e32007c03d001e02265cf805a807b003c6f8803d001e031402d403d831631cc08a805b001e05cc059808908d6028401e87708113121408a8089012d05ce0c58759091a1f4c4da8770811331542d48173011222a2062c1970576188c25186f7039616a405584e70e1a1bec0c481cd0ae616ba007c00f0c8e016a007c00f0c46010408b805b003e213c3e2401f8af2047a007c00f018a1e32007c01f0fa6003c3e2875900db11ac112401f803e1f4c235805b022a1e043ac806d0165007e0c587d30ee21d04337801e8317356c3e6415b82b60a3a0c2c2c716d9060e02480f082c30b1c0b0415b8a42056a0a8c4a502a105fe219822880e30afc03841538232054a062c2090189058e08b891082c3045411e415b852e09320a8c6cf0d99052e3a38016828305040d48a06828308c4554410f891a056c2574105830a060c4f540e790ee1eea06ac151031503265398b2d08162c5a05ccc9d0a8d029e1f283a080e319746fd401380e212a40a280130412031402d80710952032407a81408027004c02d4099895221b2041c2e902ba245a009c08302c6004c21a8075820a1f12009c1630476029c23580b9091a12bc3728b590dc62d540b18485022a004c10480c500e212a43bd80cf01361f14079837712463a3413f809910ee18b431585490bc601d4556844307fe10041ed83190b1e058205cc1630476004c10480c505c601c405c83750ff502e60b1811500e218ec073809b0fe5029e00980a702c608ec2428209018a01c425480d50cae232c0a584550f8a03cc21a80db14ee110c18680b9019e32e206ac1150aba08b405940a78026157403887f8812f0f443d9408380e21a12009c05b095201c40538141019e004c64c843308fa0f646eb8e6900ce14dc06a4013814e12a40388145052a082406281410ef6020c68180cf0dd2026c0798e8d00261c0c04b844300ce116a04bc47d061a0cbc66d8a9b012e100a053c4a900e2050410480c5028a0b8c15c86e9021e0bfc0bf86630ef6340c25185a90e160f7405388aa82ff340c06785f30ade31fa0b1c07118e5058659c81d902c232720adcdff0dc904361a58b1a81eb065c1dc40d58c2a35b204ec5df1a89021e04e80868173085c67f888b11d101de537840f162101c602d807104123444062407183ea082406288d102c6101c2548209018a01dc09b82c305de045c645807104f602e40538dad189e075410881da812f17d42f685a080ef395410480c5015a016c10480c505de03d415c8301022e01dc0cb862f0ae62e3414d407782b603d415c8209018a0bbc180829502c6234424484070412031406a80b91932322425786e50dce2d64346807704c6043406087d302fe242c23e8b590d22025c4a2817e82b71aec07ac05b0412031425480f5173e19a207ac209018a234409880f4821f188c310866281eb0bfc15c8209018a0bbc25480c901ea0e94331810f1bda15bc0e240f58412) (ReplayFast.packedGroup 6 0x6340ef412981420b1c23d8115092a0f642878128831b028409c80570e3904f609e80a08303130c0c6818083531eb441a8040829f1c1c0038c40827727fc59d8211164d047657981c1161a043207fc5f503f1037e12f804081bb19b45e083c281af11e432d84c0818703fc3e640c1845608240da89d280f701ec06089610322218a060c22b028e21aa03dc2c110cd007615982a8800b01ec00287cd014219840608453014200743e2863b0c2e06a4050866101ba33a453e40c181421984050879901be0b6203dc0050f9a0a043ac82df0142198414a87bd08e21e3462882d8800b1ef423882b70a96001425680a102761d6200ec13b0e9900163de82b712761c6c39285ad0c76160c2c28005018601ec3e281a90c2e236c00e87771a661d3203dc0050b0a160c3de82b712761c84259854b08e20474050813b01ae1c8c3a98749018201ec15d872b16f6065c1718913022606dc3a58b5b042a06ba061c0050b0a1ef415b893b0e4212cc2a580a102761d2408e80d70ea6030c0a740058f7a0b7c00242d988a61f12056c4ef026d0076056857d00390b5e23a844107e20f941f78be485ab04e4050407d80fa07ce0f987cc859f2b34570823b13910aa61548b02859b0a145a141fd83fa2bf44ea822515e907f6166823b03fa2c42166c9df03ea27a2165c1b5045e27fc25f89f2858b0ef40884137826e09f2160c95d03de25ca15ec2bd13a22b9c10881ef15be319c57842bf85820afc117822d13990b0656689c904662b8a15fc9c503de2b4215ec9d115aa08bc57342b994e208bc53342b593e6084458e42b3856607c410889dc8567279c1178afa838b062c60041b3845e08ac583411f823e07140d941bd837a19220cfc9e9033e27ca158cb4103de2cba157c2af16162cbc11789f6855f0abc581822b13b90abe0da823b13dd0ab623a80a0855327bc0fe8b18854f0ef420283a483c3125c23b824b1bd2166c3308219116a02ac08980e50b9e1c4c2b28cd903c102ce28585b70165032601d8a9280ef032403b840d081229a2150c2a1054e10342078a30854f226c51242a1946628dc2058a288247048c062429d897e043214bc3a9052d0a6e6af8c6e853323e41428b90852f171c0204293892e0a4c5b98bde8527125c60d8bdb17e90a3e11487c4847b243c12a88c2816702cc11e428b809a31f2144c495082d02ce5f880b2850f17641438ad9081e2bb2143c40b025d00ce020803301890a0e02f806705060a1c4ea839b13b50a1e1cc839d13d90a0e02f8067050626241cb89868507019c02f898c850304ec050408f8a0a023c456427f921631644488b8684f327344e48147045a272c1f889c484e710fc1958c6e84db1ef43b885530fa509a60da89ca84cf146c62d4261821a0fbc088425589da0c9a128cc6304a206620fcc5d503f1094628c8c36847308e441d424d84721f320dec1bd0c9509262af81ba834f052c0a08209034d091611c87f480fb01f43bc40b3867a02ca11ec33d064908ee1ad87b08473149c3d8423386ba1ec2118c3590f6108be1ab87b0845b0d543d8422b86c21ec2114c4370f61089e1a887b0844b0d3c3d84217869a1ec2108c34b0f61082e1a487b084130d1c3d841fd868a1ec20fbc3430f6107d61a087b083e30cfc3d841ef86c61ec20a3c35f0f6104b614c8146821f04b408740ad8a9202b204bc5c1012d079e2768206836b0d4c3d84165836a05920f1c43b021904b60968a75081e2cfa0eac19705760b8c151410f94da2c6c2068b208203172c08787cc81f7297c5748101139903160ea80fb0189078628a805b80b60cea0edc4bf12062aac09e84b70c420fb435d844107de17ac212851502df1ec4137827d00ce05ba0eac0c50f4203f40808990836b06d40858e7e83933a1c0e480fd020e26820e7c5230a2e04420e6c16f0f6107265278a3f0202264a020c041070a1ec20e3c3991611040e1f3850881ff0f343d840fb81f6040c07f8994838b0e6c68741b9867206e41e141bf87ba100a0dcc511022106d64f481031341046654e8119063d06a600987c4834f06a450181a7142906a60d281a9152d05be0b78ce5138a0d2c565405f80be1ec2086c383021a1ec20d9c11f14120e5c505411186fe04443d840d9858603620d6c2fb05fa0a8a0b6c0eb118a0edc0b641a387b219e20afc31b19f1056622687ae82a31efc18f410d82a20564086815f13c1062e26885d2803f11dc1c4801e83131454667417d82fa16920bfc43b0ad105f6069803316b505d623a809e82e729dc1fb8a5282df2b3456b83451391059e1638e34825319e40df4005856e04a4249800482cb296c48a89c882bf05641a489f082b30544086835f068e278a086c36306c204320a8c2271cb60d941a78b12828b0b040b74137845607ec13d412f908e2b72096c409081629e2088c111075a078426340f1817603c2094c49316e1048613882691045047e5698ae50732283a08cc4f70c7104461d6811106ae0cfc4f1411193b20d2c57c40d588e6187408886b301aa1ad2084c02f188100162a5800480430e2424b871700420f12072c47711c21432071c4cd1b95031606280e5021604244c740c5933629740838a3c815b06d448380c5015a153c071411382321c0c0038015802a141c14e828b01de1524440401b89da13cc2e84005835a035c391871b0036)))) (q (q (ReplayFast.packedGroup 6 0x18c06fcb2900822ec442d40d382922574004863109e206ac04680b7007615dc29f846709e215dc29f85bb07ea0f6406f40098356052400484cd09e6010402680d3067502be508822d1439002e356857f0a7e2af2004c149016e06ac00580cd0272170c033804117622a8454e83a7158e05f40048007119e326c388833b031203a40d780af026604c442980c4835f23e41428538801706ac046814900ce01045508a9d02fa3194005800716e60f1406186c7039106ae2e3853681af052406b838d035d069e0a481a70a0606ac03381ae834f019c0a480c11762069a0d5c8ff176205240cf81e5142e005c59581ab03761dc20f2c2b504220e6c50941a7834e06ec40541b5889605fa06bc1b501ad03060fe80c103fa07944eb81f113c107d628881ea83cb07f4108822f15ed02e626c858f0171058629b842d0a26058408c81e4836b06d40a38216836b07d410481b515f107d657f81f51625085e06b821704622bd208dc05502362daa0d1c161034509961678265045e09a2132c9c504562b3a0d1c2ad034507de2db87cc81af035c57e8af704162c1206bc0d7162207dc59440d783e208b458d40a181ae0282130c2d70141097e16580a084a30944050425784fe02820f0c1e1014108f611e80a084a7318c050424f85120282125c2930141092613980a0848f0a6c05041db83b602820ccc199014108d663780a082b30564050417d82fa028210fcbf5014105d60ba80a0803f007c05040e581ca0282010c021014105ae0b580a08433092c05042158cb20282100c451014107ae3f180a083c71c5c05041df8fbe02820e8c3ab0141073e26b80a08327114c050418d853e02820bfc2190141034e06980a0803300640504173921e02820b7c8c3014105a648380a082c31254050415d888202820a9c43f0141054624b80a08273196c05041198caa0282085c4990141041e24d80a0819b198405040c78cbe028205fc4c1014102de25e80a0816b12ec050408d89720282043c47b0141015623b80a0809712dc050403d84562cf2012c0a108f6045409c8197058e04f4012803d009636ec02a8c951c86059c109808705d20804151845f017e09bc05088b110b2041c49084bf1259021e050816904ea03cc2668123039e110418f405580961b0c5c9404b8142012c09e802502ba08d413a805500b200f41638139022a021c1f8844102dd021e3e2811902a60a1a025c0a1004a012c02a813d02ba09d41638139192a021c018403d8142009409e82c7027211ec01e8c951c86059c38c808d016a057402a8275006210fc0a8816e816b0284046819302d2145c0f1408d970201640c9403d8142009401e805900aa0f640bf403d818e084c16380cd031900c663680c4804b0284046813d04ee02d40188139004a042c22980f2804b023409e827700620b1c0cb8025007a2b02012c0a1011a04f413b80b5006200941638139022a199424c826502c2031405b81ca82c307440798e470cee2e72085cd43121a042c65e41578f2216e43d44153816e09920a4c4bf0141021e25f8086816b028409e808d046a09d40188441097e0af2018c0a100621104033403181420234012813d058e065c23d8dbb029208640148664804b00c40468025016903f621d80a0804b028424a802500ce018421f86f4816b0284012813d04ee08d4163859f0272019c030804d08820462018c13d0aea00c407e80a1088202d40b740fd814200c4046813d04ee08d4163859f027203f408cc7c501e6185c14340fd81422f1c0868d4b0d0d00c6050808d027a09dc5e3803104a61eb40c34031814203f4046813d04ee04e408c84cd0a2a0cc40798441018a00c40c3411981422f1c43e8118825b004c40f8a60823304641c280fc8233028422080fd8142023409e8277046a15d45e380b501fa14bc15f40fd816a09dc11a8515057d02d605082c71c820462046c0a1011a054c1748115032e0b2416380b501fa3254109804f0e4d03f6050808d027a054c08a819705d20b1c37f81391c8207ac0ab819718da03f205ac0a108f623ac04682c702a604540cb82e90dfe07ac0ab80b501fb087c12440b581420854050808d178e04f413e825d1106054c08a819705d20b1c37f847b192a084c05a86e103be1a7c25c84bf0dea1c3a05ac0a1058e325409184bf0d56058428f8260811b0ba412b80a1011a04f4137827d058e3254040847b02ce045405a80fd048e140207ec0a1058e023464a8115027204f423d8167010209f413780b504ca03f40b980c50dc204b20b9c8a7014103f6050820109322d8c02b824f11ae2f2425f871d0a6e043205ac19705d21bfc332892d0546080407e80b50d8e1c9a05ac2e904ba021c30986e1016903f60508a4d048e298c04380fd00ce10fc0b940c381861ef212bc59b0a71085609e813918d90236066808c83f32ea405040b58a32077a046c0b5058e02340c641c184de0af20d7c29d014106360cb8cb716d904a644280a0816b028409e827d022a065c17482c70dfe04e46368129016a097412b8201102e028428c81af03761eb42fb818c835f028428c8a7b187613cc0c6c0d30e1e2e2c30941298a72163c2b38b6c816b30a409e826f04fa063429b80b507e20afa05ac0a1016a30a409e813918da065c09480570219063605080b5185204f409c8c6d05d2065c22081290d8e) (q (ReplayFast.packedGroup 6 0x7a04fc1bb013d02b640487ec813f01b406940838232042c0ef4081977e02fa03fccff0171015e1ca80d4809b03342e7404b818204240864023801a0cec38384cd168e01047258023049500de1ed85d50331008645d88cc803b0e240a8819d03d5001600287d48037037c00d8ad703de2b6a00dc22704222b8a009c151077d002e07e80210f8a0574033801b003a0444009813d0502012c0a482ad006e00f402b807f0b9e099c6ad804d01b6002c15c823303de299202bc1110102316c02b85ba8103017c00580d713f5015e3888c5b04ce0e245ca80e309ce223201bc15d003600740a4854918f215242e880c30a9217441268b3480430574033801b003a044400980190bd617bc0b481550a920f9c02580fd02920ab433386210e22173c077850903b2017c0bc802101850076009815d027a03f40a4801b00ce0ab401b84e9003a1c1c63b800d05061ef201bc15d00ce1a2c00d802782920072009c14900360574033801d004e09f401b813f0586033c009815d0a2a1a2c61880ac806f009c13d801301fa057401b858b10aa313201bc14902ba006c033801c804f052400d815d00ce03f401387110039009e0ae80130a6e012c0a4801b00ce03f401381cd04de04840fd8057006e04fa02bc15d0a6e05243bd8c0d019e0b0c61882230a2222442e6403785d62eec0e28c010b32354c6de402782ba004c025814900ce03f42c588550a2a30c429a81c109de2d246f1813507f1004e00d815d00ce03f408887111582057401d815d00ce006c013811104f6015c17582d501fa1c440258081122e04c413380e102ba05cc1e283911b920344101821d006e004c080408184f60bac08b804b02ba0ab463a851f001204d202bc09f02ba019c00d8027022203f4156813f022a033c04180570a3e106410780090405015e041815d003604fc07e804b00ce0444388802700762a543bd811504f602046de82e9122e015c1ee801f0ab1020616180cf0ef604540fd8111055a059c04080af0bea03244468463076e0e3c26c81b9028609041518c8d020102be1568203037e014c3818c0a81070574033801b004e04fc16180cf0ef6045404f827b01fa04443e2804b055a2dcc133851b076a02bc041805f0016036c51540af8316090c30c820f17d6066c3e1409f84f60574033801b004e0444025814901fa2e2c17684ff190618cc2ce80ff054e04fc08a877b019e0b0c09b809f029a323a053c2710f4900163a080050fa5006e0a4801a813b0f94156846706e22f6a00dc09d0502012c07e87c502ba019c05780e9003614dc62985110b9a15241d380ef134e141462080a71ae204ea00dc09d01fa1f1414080af01d205740338133003626942e7824c803702bc04e828102ba019c07e8505003621ac431876b0416217a099c09d01fa1f1414080af01d2012c1f2815d00ce0ab4099850504ce006c42f886b0416218a00dc0af00960574033801b049a27ea00dc5d100360e9c2b680a702771dc438281a5108904ce426884b13422694233820b076a267a074c0db0eb102be0ae805e813f042c0de409d813e03f40ae8067015e1c4404e40af826602bc074821113f504ce59a8b19044e27ba074c20b015d037e4e489c70416273204fc3f107de0574033853709da14d42698511013e2ec406f82610381037e13e827b0d7605142bf85cc81af08e406d824481a7047c405409f8632057429a8c6703e901fe2e885cf0a9203bc12c403d81a601fc1088225165600f404f40d3807a01fc58a822b056a027e0a4813a80ff00f44f289ed0412035c15a404d8eba1d6c0028730807b00f4026814913fe00f4026822f02922cea026c30304be013411d89ec807b01fc06f80e9028204cc02a838918f2034c01e809f10aa08f2069c0d318f105064bd893d09da3362099c0e902662c040d98149161d04ce5d881330e22053c0b8413381d2037c07e8133007b00f459841339762310401781bb0ee20504115814a81d3037c4ed89f909da03a45d8831f136600bc4c681bb034a1dc2074c87100fe0e2400f83e5049e0a3c4f940df80be035c4f9814713d9035e0a489fe81a70f9400f40b18a2a05bc1c4884318ce2eda057cb2303de279a054c27d122e09ea046c08d0152279c10489ee815308ac1128b18811b2cbc4fb8211163d018e169806880b70ab40bf404d960e097c595401b80360c7a013c26f04fa0afa009c3a7012a06c4088841b1b4a02c413e400b9342267411689a48013014c02d4007800e06ac06b4007811a02dc0a48549007606ac004863101a6018c3888007009a0e34619828f06762dcc2dd86ad023202a4077813319362e843e28027004634fc0d780af052219ec48b87bd0026071a003c0630e22002431884f10356023405b8149007601ec0208bb1153a0e9c1f483f5000e14241da800b05321f1411482210f01018e004863109e206ac04680b7029200ec031807b00822ec45508a9d074e0fa41fa81a30da614241da80cd0afe0a640b3813f02da25dc13d818081a7037c0698063811a02dc0a4806281bf034c004863109e206ac05b814900f601045508a9d03460cd436980cd023213642bf85ed02ce1e343e987410f4a1af43ea40d3851e002431881ab011a02dc0a4803b01a6170c07480df009a0cec0548b2912ba0e340998c9b10ea2e82099c4670646094c1c88e6681d3) (ReplayFast.packedGroup 6 0x2c02387c5002e09ec090861701e604b200bc00f00420024009804500a2002c0a88047027e00fc00b832f177e00dc64d817b07fe0be42f68368807f0b1c13e80030c1a06a45ae4037804204fc163800f17c21bac60581b7007e033c0d4401787860434592852d002e0da406780371529011e0a8832b0a76345460c80ed0de5004e00480cd0319002602280210012004c06683290b99004e0098009008a00840a880810a6a314c00384ef09d606ec227888c8027003c0a480128013003c004800b0cda0134010800f00822ec402484f7027e0b1c02380cf04fa061a023c15118ca22345ae40458042003c2668593008e0114026800b00820126156831f040e059c09f4047801e14ac1968008808b14541e18b251882002c0474021804236f2021c0cd00b500fe5ae81d104fa0772007c00b001e00860668020801f019c007842f065e31f40a88081190a32a46a7803f148a326c1fe403f8b8606ec6de400f9a9e019c021803f0f8a087c1e18a9b048e08d42a1859317e60dec066813f001e033c13e87ad09b9003e1bd831304a2136403b810f05422a54515800f0f4a09ac13e80db025e29aa021cdf900ce01240c18061065609240a98124807f054c6f04039976208a4553402f88c6119422e83a30ab200bc039402d805e0682013ca051216023a010c18d0033019c009c00b011a0abc009801900422cd411589fa804306440a389ee803302341578013056227da009c19302de053a006c0670642004c00c805502a21c4c1c48c1b0b820ebc0068258803300641908027011d0066005801309da2d1c15687c5064208a40bf8007034d004e190800980160432001c18f0302145c00c80dd0026008402c8b8105d2000c05a836d1786162c4a5803b04b600246e24003803206040c780dd00422e0417480350026319c02c8139019a171c001802d0072026c5c84039831e319c0c08003007209c441687e11062075c4034039812a027a016c001005900d60528cf4805b021c16a802d04de07ec6d880d8805b099404f832b0126141409140218302063c00c80dd0026171c06680030786112c05280ab1c0e0084047809b000238e406c826f00da1dc2010c0190292004a00cc181031e1c7c2cd866d0016091a009c1810006063c28b85cd09d200e4009867500b5004e27480dd036a0f0c0098e070032026c10c80711b4d0066274800103b6369a00bc27d1c1a060200ac0790166017402289b68023000c0698011002e10bc633801500a60cbc0b98019005a0084560402d8632005a010c5a1126a0bfc03e401982a219cc005807a802b004400b8c67061a002c069803b002a007c0018011002e10bc560838902a21a5c17f84c50032008411589b1006a095c09583dd010a04fa010cab902ee05e200cc697028e06440bc4017802201545ca828b002e034c0a48040802f31e400880d30a2a210a008c1eb002e31e46438010802f034c0a481e3195e07ac069810d0b8a13b428881290a65003608a8117001a04fa008c1e300aa2e5465681108007006402c80150032148c01f800301120c3c01d4003807e00643368b810a460e2400f8047061e0c44001807f07c6032a001c043003219b4010852314ae234400180f5027d000e00c804706561f1433680030a4600840168059007e312c00b8311061e010c35081cb14ae234400f8019170219b4174852300b204fc073801107c632746038e6d02ae036c0fb8b52808f1f2c00c40438032016401f8c4b0a4600b4001815100aa00540218333017d010e00c8059007e312c291802d0cda0e2402a83670086105405c403f8032015402c8523005a2e540058c7d008100b6058868b061613a463c40218032008463380210032148c02a8c79172a13a433a84e9005a054402a80bf052e1ffa016c60300310086001801900b201540c78c4b18fa2e52001c0190006030a00cc1e30e3e07aa006c06f027a0a0400c80951c96024461a8d8501a205ac017802d0b76011c273800d008205242d88c27007e21ec0c88020807f044c0cb82bb007e2eb2006c019027a392c14080d11b0a02540b5806f012200bc016804f008e139c0898197186a00342748cd905fe05240d6823f0189013e0a88a9f08b20442023c09705890066140813d009e006404e8047046e302c2d3808a813b00641de804f0752321c088408f86fa030200cc04f07520e2402a8281027a05440f5888d03c2044c04e82370032317c02a804f075207ac09e828102a20e2444681e10226027411b80190cfe01040a480a30c160a0409e808f112e21ea051c149031a002200cc0e30a2a188400c810300810276171805303622eac045404f87120a0409e815118f2039401780bd111a0a0409e80e518f200bc05e8c0b009e011c1de828d013a03540a4810d0146095206acc7902de0fc443c88d301f222fa069c00b02dd02761de8281027a039463c802f017a302c0238151003e028c017813d013a043412a8158817b044c146870303aa02f400f408b85c60a0415d808b17c215844a78702801b0a0409e8151012a00346c280d1057600ac0b58be1005a16c42748601012e15dc2738b4d007e2e02068c13d012a08646c240c9855a002c05f40c398f222440fc40b98e22078c0e981ea802f041400b40af815e019c062816504ca08ac0f38278815f019c062816504ca08ac1f5885710b2))) (q (ReplayFast.packedGroup 5 0x7c0a880090b360134040800d0d12001c197832b18fa006a001c01f02a200242cd8001009a02040068003032e1a24003832f0656006c65480611a7e0a64012809a8007002400f81510b36000402680810142000c033800704da00f2001c003010e00242f0801f0b360004026800d065e0cac00987c504de2e4c09382a50f4a0b443ac4003803e00242cd8001009a04fa000c151000203340644001803e04fc0078009002a000c13d800103da1e9200ac59b02a202ac0148b991be5000e00f800f010e31b408a81510102005c2e380090b3631f4001801d051a00040ad8cdb1c0e00c40ff80bb0a12012c00a80ac8007003c0e18002802f007c004859b04c609bc09081fb05d2304c01a813f194a0b0c0008dae801f007c004859b0bc2003c131826f024207ec6098016801f007c0a880810b8e002401081850042021c00f81510102171c03580090bc2008c6af80270156003c001801304f9008e00f81510102171c035802118ce1ef400485e1023e0a0c13e832f0025008609f801f82a2028400481cf05aa0a046888b970f4a1d0405387d50fa609b4031401d8012166c0a88ca70ada39d200dc009019a166c0068ca70b960104003832f027e0004361802501e628b200bc13f0027021c06c400d8012166c006400f995a23fc06c827d04de027a006c10d07860834033400980120a0400680a70012003c16a8107001602843d287410faa1f4c10d82ab00d2026435a82ad00ca08043e287bd091e015a006c03b0032052400b806700120b5400d85c500261f14006822900be278400e801e8027019c0048021118a09ec090801304c90086033800917820084011812102c2319c132402384ba14f4308826f18a60992010c067022e09ec13e82eb055a245c3088c53083e023a00dc01700ce002408b810d0cda006c01088c505d602dc0b1841f015200ca010c06704f6048407d8165015e07bc4e5401b80ce043402082d50f8a08a402f801b003f1ef40038023033d006e0838117003e0f7418d82590329005e0338149002e1f14006822900be27843368c5b0a2a01040088038802f0024033814901d609ec09082650262004c00d8421023a005c5d88708802f041c08d815e8027171446c400f8106046400c400982a200840048055071215b45c48c77179a223400785d1019a04fa007c5930b8a314c1b9816e8013002c021800b0012003c0a880810b8a04341da866d0042170c14680410056004c0ba80390f89004e004800f02a202042e2810d076a19b401085c3051a00ac0228e27065e206c13e8bbf027e119c2ed801301e202a2009c2cd00ea17a40a682050425002600480830026) (q (ReplayFast.packedGroup 1 0x1e063801880031f540008007042a1e040f487cc800f1e94001c1f30003002c00880010012166c0a88003000e03dc6f98559008200b401783c4800f) (ReplayFast.packedGroup 0 0x30f4a004409e80010c76001400380c70319))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21896 : (runProg 6 (evenMask 217) (s21896,get4 s21896 0) p21896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h84 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have good : Claims4 f s21896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5440 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),Z6948,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2186 106),(R Z3023 u60 60)⟩,⟨⟨Z281,Z6038,Z281,Z281⟩,⟨(R u29 Z1473 29),(R Z7493 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u106 Z2362 106) 109),Z3339⟩,⟨⟨(R u12 Z574 12),Z6412,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1654 u88 88),(R Z7743 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2576 49),Z3816⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z6672 u64 64),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,Z1868,Z2786,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5650 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R Z7021 u64 64),Z1353,Z1353⟩,Z2230,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z340,Z6132,Z340,Z340⟩,⟨(R u93 Z1498 93),(R Z7543 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2421 109),Z3505⟩,⟨⟨(R Z695 u16 16),Z6508,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,Z7785,Z1765,Z1765⟩,(R u113 Z2616 113),Z3878⟩,⟨⟨(R Z1091 u81 81),(R Z6771 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1956,(R u103 Z2829 103),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5872 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1392,Z7181,Z1392,Z1392⟩,(R u106 Z2279 106),Z3237⟩,⟨⟨Z459,(R Z6232 u64 64),Z459,Z459⟩,⟨(R u93 Z1531 93),Z7616,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2482 u104 104),Z3635⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6560,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1820,(R Z7822 u64 64),Z1820,Z1820⟩,(R u113 Z2714 113),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R Z1147 u88 88),Z6813,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R u103 Z2025 103) u104 104),Z2867,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5996,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1412,Z7351,Z1412,Z1412⟩,(R u109 Z2324 109),Z3310⟩,⟨⟨Z550,Z6364,Z550,Z550⟩,⟨(R u93 Z1580 93),(R Z7705 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨Z981,(R Z6606 u104 104),Z981,Z981⟩,Z1836,Z2770,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),Z6849,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,(R u109 Z2122 109),Z2942,(R (R Z5145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,Z6982,Z1307,Z1307⟩,Z2197,Z3041⟩,⟨⟨Z291,Z6058,Z291,Z291⟩,⟨(R u93 Z1486 93),(R Z7500 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2383 45),Z3384⟩,⟨⟨(R u12 Z581 12),(R Z6420 u104 104),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1736 u33 33) u42 42),Z7752,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2586 49),Z3847⟩,⟨⟨(R u20 Z1004 20),(R Z6723 u104 104),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u109 (R u103 Z1899 103) 109),Z2805,(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5702 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1357,Z7066,Z1357,Z1357⟩,Z2237,(R Z3179 u64 64)⟩,⟨⟨(R u103 Z344 103),Z6180,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1502 29),Z7547,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2435,Z3572⟩,⟨⟨Z724,Z6518,Z724,Z724⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7797 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2649 u60 60),Z3882⟩,⟨⟨(R u24 Z1111 24),Z6793,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1969,(R u103 Z2833 103),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5962,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1396,Z7241,Z1396,Z1396⟩,(R u45 Z2312 45),Z3260⟩,⟨⟨(R u106 Z495 106),(R Z6264 u104 104),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1535 93),(R Z7629 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2496 49),Z3644⟩,⟨⟨Z883,(R Z6572 u104 104),Z883,Z883⟩,⟨Z1824,Z7844,Z1824,Z1824⟩,Z2734,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u24 Z1158 24),(R Z6831 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u103 Z2029 103),(R Z2888 u88 88),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z6004,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z7362 u104 104),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u45 Z2331 45),(R Z3315 u124 124)⟩,⟨⟨Z556,Z6376,Z556,Z556⟩,⟨(R u93 Z1590 93),Z7712,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2549 113),Z3762⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6616 u104 104),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1847,Z2774,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1208 20) 24),(R Z6856 u104 104),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,(R u106 Z2170 106),(R (R Z2972 u42 42) u60 60),(R (R Z5191 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5507 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1337,Z6994,Z1337,Z1337⟩,Z2212,Z3045⟩,⟨⟨(R Z295 u72 72),Z6074,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1490 93),(R Z7521 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3452⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6428,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1751,(R Z7769 u104 104),Z1751,Z1751⟩,(R u113 Z2602 113),Z3854⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z6753,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,(R u109 (R u103 Z1912 103) 109),Z2818,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5750 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,Z7138,Z1369,Z1369⟩,Z2241,Z3195⟩,⟨⟨(R u1 Z408 1),Z6192,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z7559,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2459 u16 16) u64 64),Z3613⟩,⟨⟨(R u80 Z755 80),(R Z6538 u104 104),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,(R Z7803 u104 104),Z1799,Z1799⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1131,Z6800,Z1131,Z1131⟩,Z1975,Z2843,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5976,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,Z7274,Z1403,Z1403⟩,(R u109 Z2316 109),Z3293⟩,⟨⟨(R u106 Z505 106),Z6286,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1556 29),Z7691,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2508 113),Z3672⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6580,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1828,Z2752,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z1190,(R Z6838 u64 64),Z1190,Z1190⟩,Z2047,(R (R Z2892 u88 88) u104 104),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z7371 u104 104),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u45 Z2338 45),Z3319⟩,⟨⟨(R Z560 u76 76),Z6384,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1594 93),(R Z7722 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2553 113),Z3767⟩,⟨⟨(R u20 Z992 20),(R (R Z6628 u64 64) u104 104),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1854,Z2778,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R u24 Z1216 24),Z6863,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u106 Z2177 106),Z2990,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5584 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,(R Z7011 u104 104),Z1345,Z1345⟩,Z2223,(R Z3049 u124 124)⟩,⟨⟨Z300,Z6084,Z300,Z300⟩,⟨(R u93 Z1494 93),(R Z7539 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2411 109),Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u106 Z1755 106),(R (R Z7775 u64 64) u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2612 113),Z3868⟩,⟨⟨(R u93 Z1076 93),(R Z6763 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1937,Z2822,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5783 u60 60) u124 124),Z88,Z88⟩,⟨Z1385,Z7165,Z1385,Z1385⟩,(R u12 Z2260 12),Z3209⟩,⟨⟨(R u65 Z446 65),Z6210,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),(R Z7606 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u80 Z2471 80),Z3619⟩,⟨⟨(R u80 Z807 80),Z6548,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u103 Z1810 103),(R Z7810 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z1143 u88 88),Z6809,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u103 Z2019 103),Z2852,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5988,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1408,Z7344,Z1408,Z1408⟩,(R u109 Z2320 109),Z3300⟩,⟨⟨(R u12 Z518 12),Z6352,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1566 29),Z7698,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3716⟩,⟨⟨(R u20 Z941 20),Z6596,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1832,Z2763,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩,⟨⟨(R Z1197 u88 88),Z6842,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 (R u106 Z2110 106) 109),(R u113 Z2928 113),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R Z6026 u64 64),Z244,Z244⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z7386,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2358 109),Z3327⟩,⟨⟨(R u12 Z567 12),(R Z6400 u64 64),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1638 80),Z7735,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2557 113),Z3794⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6654,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,Z1864,Z2782,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R Z1278 u17 17),Z6869,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u106 Z2182 106),Z2999,(R (R Z5310 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),Z6950,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2187 106),Z3025⟩,⟨⟨Z282,Z6046,Z282,Z282⟩,⟨(R u29 Z1483 29),Z7494,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2363 109),Z3341⟩,⟨⟨(R u12 Z575 12),Z6414,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1712,(R (R Z7747 u64 64) u104 104),Z1712,Z1712⟩,(R u49 Z2577 49),Z3820⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6682,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,(R Z1869 u104 104),Z2787,(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5660 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1354,Z7029,Z1354,Z1354⟩,Z2231,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z341 103),Z6148,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1499 93),(R Z7544 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3506⟩,⟨⟨(R u80 Z708 80),Z6510,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7786 u64 64),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2617 113),Z3879⟩,⟨⟨Z1095,Z6772,Z1095,Z1095⟩,Z1957,(R u103 Z2830 103),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5954,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1393,(R Z7187 u64 64),Z1393,Z1393⟩,(R (R Z2293 u76 76) u124 124),Z3242⟩,⟨⟨(R u12 Z471 12),Z6238,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1532 93),Z7618,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2490 49),Z3637⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6562,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1821,Z7825,Z1821,Z1821⟩,(R u113 Z2719 113),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z6817 u64 64),Z1148,Z1148⟩,(R (R u103 Z2026 103) u104 104),Z2868,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5998 u104 104),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1413,(R Z7352 u64 64),Z1413,Z1413⟩,(R u109 Z2325 109),(R Z3311 u124 124)⟩,⟨⟨Z551,(R Z6370 u104 104),Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z7706 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2527 49),Z3758⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6608 u104 104),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1837,Z2771,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u24 Z1203 24),Z6850,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2128 109),Z2946,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5478 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,(R Z6984 u104 104),Z1328,Z1328⟩,Z2198,Z3042⟩,⟨⟨Z292,Z6062,Z292,Z292⟩,⟨(R u93 Z1487 93),(R Z7514 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2385 45),Z3385⟩,⟨⟨(R u12 Z585 12),Z6422,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z7753 u64 64),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u49 Z2587 49),Z3848⟩,⟨⟨(R u20 Z1005 20),Z6724,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u109 Z1905 109),(R Z2810 u39 39),(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5705 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,(R Z7087 u104 104),Z1358,Z1358⟩,Z2238,(R Z3181 u64 64)⟩,⟨⟨(R u103 Z345 103),Z6182,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1503 29),Z7552,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2456 u64 64),Z3575⟩,⟨⟨(R Z746 u16 16),(R Z6530 u64 64),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1796 103),(R Z7798 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2660,Z3883⟩,⟨⟨Z1114,Z6795,Z1114,Z1114⟩,(R Z1971 u104 104),Z2835,(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5966,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1400,Z7244,Z1400,Z1400⟩,(R u109 Z2313 109),Z3261⟩,⟨⟨Z502,Z6270,Z502,Z502⟩,⟨(R u93 Z1536 93),Z7688,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3645⟩,⟨⟨Z926,Z6574,Z926,Z926⟩,⟨Z1825,Z7846,Z1825,Z1825⟩,Z2748,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z1167,Z6832,Z1167,Z1167⟩,Z2041,(R (R Z2889 u88 88) u104 104),(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z6006,Z194,Z194⟩,⟨(R u20 Z1424 20),Z7363,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2332 45),(R Z3316 u124 124)⟩,⟨⟨Z557,Z6378,Z557,Z557⟩,⟨(R u93 Z1591 93),Z7714,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2550 113),Z3763⟩,⟨⟨(R Z988 u81 81),(R Z6620 u104 104),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1848,Z2775,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u24 Z1210 24),(R Z6857 u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u106 Z2171 106),(R u106 Z2978 106),(R (R Z5219 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5508,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1341,Z7002,Z1341,Z1341⟩,Z2214,(R Z3046 u124 124)⟩,⟨⟨(R Z296 u72 72),Z6078,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1491 93),(R Z7523 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2398 45),Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6430,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u106 Z1752 106),(R Z7770 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2603 113),Z3856⟩,⟨⟨(R u20 Z1009 20),(R Z6756 u104 104),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1924,(R u103 Z2819 103),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5751 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1380,Z7143,Z1380,Z1380⟩,Z2242,Z3206⟩,⟨⟨(R u1 Z414 1),(R Z6202 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1508 29),(R Z7580 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2460 u16 16) u64 64),Z3614⟩,⟨⟨(R u80 Z758 80),(R Z6540 u104 104),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1800,(R Z7804 u104 104),Z1800,Z1800⟩,(R Z2677 u84 84),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1139,Z6801,Z1139,Z1139⟩,(R Z1976 u104 104),(R u24 Z2844 24),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,(R Z7277 u64 64),Z1404,Z1404⟩,(R u109 Z2317 109),Z3294⟩,⟨⟨(R Z506 u76 76),(R Z6290 u64 64),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1557 29),Z7692,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2511 113),Z3689⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6584,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1829,Z2754,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z1193,Z6839,Z1193,Z1193⟩,(R (R Z2053 u8 8) u39 39),(R u49 Z2895 49),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6014,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1440,(R Z7375 u104 104),Z1440,Z1440⟩,(R u45 Z2339 45),Z3321⟩,⟨⟨(R Z561 u76 76),Z6386,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1595 93),Z7725,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2554 113),Z3769⟩,⟨⟨(R u20 Z993 20),Z6630,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1858,Z2779,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1219 20) 24),Z6864,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,(R u106 Z2178 106),(R u106 Z2991 106),(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5595 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1347,(R (R Z7015 u64 64) u104 104),Z1347,Z1347⟩,Z2224,(R Z3050 u124 124)⟩,⟨⟨(R Z321 u8 8),Z6086,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1495 93),(R Z7540 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2412 109),Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u106 Z1756 106),Z7776,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2613 113),Z3873⟩,⟨⟨(R u93 Z1077 93),Z6768,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1940,(R u103 Z2823 103),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5857 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,(R Z7169 u64 64),Z1388,Z1388⟩,(R u106 Z2269 106),Z3211⟩,⟨⟨(R u65 Z447 65),Z6212,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),(R (R Z7611 u64 64) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2473,Z3620⟩,⟨⟨(R u80 Z813 80),Z6550,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1815 u97 97),(R (R Z7811 u64 64) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2682 49),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R Z1144 u88 88),(R Z6810 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u103 Z2021 103),(R u24 Z2853 24),(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5990,Z141,Z141⟩,⟨Z1409,(R Z7345 u104 104),Z1409,Z1409⟩,(R u109 Z2321 109),Z3304⟩,⟨⟨(R u12 Z519 12),Z6358,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1567 29),Z7699,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2522,Z3719⟩,⟨⟨(R Z962 u17 17),(R Z6600 u64 64),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1833,Z2764,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R Z1198 u88 88),Z6843,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 (R u106 Z2115 106) 109),(R u113 Z2933 113),Z5071⟩⟩,⟨⟨⟨Z247,(R Z6028 u64 64),Z247,Z247⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z7390,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u109 Z2359 109),Z3331⟩,⟨⟨(R u12 Z568 12),Z6406,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u80 Z1642 80),(R Z7740 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨(R u20 Z997 20),Z6656,(R u20 Z997 20),(R u20 Z997 20)⟩,(R Z1865 u104 104),Z2783,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),(R Z6873 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2183 106),Z3011,(R (R Z5311 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5451 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1299 93),(R Z6951 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u106 Z2188 106),Z3037⟩,⟨⟨Z283,Z6048,Z283,Z283⟩,⟨(R u93 Z1484 93),Z7495,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2364 109),Z3375⟩,⟨⟨(R u12 Z579 12),Z6416,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1733 u33 33) u42 42),Z7748,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2578 49),Z3821⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6684,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,(R Z1870 u104 104),Z2796,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,Z7059,Z1355,Z1355⟩,Z2235,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z342 103),Z6150,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1500,(R (R Z7545 u64 64) u104 104),Z1500,Z1500⟩,(R u109 (R u103 Z2423 103) 109),Z3559⟩,⟨⟨(R u80 Z712 80),Z6512,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7789,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2628,Z3880⟩,⟨⟨(R u24 Z1107 24),Z6773,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z1967,Z2831,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5956,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,(R Z7207 u104 104),Z1394,Z1394⟩,(R u45 Z2297 45),Z3243⟩,⟨⟨Z491,Z6254,Z491,Z491⟩,⟨(R u93 Z1533 93),(R Z7622 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2492 49),Z3639⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z6566 u64 64),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1822,Z7833,Z1822,Z1822⟩,(R u113 Z2720 113),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u24 Z1154 24),Z6829,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R (R u103 Z2027 103) u104 104),Z2871,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z6000 u104 104),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u12 Z1416 12),(R Z7354 u104 104),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2326 109),(R Z3312 u124 124)⟩,⟨⟨Z554,(R Z6372 u104 104),Z554,Z554⟩,⟨(R u93 Z1582 93),(R Z7707 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2528 49),Z3759⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6610 u104 104),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1838,Z2772,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u24 Z1205 24),Z6851,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u106 Z2164 106),(R (R Z2969 u42 42) u60 60),Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5503 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1335,Z6985,Z1335,Z1335⟩,Z2199,Z3043⟩,⟨⟨Z293,(R Z6070 u104 104),Z293,Z293⟩,⟨(R u93 Z1488 93),Z7516,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2386 45),Z3434⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6424,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u106 Z1749 106),Z7761,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2589 49),Z3850⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6726,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,(R u109 Z1906 109),(R u103 Z2816 103),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5722 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1359,Z7100,Z1359,Z1359⟩,Z2239,(R Z3182 u64 64)⟩,⟨⟨(R u103 Z346 103),Z6184,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1504 29),Z7553,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2457 u16 16),Z3589⟩,⟨⟨(R Z747 u16 16),(R Z6532 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1797 103),(R Z7801 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2666,Z3885⟩,⟨⟨Z1127,(R Z6798 u104 104),Z1127,Z1127⟩,(R Z1972 u104 104),Z2840,(R (R Z4862 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5968,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1401,(R Z7247 u64 64),Z1401,Z1401⟩,(R u109 Z2314 109),Z3263⟩,⟨⟨(R u106 Z503 106),Z6272,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1554 29),(R Z7689 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨Z927,Z6576,Z927,Z927⟩,Z1826,Z2749,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1186,Z6833,Z1186,Z1186⟩,Z2042,(R (R Z2890 u88 88) u104 104),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6008,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u12 Z1425 12),Z7364,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2333 45),Z3317⟩,⟨⟨Z558,Z6380,Z558,Z558⟩,⟨(R u93 Z1592 93),Z7716,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2551 113),Z3764⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z6624 u104 104),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,Z1852,Z2776,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1212 20) 24),(R Z6858 u104 104),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,(R u106 Z2174 106),(R u106 Z2982 106),Z5248⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5529 u60 60) u124 124),Z35,Z35⟩,⟨Z1342,Z7004,Z1342,Z1342⟩,Z2217,(R Z3047 u124 124)⟩,⟨⟨(R Z297 u72 72),Z6080,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1492 93),(R Z7531 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),Z3458⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6436,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u106 Z1753 106),(R Z7771 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2604 113),Z3861⟩,⟨⟨(R u29 Z1044 29),Z6757,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1934,Z2820,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,Z7154,Z1383,Z1383⟩,(R u12 Z2249 12),Z3207⟩,⟨⟨(R u65 Z434 65),(R Z6204 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),Z7582,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2461 u16 16) u64 64),Z3615⟩,⟨⟨Z776,Z6542,Z776,Z776⟩,⟨(R u103 Z1808 103),(R (R Z7807 u64 64) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1140,(R Z6805 u64 64),Z1140,Z1140⟩,(R u103 Z2015 103),(R u24 Z2847 24),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,Z7285,Z1406,Z1406⟩,(R u109 Z2318 109),Z3298⟩,⟨⟨Z512,(R Z6292 u64 64),Z512,Z512⟩,⟨(R u29 Z1564 29),(R Z7696 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2512 113),Z3690⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6588,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1830,Z2757,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z1195 u88 88),(R Z6840 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R Z2055 u8 8) u39 39),(R u113 Z2921 113),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z7377,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 (R u106 Z2356 106) 109),Z3325⟩,⟨⟨(R Z562 u76 76),Z6396,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,(R Z7733 u104 104),Z1606,Z1606⟩,(R u113 Z2555 113),Z3771⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z6638,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,Z1859,Z2780,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1254,Z6865,Z1254,Z1254⟩,(R u106 Z2179 106),(R u106 Z2992 106),(R (R Z5307 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5605 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1348,Z7016,Z1348,Z1348⟩,Z2225,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z6098 u64 64),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1496 93),(R Z7541 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3465⟩,⟨⟨Z671,Z6500,Z671,Z671⟩,⟨(R u106 Z1758 106),Z7777,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2614 113),Z3874⟩,⟨⟨(R u93 Z1082 93),Z6769,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1943,(R u103 Z2827 103),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5869 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1390,Z7177,Z1390,Z1390⟩,(R u106 Z2270 106),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z452 65),Z6218,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1529 93),Z7612,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u80 Z2477 80),Z3632⟩,⟨⟨(R u80 Z819 80),Z6552,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1818,Z7818,Z1818,Z1818⟩,(R u113 Z2708 113),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z1145 u88 88),Z6811,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u103 Z2022 103),(R u24 Z2856 24),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z5992,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1410,Z7346,Z1410,Z1410⟩,(R u109 Z2322 109),Z3305⟩,⟨⟨(R u12 Z522 12),Z6360,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1568 29),Z7703,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2523 49),Z3722⟩,⟨⟨Z979,(R Z6602 u104 104),Z979,Z979⟩,Z1834,Z2768,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z1199 u88 88),(R Z6847 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 (R u106 Z2116 106) 109),(R u113 Z2934 113),Z5092⟩⟩,⟨⟨⟨Z267,Z6032,Z267,Z267⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z7397 u64 64),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u109 (R u106 Z2360 106) 109),Z3333⟩,⟨⟨(R u12 Z569 12),Z6408,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u80 Z1648 80),(R Z7741 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2574,Z3811⟩,⟨⟨(R u20 Z998 20),Z6658,(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z1866 u104 104),Z2784,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6876,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2184 106),Z3016,(R (R Z5428 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5461 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1304 u81 81),Z6952,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2189,Z3038⟩,⟨⟨Z290,Z6050,Z290,Z290⟩,⟨(R u93 Z1485 93),Z7496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2365 109),Z3382⟩,⟨⟨(R u12 Z580 12),(R Z6418 u104 104),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1735 u33 33),Z7749,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2579 49),Z3823⟩,⟨⟨(R u20 Z1003 20),Z6721,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1871,Z2802,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1356,Z7061,Z1356,Z1356⟩,Z2236,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z343,Z6178,Z343,Z343⟩,⟨(R u29 Z1501 29),Z7546,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2424 109),Z3564⟩,⟨⟨Z722,Z6514,Z722,Z722⟩,⟨(R Z1789 u33 33),(R Z7790 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u20 Z2647 20),Z3881⟩,⟨⟨(R u24 Z1108 24),(R Z6778 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z1968,(R u103 Z2832 103),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5958,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,Z7239,Z1395,Z1395⟩,(R u45 Z2298 45),Z3259⟩,⟨⟨(R u106 Z492 106),(R Z6262 u104 104),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1534 93),Z7625,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2495 49),Z3642⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z6570 u104 104),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1823,Z7835,Z1823,Z1823⟩,Z2731,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u24 Z1155 24),Z6830,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R (R u103 Z2028 103) u104 104),Z2877,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6002,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u12 Z1419 12),Z7356,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2328 109),(R Z3313 u124 124)⟩,⟨⟨Z555,Z6374,Z555,Z555⟩,⟨(R u93 Z1583 93),(R (R Z7711 u64 64) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2530 49),Z3760⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6612 u104 104),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1846,Z2773,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),(R Z6855 u64 64),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,(R u106 Z2165 106),(R (R Z2970 u42 42) u60 60),(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5506 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1336,Z6987,Z1336,Z1336⟩,Z2209,Z3044⟩,⟨⟨(R Z294 u72 72),(R Z6072 u104 104),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1489 93),Z7517,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2394 45),Z3451⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6426,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1750,(R Z7762 u64 64),Z1750,Z1750⟩,(R u49 Z2591 49),Z3853⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6748,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,(R u109 (R u103 Z1911 103) 109),Z2817,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5740 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z7106 u64 64),Z1360,Z1360⟩,Z2240,Z3183⟩,⟨⟨(R Z347 u72 72),Z6190,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1506 29),(R Z7556 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2458 u16 16) u64 64),Z3596⟩,⟨⟨(R Z748 u16 16),Z6536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1798 103),(R (R Z7802 u64 64) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2675 u124 124),Z3886⟩,⟨⟨Z1128,Z6799,Z1128,Z1128⟩,(R Z1974 u104 104),Z2841,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5974,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1402,(R Z7265 u104 104),Z1402,Z1402⟩,(R u109 Z2315 109),Z3292⟩,⟨⟨(R u106 Z504 106),Z6278,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1555 29),Z7690,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2507 113),Z3651⟩,⟨⟨Z928,Z6578,Z928,Z928⟩,Z1827,Z2750,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z1187,Z6835,Z1187,Z1187⟩,Z2044,(R (R Z2891 u88 88) u104 104),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z7370 u104 104),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u45 Z2337 45),Z3318⟩,⟨⟨(R Z559 u76 76),Z6382,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),(R Z7717 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2552 113),Z3765⟩,⟨⟨(R u20 Z991 20),(R (R Z6626 u64 64) u104 104),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1853,Z2777,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1214 20) 24),(R (R Z6862 u64 64) u104 104),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,(R u106 Z2176 106),(R u106 Z2989 106),(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5542,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,(R Z7009 u104 104),Z1343,Z1343⟩,Z2220,(R Z3048 u124 124)⟩,⟨⟨(R Z299 u72 72),Z6082,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1493 93),Z7534,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6448 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,(R Z7774 u104 104),Z1754,Z1754⟩,(R u113 Z2605 113),Z3866⟩,⟨⟨(R u93 Z1070 93),Z6760,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1936,(R u103 Z2821 103),(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z5776 u60 60) u124 124),Z87,Z87⟩,⟨Z1384,Z7156,Z1384,Z1384⟩,(R u12 Z2251 12),Z3208⟩,⟨⟨(R u65 Z440 65),Z6206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1510 29),(R Z7587 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u80 Z2468 80),Z3618⟩,⟨⟨(R u80 Z806 80),Z6546,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u103 Z1809 103),(R Z7808 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2679 u84 84) u124 124),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z1142 u88 88),Z6807,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u103 Z2016 103),(R u24 Z2850 24),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5986,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,(R Z7312 u104 104),Z1407,Z1407⟩,(R u109 Z2319 109),Z3299⟩,⟨⟨(R u12 Z513 12),Z6350,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1565 29),(R Z7697 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113),Z3691⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6592,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1831,Z2762,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z1196 u88 88),Z6841,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2083,(R u113 Z2927 113),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z7382 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2357 109),Z3326⟩,⟨⟨(R Z563 u76 76),(R Z6398 u64 64),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7734,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3793⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z6650 u64 64),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,Z1860,Z2781,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),(R Z6868 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u106 Z2180 106),(R Z2994 u124 124),Z5309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1349,Z7017,Z1349,Z1349⟩,Z2229,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z6126,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1497 93),(R Z7542 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2420 109),Z3501⟩,⟨⟨(R Z694 u16 16),(R Z6504 u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1761 u97 97),(R Z7781 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2615 113),Z3875⟩,⟨⟨(R u93 Z1083 93),Z6770,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1948,Z2828,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5870 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1391,(R Z7180 u104 104),Z1391,Z1391⟩,Z2273,(R Z3235 u64 64)⟩,⟨⟨Z455,(R Z6230 u64 64),Z455,Z455⟩,⟨(R u93 Z1530 93),Z7614,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u80 Z2480 80),Z3633⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6554,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1819,Z7821,Z1819,Z1819⟩,(R u113 Z2713 113),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1146,Z6812,Z1146,Z1146⟩,(R (R u103 Z2024 103) u104 104),(R u24 Z2859 24),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5994,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1411,Z7347,Z1411,Z1411⟩,(R u109 Z2323 109),Z3306⟩,⟨⟨Z531,Z6362,Z531,Z531⟩,⟨(R u29 Z1569 29),(R Z7704 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2524 49),Z3733⟩,⟨⟨Z980,(R Z6604 u104 104),Z980,Z980⟩,Z1835,Z2769,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1200,(R Z6848 u104 104),Z1200,Z1200⟩,(R u109 Z2121 109),(R u113 Z2939 113),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6034,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1468 29),Z7490,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 (R u106 Z2361 106) 109),Z3337⟩,⟨⟨(R u12 Z573 12),Z6410,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u80 Z1651 80),(R Z7742 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2575,Z3813⟩,⟨⟨(R u20 Z999 20),Z6660,(R u20 Z999 20),(R u20 Z999 20)⟩,(R Z1867 u104 104),Z2785,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),(R Z6877 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 Z2185 106),Z3018,Z5433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21896 ok21896)
