import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 882796791798988838) (lf 57349)) (node (lf 1400995) (lf 900812294115098664) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 123156577386536) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 137998776270870) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188972292462395396) (lf 3539297) (lf 1108019656671527000) (lf 1188972292462395396)) (node (lf 128104447385737) (lf 1144052853481914492) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 116559910174766) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 17181139000) (lf 15906726061) (lf 15906726061))) (node (node (lf 1215997189164187654) (lf 1179715) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362461229) (lf 9298113862040845713436) (lf 4362461229) (lf 4362461229)) (node (lf 121510330671253) (lf 9371900858127027437632) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965446) (lf 918839882200670272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220062870) (lf 9371864810638310735902) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 1130538755527983112) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 140747018272782) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1204357) (lf 3211577) (lf 107758045659192) (lf 1204357)) (node (lf 6641602578041397330052) (lf 810743600102408238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 98967589650476) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 90170356006948) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (node (lf 11745452171) (lf 6420223628153316507676) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 16845045840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 92369580261406) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 139651399532616) (lf 16577650899) (lf 16577650899)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237129) (lf 1008918477656555596) (lf 1237129) (lf 1237129)) (node (lf 1548467) (lf 7084324435803647606824) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 137998105247756) (lf 1827031) (lf 1827031)) (node (lf 3449251) (lf 1107966880113164308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 107758045757508) (lf 4630618117)) (node (lf 127005875314855) (lf 1144013271063314484) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 9298077842039919706156) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 91269867438118) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 9297933718055750565916) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958091) (lf 9372080995515052818484) (lf 1958091) (lf 1958091)) (node (lf 16040943791) (lf 138004682096728) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 1144006675268616232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 95668115193886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608356753915930) (lf 123159664394326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 9076861008551869251592) (lf 1040507) (lf 1040507))) (node (node (lf 10537312397) (lf 17046683715) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 9297942731852075089960) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 85221681266702) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 127550328864848) (lf 1006706695)) (node (lf 31338833174537) (lf 954873081829687368) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892487) (lf 9371765740242601426990) (lf 1892487) (lf 1892487)) (node (lf 7449960523) (lf 140748629696550) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 7379562406379015110684) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 9371954895824997842998) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474325) (lf 1135002774548742190) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 85221278416904) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 882782498147827724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843359) (lf 756691608480841758) (lf 1843359) (lf 1843359)) (node (lf 12684992669) (lf 7527172394363048755240) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 85222083919892) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1098968476817162276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548869) (lf 3457327) (lf 1062940778772955174) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1134999474738790440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 139649252048936) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1130533258909286422) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989886728839172) (lf 3260771) (lf 9076897090125446414440) (lf 1188989886728839172)) (node (lf 1044928033423917192) (lf 6641539521041959993372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5167996939) (lf 9298167915131978907694) (lf 5167996939) (lf 5167996939)) (node (lf 16980484325) (lf 107762542116932) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956875) (lf 139647641436227) (lf 9731956875) (lf 9731956875)) (node (lf 167128854790184) (lf 9371909845535072895004) (lf 167128854790184) (lf 167128854790184)) (node (lf 1098999269653364884) (lf 9371909865326282195008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 747672310840082440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546503) (lf 1008911876090232867) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 117658348077086) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 698139315498287116) (lf 16980353181) (lf 16980353181)) (node (lf 1157564759124213952) (lf 9076861011850404134926) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1335431) (lf 3391803) (lf 5906235448) (lf 1335431)) (node (lf 8412526040113556504708) (lf 918829991159496750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 90168208588836) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 7822176177757792567324) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 7822320306140008218676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648386740300070958) (lf 138004547862608) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 9731956873) (lf 10940039198) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 6641602572536254922782) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650839) (lf 117661435084876) (lf 16577650839) (lf 16577650839)) (node (lf 135805995245751) (lf 74772696924168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 237595) (lf 1144026466477916236) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 7895981175048344272936) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1130533258238197772) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 738672807629848598) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 1107993268392165444) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 954863186225037366) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026937276964864197) (lf 9298122878036193493036) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 13282128667113555558440) (lf 91269867634726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304812884109) (lf 6715425576528734748700) (lf 130304812884109) (lf 130304812884109)) (node (lf 1958031) (lf 8265006136212335362102) (lf 1958031) (lf 1958031)) (node (lf 16040960233) (lf 17181139032) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465157) (lf 810742495423397932) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 7084360459103108497438) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 139653010145376) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 738667308461096972) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 756690508969213980) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1062934733740933134) (lf 827427) (lf 827427)) (node (lf 3277077) (lf 90165322645540) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3293529) (lf 1062977062656868432) (lf 2617368583)) (node (lf 2751766537) (lf 954875280852942924) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 10402529336) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 92368640958504) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 8265006121918684200988) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1130538762238869612) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 7527136360068471586846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 85221278613512) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 1044912086343876620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12953297041) (lf 819742003264143390) (lf 12953297041) (lf 12953297041)) (node (lf 1564735) (lf 9298059825442386935848) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130531059751780372) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1062939679261392932) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 1071947978161979430) (lf 155659)) (node (lf 99517413531813) (lf 819749699845537836) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 7379481350381815316524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 140754333909014) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520455) (lf 3211625) (lf 1153056760375722092) (lf 11342520455)) (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 7822239241346715402292) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 1062957274601717828) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671497359) (lf 783715955829489692) (lf 10671497359) (lf 10671497359)) (node (lf 3691421747) (lf 9372080982320913285148) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 138551351017536) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 882780298319167496) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 1405158271937331240) (lf 9298167906335885885470) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8523620447) (lf 747682759690207244) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 7231862348601457147924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 729663413244969092) (lf 3375425) (lf 127550328864824) (lf 729663413244969092)) (node (lf 88859811120685952419553314) (lf 1144009972528431150) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926090784102505085681668) (lf 105564659515436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 9297915703657241051164) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 112162266251316) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 138005219033168) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 7895981169550786134046) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287332425) (lf 139651667968076) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 140746615816200) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 1144030862041055299) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 9371720700947792756776) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1107970729880502284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 1107967979624792086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1098986069003272260) (lf 10000375941)) (node (lf 1384489) (lf 900825488254632000) (lf 1384489) (lf 1384489)) (node (lf 1026937276964839556) (lf 138550008840236) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257833) (lf 1044926383417786406) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 9371756723147742019612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 184724396580940) (lf 7896107283534492270646) (lf 184724396580940) (lf 184724396580940)) (node (lf 140753462198504) (lf 1130533264412213352) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10537312403) (lf 900814488306475052) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675319574692) (lf 7896017198347805163550) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 1130480481410842632) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 8707601870102859120652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 819740903752515612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 140747891392526) (lf 942187) (lf 942187)) (node (lf 3293463) (lf 140748494667812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3473755) (lf 1108019656671526992) (lf 1122439)) (node (lf 57727112224777) (lf 14228258900) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 7822320302841473335342) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 127553751547960) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046280383705464964) (lf 95668451541038) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 109961632350236) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 7822338327135587500096) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 7231754255613330292744) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957683957892) (lf 1144013269854871604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 1044920334828765192) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 9076861010750892507148) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880251736208) (lf 954849992085504030) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523358271) (lf 112161460944936) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1153049058962374692) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1153049059096592422) (lf 548883)) (node (lf 125906229469349) (lf 954857688666898476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 137999715598372) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499205) (lf 3342697) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 86871887822876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 1144003926019784732) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 7084306415907579953182) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856315822162) (lf 116561655005256) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69826975162455) (lf 1062924286098341896) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782210711) (lf 13423108168) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 9372080983420424912926) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 882790748511567884) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 882786896194338836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1108013059601662008) (lf 2483101701)) (node (lf 100617059377319) (lf 918833289694380084) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 7822320301741961707564) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023655) (lf 1130534359360454692) (lf 2023655) (lf 2023655))) (node (node (lf 11476770955) (lf 3162487) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 117659824472116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 138004279394392) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 864783498371137576) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7379481342685233922078) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 9371954912317672259668) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 140746615881736) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164980977407000588) (lf 15033172035) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 7527055300772736909352) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 747682759824424974) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244301) (lf 747687701855387684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 9003074065242245660740) (lf 13221666949)) (node (lf 57727112241189) (lf 12886081600) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909065) (lf 7379517380278345973806) (lf 15503909065) (lf 15503909065)) (node (lf 15638012073) (lf 1071947981182058534) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468903) (lf 7896026204447548293148) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 116560447045686) (lf 5839167571) (lf 5839167571)) (node (lf 17181819112) (lf 1130538761970434152) (lf 17181819112) (lf 17181819112))) (node (node (lf 117108525670547) (lf 1135001672419213347) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319459988) (lf 9371756724247253647390) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 738675560167014408) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 76971183112204) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140077751713934) (lf 1008892088102420508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 100066832859176) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 85222083723284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 90165859713060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1099005860212703320) (lf 11208417415)) (node (lf 57728185999369) (lf 15033565280) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 8265060175009817395246) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429720636300764741676) (lf 130852286480440) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 105564056191040) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 112160655638556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 7896161332227578953792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 7231862342004387381256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238650327047) (lf 12214362166) (lf 30238650327047) (lf 30238650327047)) (node (lf 855784546461073558) (lf 7822338308443889827870) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 1071941932593037320) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 738668409583337486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 774711504548495400) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 116559507521576) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1130494776001740822) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 91264834273318) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 8560172046994641551398) (lf 90117)) (node (lf 1466531) (lf 918826692624613416) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 137998776336406) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3162467) (lf 140753863868504) (lf 9740205152082650513412)) (node (lf 92919873962120) (lf 6198817663272125448220) (lf 92919873962120) (lf 92919873962120)) (node (lf 127556839309448) (lf 8265105211006091182126) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127639757) (lf 17181925432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215997190170861578) (lf 138548129792035) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 4362461225) (lf 9371900838335818137628) (lf 4362461225) (lf 4362461225)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 747672308692598792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 954868679756505152) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 140747891343368) (lf 14832803997) (lf 14832803997)) (node (lf 17249050849) (lf 1071934784022380558) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335429) (lf 3277113) (lf 1044942872669356088) (lf 1335429)) (node (lf 8412526040113757855906) (lf 819750799357165614) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 90168208523300) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (node (lf 15772016811) (lf 6641584557038233780252) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 127553751547984) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6420178585566483398790) (lf 864777994370547742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 9297915704756752678942) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 8265096220299510841420) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086115580952630) (lf 8707745983091911983112) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1220745) (lf 13690830883) (lf 1220745) (lf 1220745)) (node (lf 1548459) (lf 7379472340983537303592) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 1044920335097200652) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 9076861015148939018260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1044942872669454404) (lf 2483200005)) (node (lf 100617059360903) (lf 864791193677463606) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 9371864818334892130348) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 137999849816102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9371720694350722990108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663119) (lf 7379562420672666271798) (lf 1663119) (lf 1663119)) (node (lf 17114718439) (lf 138005084799064) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 1144006672785104936) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9297942726354516951070) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 138552827412566) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 1153055654153191432) (lf 2072827) (lf 2072827))) (node (node (lf 14832345229) (lf 1144052854756982908) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 9371729708147047514152) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 137998239399950) (lf 876645) (lf 876645)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 129749620555856) (lf 1543577607)) (node (lf 57728185999399) (lf 13422952520) (lf 57728185999399) (lf 57728185999399)) (node (lf 126458200129670) (lf 7822284274044454305838) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040960235) (lf 140754334040102) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 89620802043934) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 7527136358968959959068) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 138550679928886) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1108015258624950299) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 864790088797028387) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508519) (lf 9297978755151535980574) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 137997836550152) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 882782498684698636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286289) (lf 774706006990356510) (lf 1286289) (lf 1286289)) (node (lf 16980091053) (lf 7822320299542938452008) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 137998642053140) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1107975676206120996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 1071947978161913894) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1144006673993547816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1130534358420930582) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907719) (lf 3309923) (lf 1153055660595642472) (lf 9731907719)) (node (lf 127554691580040) (lf 6715326497336932417564) (lf 127554691580040) (lf 127554691580040)) (node (lf 12175328511995280900106) (lf 9371954891426951331886) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906676941) (lf 138001863344196) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387271) (lf 734173611149213724) (lf 96216999387271) (lf 96216999387271)) (node (lf 167130062766120) (lf 123155772080156) (lf 167130062766120) (lf 167130062766120)) (node (lf 1098995421161226388) (lf 123158187999296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542185) (lf 9298122870339612098590) (lf 35737953542185) (lf 35737953542185)) (node (lf 9298167940976408625308) (lf 1130484879725854732) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3162371) (lf 1153052356020912142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3506491) (lf 127550328799288) (lf 1204363)) (node (lf 1368103) (lf 954858788178526254) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 100067101294636) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 137999715860516) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 7895963154052764991516) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 109963242962996) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 130852286480464) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731940489) (lf 10603749406) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 7084324430306089467934) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 123158993305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323415) (lf 1044909887320621064) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 1144026463994478659) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 8264916056523206393896) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1071941932861472780) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 140750642348100) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 12214992950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284611965060) (lf 123156845821996) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621353597059530792) (lf 137999850012710) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 7084360458003596869660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 105565330604086) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248936173) (lf 17180876888) (lf 17248936173) (lf 17248936173))) (node (node (lf 46731190509573) (lf 819749701120606252) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460773) (lf 7379508364282998194206) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 9372081019704308629600) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 7231862344203410636812) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 774704907478728732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 98967321215016) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1130533258372415502) (lf 876647) (lf 876647)) (node (lf 3162391) (lf 90165859516452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3342681) (lf 1099005860212703312) (lf 2617434119)) (node (lf 7046766629) (lf 13691387980) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 9298023799943902789678) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 16844980280) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 94567664025635) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 105563585773596) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 109964048269376) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 140754334613612) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 1135006073083625524) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 7822284265248361283614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 137997836746760) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1062926485121794060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581201) (lf 864777999537930270) (lf 1581201) (lf 1581201)) (node (lf 4362592311) (lf 9371846801737359360040) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1062934734143586324) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1098968476817227812) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3195187) (lf 1107976775717814310) (lf 286731)) (node (lf 95119098552453) (lf 864785696119324716) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3228009) (lf 13490004103) (lf 13490004103)) (node (lf 3020251147) (lf 7822131141761518780444) (lf 3020251147) (lf 3020251147)) (node (lf 1925323) (lf 7896026217641687826484) (lf 1925323) (lf 1925323)) (node (lf 15906480301) (lf 1130533261996294212) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745239183) (lf 864780749122306076) (lf 11745239183) (lf 11745239183)) (node (lf 3557187603) (lf 6346436652957855711262) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587159) (lf 139650862661696) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041811574325428) (lf 74772159856648) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429905047) (lf 1135012667535679552) (lf 14429905047) (lf 14429905047)) (node (lf 516157) (lf 9371954882630858309662) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 1130494775330652172) (lf 6510338079) (lf 6510338079)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3408193) (lf 129749620555832) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 819754097892048948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9298023798844391161900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1062939680268189732) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 3195253) (lf 5033287691) (lf 5033287691)) (node (lf 3020201997) (lf 9371702679952213475356) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 116560312827956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958119) (lf 17181139024) (lf 1958119) (lf 1958119))) (node (node (lf 3422724115) (lf 774711499381112872) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977364) (lf 9372081008709192351820) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1144050111280365782) (lf 1044909887320686600) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269899) (lf 14362632278) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 6715398561528040243240) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 140747891376140) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 9076843001849941131286) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 140750642413636) (lf 11074117765)) (node (lf 2751782949) (lf 918839886764146752) (lf 2751782949) (lf 2751782949)) (node (lf 1761481) (lf 139649520484396) (lf 1761481) (lf 1761481)) (node (lf 15638241481) (lf 1130531060959739942) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7084369465202851627036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184724396580936) (lf 109963377180726) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753462198504) (lf 1071984265065775208) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12147925139) (lf 918828892922937388) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 8264952079822667284510) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 698136016694919176) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 1153011673955860492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777367054) (lf 864776900026302492) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389107741) (lf 7527091329569755938856) (lf 8389107741) (lf 8389107741)) (node (lf 876611) (lf 738675560972320788) (lf 876611) (lf 876611)) (node (lf 3326231) (lf 882795692287361060) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 140753863868496) (lf 10134610055)) (node (lf 3825541129) (lf 1135023663994601556) (lf 3825541129) (lf 3825541129)) (node (lf 57730333810761) (lf 7896107279136445759534) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792429645) (lf 138004279394360) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7527046286980976582794) (lf 100065222246435) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 9371846795140289593372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 112163071557696) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 630578720528236552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 864791188308672547) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9298023791147809767454) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 1153055654421626892) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 10604380190) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 9298077839840896450600) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 140747891441684) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 9076861023945032040484) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 9076861025044543668262) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 11543904300) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 7379508371979579588652) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342520453) (lf 3195245) (lf 11342520453) (lf 11342520453)) (node (lf 11745468587) (lf 9297870667660967264284) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 7822284277342989189172) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 140750642962500) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 756694358199435294) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 7822176178857304195102) (lf 12148170899) (lf 12148170899)) (node (lf 12617996333166656897046) (lf 117661166649416) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69826975031351) (lf 140746615619592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 6420241649148895789096) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 85221547048972) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 140753058463800) (lf 4630585349)) (node (lf 96218610196615) (lf 954862086713409588) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 109962706092076) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3211639) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 123157382692916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958063) (lf 129752774836312) (lf 1958063) (lf 1958063))) (node (node (lf 14161191059) (lf 11275624488) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 7527055295275178770462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778323) (lf 138552693194836) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 8707908112678497615880) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 7895990182247599030312) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 137998239203342) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9076861041537218084932) (lf 13221798021)) (node (lf 3825541159) (lf 1135012668878323776) (lf 3825541159) (lf 3825541159)) (node (lf 14430052487) (lf 7527091332868290822190) (lf 14430052487) (lf 14430052487)) (node (lf 1049465172316979368) (lf 1130534359494672422) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468879) (lf 100066027552796) (lf 3154468879) (lf 3154468879)) (node (lf 14430150867) (lf 9298113876334496874550) (lf 14430150867) (lf 14430150867)) (node (lf 17181802728) (lf 140754334580840) (lf 17181802728) (lf 17181802728))) (node (node (lf 117110136283283) (lf 1144008874291871788) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1130493675550572552) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 76971719983116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302685) (lf 10470162460) (lf 1302685) (lf 1302685)) (node (lf 12685058221) (lf 7822284270745919422504) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 137998641856532) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1044925280483409956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3408225) (lf 1108013059601662040) (lf 1237127)) (node (lf 92919941079177) (lf 1135030261064368224) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 112161863598126) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845393964) (lf 138004682096696) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 25840603750411) (lf 112159850332227) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 9298077833243826683932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 8265096213702441074752) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 738665111048454152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836371463) (lf 1135007169977540662) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974220161190) (lf 8265060166213724373022) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 747675608838094862) (lf 17249067261) (lf 17249067261))) (node (node (lf 417827) (lf 783718703803252776) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 137998776074262) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 91265371144230) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 9002893904764476096550) (lf 155653)) (node (lf 1351717) (lf 954855489643642920) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371954888128416448552) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152082650513412) (lf 3195235) (lf 140753998102616) (lf 9740205152082650513412)) (node (lf 127554691580068) (lf 6346391615862070296604) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 107762542051396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997190170861574) (lf 138549405024380) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362444841) (lf 117658213859356) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 117660629778496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664330421) (lf 7231871349203642138632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 963875879145439267) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 9298113863140357341214) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 140754333794312) (lf 16980353229) (lf 16980353229)) (node (lf 17249050817) (lf 1098956382189322254) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1138823) (lf 3309881) (lf 1062957271447273528) (lf 1138823)) (node (lf 8412490009117514285188) (lf 864786795630952494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9371756731943835041836) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 137999715794980) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 15771984011) (lf 6715371533333206204444) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 9371810779537410097204) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 138004279394384) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 79724190736521) (lf 918823944785068062) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 9371702681051725103134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577716439) (lf 116561923440716) (lf 16577716439) (lf 16577716439)) (node (lf 140204310421719) (lf 9002893888271801679880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10067542152) (lf 13691543628) (lf 10067542152) (lf 10067542152)) (node (lf 1548443) (lf 7527046293573482151976) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 1130531059214909452) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 1153055654958497812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1062957271447371844) (lf 4630683653)) (node (lf 127005875364007) (lf 900819990696493110) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 116559775957036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760168) (lf 882796796832153638) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 7084333436405832597532) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958111) (lf 7527136373262611120182) (lf 1958111) (lf 1958111)) (node (lf 140203773452463) (lf 135250333057112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 783720904101576748) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 9371729702649489375262) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 139652339056726) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 1153056753664835592) (lf 2089211) (lf 2089211))) (node (node (lf 103914386137229) (lf 1144052852273938499) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 7084360464600666636328) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 1044920335231418382) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 9002758795676143108132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 134148203937872) (lf 2617319431)) (node (lf 57727112241161) (lf 1135017066924834888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 107762541953080) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 92368640737315) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810447) (lf 7822284264148849655836) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309182611) (lf 139650191573046) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1108015261108060268) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 954862082686615587) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508503) (lf 9371765731446508404766) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 882790748243132424) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 8560172032700990390284) (lf 2089087) (lf 2089087))) (node (node (lf 1581213) (lf 783713206245113886) (lf 1581213) (lf 1581213)) (node (lf 16980091037) (lf 7896107275837910876200) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 137998642118676) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 140748494864420) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 1107976775717748774) (lf 155655)) (node (lf 88255274414891845003001860) (lf 783720902826508332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 6641611587432091074604) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 1130537656955863062) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3342691) (lf 9076870070726705397868) (lf 92918464454791)) (node (lf 127554691563656) (lf 7084261378811794538524) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679563) (lf 138550143057966) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 1044942876092203076) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956871) (lf 756694358065217564) (lf 9731956871) (lf 9731956871)) (node (lf 167130062749736) (lf 138548935098396) (lf 167130062749736) (lf 167130062749736)) (node (lf 9003002017000365523092) (lf 9298167925027583557696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 9002758780282980319240) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429708439) (lf 12885450816) (lf 14429708439) (lf 14429708439)) (node (lf 11511056563710617616424) (lf 9371909846634584522782) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826911) (lf 738675560435449868) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7231799298206673846292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3522875) (lf 129749620490296) (lf 1335435)) (node (lf 25841275035655) (lf 11678122030) (lf 25841275035655) (lf 25841275035655)) (node (lf 46734412128261) (lf 7822284272944942678060) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 8264898035527627112476) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 9298059832039456702516) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 138004682096720) (lf 1958123) (lf 1958123))) (node (node (lf 79724123619464) (lf 1134996726899245086) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864371) (lf 7527046288075924013086) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 9298167931624653324364) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 1062924286098538504) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 14228414548) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 94569274638376) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1107967979624726550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1044942872669519940) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 1135007171320184886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649892996) (lf 9298167914032467279916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621353596925313064) (lf 91269867700262) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 7822230220953321111580) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 9298023804341949300790) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936169) (lf 17181925464) (lf 17248936169) (lf 17248936169))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 7527082316872943042590) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 139654889193596) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 738667310071709708) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 783712106733486108) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1071941932995690510) (lf 942183) (lf 942183)) (node (lf 3211543) (lf 1044925280483213348) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1108015258624950352) (lf 9597689991)) (node (lf 31338833158153) (lf 1135019265948090444) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 9371810776238875213870) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 10402594872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 94568939913260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 9298023790048298139676) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158293) (lf 9298059838636526469184) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 140754334679156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 1135006070465912884) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 7896071241543333707806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 85221278679048) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 1098955282677628940) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1843345) (lf 900806796556959774) (lf 1843345) (lf 1843345)) (node (lf 4362592303) (lf 7822338313941447966760) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 1130533258775068692) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1107975676206186532) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3277107) (lf 9003056034351061729318) (lf 548875)) (node (lf 125905692598437) (lf 900814493138354220) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592313) (lf 8264925065921484406828) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 1130494776941264932) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (node (lf 7181017131) (lf 7895918118056491204636) (lf 7181017131) (lf 7181017131)) (node (lf 1663115) (lf 100067638165556) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 1071964473856475204) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717953587) (lf 6420223629252828135454) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 9372081002112122585152) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 74772696727560) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 138549069316126) (lf 499739) (lf 499739)) (node (lf 8523604055) (lf 85221546852364) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 7231871355800711905300) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3506497) (lf 130849266401336) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 864790094165835828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 9371810775139363586092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 1130533259848810532) (lf 1958119) (lf 1958119))) (node (node (lf 5033517067) (lf 3228021) (lf 5033517067) (lf 5033517067)) (node (lf 7315234853) (lf 6715389547731715719196) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464516) (lf 9298113875234985246772) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 17181925456) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 783718705078321192) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549287205854937160) (lf 117661971955796) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280365750) (lf 1062924286098604040) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 7084333443002902364200) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 1130485979371716622) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 9076861016248450646038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 8707908145663846449220) (lf 13221601413)) (node (lf 31338833174565) (lf 954868683783176256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1892553) (lf 98967723868206) (lf 1892553) (lf 1892553)) (node (lf 15638241449) (lf 1062940781927301158) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 7527091322972686172188) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791060552) (lf 8265060179407863906358) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15973843176) (lf 1130534363923857512) (lf 15973843176) (lf 15973843176))) (node (node (lf 14295408787) (lf 11543085091) (lf 14295408787) (lf 14295408787)) (node (lf 1098977826827436180) (lf 98966650126366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 698139315229851656) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 747674509326467084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546511) (lf 900805697045331996) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 7896026211044618059816) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 1130493676355878932) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 140753998102608) (lf 11208351879)) (node (lf 7046897705) (lf 1144030863249358932) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852041) (lf 109962840309806) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 129752774836280) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046286980775231620) (lf 100066498052150) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 7822338307344378200092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8707493781512778776584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 900819991971561526) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 9371810767442782191646) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 1062934733338279944) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 6125057700878335901710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 1134993977180651550) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9371864816135868874792) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 140754333892628) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 1153055656032239652) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1153052357631524902) (lf 1106053)) (node (lf 125906229502117) (lf 1135001673762045996) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 7527082324569524437036) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (node (lf 11611234443) (lf 9371657643955939688476) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 7896071253637961613364) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298226494919463764140) (lf 140754334285892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 7895963155152276619294) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 123158724870216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390070) (lf 882780299124572168) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237141) (lf 1135017065582231619) (lf 1237141) (lf 1237141)) (node (lf 94905178124558540946620442) (lf 6641602578033813061672) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 137998105182220) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1062930883168305172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1108015258624950328) (lf 1409392645)) (node (lf 127005338443943) (lf 12080775220) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 140748495478820) (lf 1892519) (lf 1892519))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 7822194192156302082076) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 138550545711156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 138004547862616) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7822203200455068467230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 139652204838996) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 9003056017858387312648) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 8264925063722461151272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 882790748645785614) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 747687703466000420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 1153051260133146692) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1144019868133081152) (lf 2751782921) (lf 2751782921)) (node (lf 1892567) (lf 8264961095818015064110) (lf 1892567) (lf 1892567)) (node (lf 1925227) (lf 1130537658029604902) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 9297978754052024352796) (lf 7449468971) (lf 7449468971)) (node (lf 16309199059) (lf 117659958689846) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1071986464089030764) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 11677319203) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 7822239229252087496734) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663131) (lf 747682759421771784) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 1062926485121597452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302673) (lf 1134992877669023772) (lf 1302673) (lf 1302673)) (node (lf 12685058205) (lf 8265006128515753967656) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 882790749048438804) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1062939679261327396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3490145) (lf 1099008059235991640) (lf 1368199)) (node (lf 128104447402149) (lf 16912613500) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 9298077843139431333934) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 138005084799032) (lf 16980484331) (lf 16980484331))) (node (node (lf 25840603750407) (lf 1179683) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 9371864809538799108124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 738665111585325064) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 1144014371850010678) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 112160789856286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 1098963530357309448) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002305) (lf 1153012773601722382) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351843) (lf 819747500822282280) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 1044926379994841126) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 1044926379995037734) (lf 286725)) (node (lf 29140078370853) (lf 11275468840) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 138549740404776) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1062934734277804054) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989886728839174) (lf 3228003) (lf 9076861061328427384936) (lf 1188989886728839174)) (node (lf 1044928033423917192) (lf 6420178592157042720796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7181279307) (lf 123156980039726) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 138001863278660) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 139648916652158) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369129474180087848) (lf 9298122869240100470812) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 990909030104334484) (lf 9298122889031309770816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134705544077493) (lf 747672310303211528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 963875879145463872) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 9371900839435329765406) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832738461) (lf 698136016963354636) (lf 14832738461) (lf 14832738461)) (node (lf 17248821441) (lf 140747018534926) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204359) (lf 3359035) (lf 140750642249784) (lf 1204359)) (node (lf 8412526037914533249156) (lf 900815592649981998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 90170356072484) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490266249) (lf 3260783) (lf 13490266249) (lf 13490266249)) (node (lf 8633859947400709554314) (lf 7527028272577902870556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 7527172400960118521908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740300103726) (lf 129752774836304) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 9731956877) (lf 1008895937332641822) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 9298113888429124780108) (lf 14967038103) (lf 14967038103)) (node (lf 140204310421687) (lf 1153029265873731592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 1135019264605519939) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 7822194198753371848744) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 1062934733606715404) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 1098986069003206724) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 918834389206007862) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377182341) (lf 117659287601196) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282128667113555558440) (lf 1130511269750145062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826959) (lf 7822284278442500816950) (lf 1826959) (lf 1826959)) (node (lf 17114718383) (lf 138005219033176) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190509587) (lf 810742501865848876) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 6715425577628246376478) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 666609716033650700) (lf 2056435) (lf 2056435))) (node (node (lf 8117414155484147122316) (lf 711654512695427100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 7379508369780556333096) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 1130531059349127182) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 1153012775078117412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543626759) (lf 3277145) (lf 17180590160) (lf 1543626759)) (node (lf 3825541157) (lf 1144024266179592264) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852101) (lf 8265006131814288850990) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 138001863180344) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 92369916657704) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943849737030778894) (lf 7896071240443822080028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089988771796639890) (lf 9372080996614564446262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880275) (lf 1108015258960576620) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670933) (lf 12080930868) (lf 14295670933) (lf 14295670933)) (node (lf 65424633258007) (lf 7379562407478526738462) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 1130511267736879112) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 76971720179724) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1843357) (lf 810734804009386014) (lf 1843357) (lf 1843357)) (node (lf 9298023808193998979228) (lf 109962437656616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892515) (lf 1044920335634071572) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 1044925280483475492) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 1044926379995103270) (lf 548871)) (node (lf 88255274414894044026257412) (lf 810742500590780460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 7084333445201925619756) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 1130538756467507222) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499207) (lf 3178857) (lf 9076897092324469669996) (lf 110510650499207)) (node (lf 1400875) (lf 7379409283991684235292) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 1130531062973005892) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 9371954901322555981888) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1103514964915290292) (lf 1153012773199069192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 1135012667535654947) (lf 12282159239) (lf 12282159239)) (node (lf 1405154423445291048) (lf 123155906297886) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510338135) (lf 1130493675819008012) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 675621313334919188) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3350935) (lf 135247849717816) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1135002773273673774) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904130) (lf 8265006130714777223212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908967) (lf 1130531060825522212) (lf 1908967) (lf 1908967))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 7315234859) (lf 92369446043676) (lf 7315234859) (lf 7315234859)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 138005084799056) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 1144003926154002462) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 7822194193255813709854) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 138552156323916) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 1098953083654373384) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 14227767363) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 9297933724652820332584) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130537656284774412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 1098960780235833366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 1062957271447437380) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1144014370574942262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404100) (lf 9371954890327439704108) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257865) (lf 137999850078246) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 3416479) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 98966515908636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 184723389907016) (lf 9371810780636921724982) (lf 184723389907016) (lf 184723389907016)) (node (lf 17248919785) (lf 1062977065811017832) (lf 17248919785) (lf 17248919785))) (node (node (lf 10182981059645083369476) (lf 900814494413422636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 846776247694688404) (lf 7822230222052832739358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 698134917183275016) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 738667310608580620) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 810733704497758236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 9371756729744811786280) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130534357884059662) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 1062939679261130788) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 140753326932048) (lf 11208302727)) (node (lf 57728185999397) (lf 1144026465202847820) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 7527172397661583638574) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 16845045816) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 94567664214060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 9371810766343270563868) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 9371846814931498893376) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 1144013272338382900) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 8265006123018195828766) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 137997836812296) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953151) (lf 1062926485121859596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1843393) (lf 918821195066474526) (lf 1843393) (lf 1843393)) (node (lf 4362592287) (lf 8265060171711282511912) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016482) (lf 1071941933398343700) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3195173) (lf 9003056033251550101540) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 9076843010646034153510) (lf 286739)) (node (lf 99517145063557) (lf 918828891647868972) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575929) (lf 95669054717996) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 90170355810340) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 3309929) (lf 92918464454789) (lf 92918464454789)) (node (lf 7181033515) (lf 8264852999531353325596) (lf 7181033515) (lf 7181033515)) (node (lf 15772246155) (lf 7379562419573154644020) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 92487031301390908245950482) (lf 6641584558137745408030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 112163608428616) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 1044909887320424456) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 1144019866924638272) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 139648580960286) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 137998104985612) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 747678907372978196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 135247849783352) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 900818891184865332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 7084324429206577840156) (lf 7315234829) (lf 7315234829)) (node (lf 990904631520952460) (lf 9371900851529957670964) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089199) (lf 127553751547992) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 7084333437505344225310) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977352) (lf 123159530176596) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280234678) (lf 1098953083654438920) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478020865789331144716) (lf 1135024762163740739) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 7379481348182792060968) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 738675560569667598) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 1153055655092715542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3260753) (lf 9003056050843736145988) (lf 11074183301)) (node (lf 22542605918217) (lf 963875883037933632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646727) (lf 7084369475098456277038) (lf 1646727) (lf 1646727)) (node (lf 128108474212521) (lf 1130533259983028262) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 17181819116) (lf 1130537662458789992) (lf 17181819116) (lf 17181819116))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 698140414741495816) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 882782497342423052) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819095695) (lf 954848892573876252) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 8264961092519480180776) (lf 12953559213) (lf 12953559213)) (node (lf 548899) (lf 747682760227078164) (lf 548899) (lf 548899)) (node (lf 3391773) (lf 8781532974780047196196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3318163) (lf 1062977062656868440) (lf 1171591)) (node (lf 7046766601) (lf 14362476630) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 9298059828740921819182) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 138004547862584) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980976582788) (lf 100065222352950) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 8265060165114212745244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 9371864829330008408128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798452) (lf 639585919782993928) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371475) (lf 12215148598) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 109961766567966) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130533257969762312) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 7231862345302922264590) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 1144001176435408926) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 7896161319033439420456) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 882796790993584166) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 107757508788280) (lf 1138821)) (node (lf 125906229436549) (lf 1144008873016803372) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 7822230229749414133804) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 90165322481691) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 6346436651858344083484) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 10402594896) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 138551887888456) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798732086116386258998) (lf 882780299661443080) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10134659209) (lf 1144024264971190339) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 6715389554328785485864) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 85221547114508) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 1107966880113098772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 140753863868472) (lf 2483134469)) (node (lf 100616656707719) (lf 1135006071808557108) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 112161729380396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 140754334023716) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 94568469331996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 139650057355316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 130852286480472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 9372081013107238862932) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 1153049057083326472) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 17046986878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 95668786282536) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 1130511268139532302) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260687) (lf 747687704002871332) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1153055658179723332) (lf 1105927)) (node (lf 7046766631) (lf 918844284810657864) (lf 7046766631) (lf 7046766631)) (node (lf 1761415) (lf 100067235512366) (lf 1761415) (lf 1761415)) (node (lf 7449976939) (lf 1130538757541249062) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154436111) (lf 9371765730346996776988) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 123157516910646) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1130534364192292972) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990677) (lf 11678277678) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508531) (lf 8264961087021922041886) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956932425629850) (lf 1130494775062216712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345000124) (lf 140746884055052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581215) (lf 1144000076923781148) (lf 1581215) (lf 1581215)) (node (lf 16980091061) (lf 105564391079976) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1130511268542185492) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1071946878650286116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1108015258624950360) (lf 1122313)) (node (lf 128104447402121) (lf 17046831230) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 8265096203806836424750) (lf 15638012041) (lf 15638012041)) (node (lf 15906726093) (lf 138005219033144) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961448981879698046982) (lf 1335440) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3154485289) (lf 116558702215196) (lf 3154485289) (lf 3154485289)) (node (lf 134705007206597) (lf 9298113881832055013440) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 8707601867903835865096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044238822162438) (lf 1144014369366499382) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986125593821334) (lf 9298077834343338311710) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130537656016338952) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 78071231610894) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368227) (lf 864783497096069160) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 117659019165736) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 85222218137622) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 140748628885542) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cee1ad872380c6021c3d587b30f621ea4464882f10ee231c41e886b104a1f2c1c783270e751c7e39185cd0e3d482e01d91f28e77018c7ec807f24163f4c210803b086a10cc39d84e909e2129c7f18f931e9a1454028817f025e07040b8520b82e618bc23d846314c614440d2853502fe078c02c84e9025e05c239dc03b086a47cc2748fe10c121cea904c7570e11481e9038fdea30707dc1b09183010d481e3668fe4a40b0b7c11952038f4e07428fcc43509e247e28e7c361066e45448e751ff8c460d848e7917523fd48062a784b4a3ff17cc32451fd915a1a928fdc03723f306747c951f785c208ca8fac5e90e1147ce210860109de10d28f6c1931df6389471085230a4e47b47ed847923e3114c66951ef88fa45b28f6ccd908f644cc669848d0a62157c2bc8cdea3d70c9c38751e98b220fc489c51e789b614aa8f2c6e10c2a17ba8f1c1a31f25477e2788434800b001423c8fd8800b22e43e5862123be1c842e28649112e21dc3d8806302fe001404251e1807602128efc5151fb1477602881c12325476e01c80351e99476643b87b0a3af18e41c0c07108c50dfe1bf83a90701475602481252349474e26d850aa2ab07d48aa51d18e120c7438651cf83ee47228e6c1f706c6098c11a91750c95472e3fd87bd917a1ef28e4c62300d608d28e3c1f702620d8411a817f0ffa471645487ce86b3085c0b7835586b20e841aa50df80fa437a8e1c18d0b4a14aa8e0c1610b0614228dfc5a70d6e1dc28ded1bd19460f4460c51bd878e0f041e18c22a37715242a184090ee91c4e0fe805304411c3638985df0e19201e4578806a373186411451b789fa157a8dac0b701d946ce370870aa3631b8430a870aa35f101c205824ea35b10141bc51ab905e2262105c1f5007e0ae410551a982da0d4a8d3c0b70245469605b80f0a3471d143a187888e771b8438747378e6e179439d51a183fe467e31d824ea33b1004877519b8aee15e4228519991be20b61ce883910592076462881ca32f18cc3b68734a32b0b3416a829d01dd464e05b80eea323137437648b3919222ca8c7c201053a00c28c6c3630469462e01485eea313016428448b78fe622a445b518786320ef28c2c1ff0c6e17ba8c1c235230320dc3d4517f81061fbe3f7917d91921eaa8bdc893101f22f440751798c8e45de1199175906e223a8b9c8c7101545c646387a8a2df39f41998df090bb231442e516d809e113a8b5c5ef0e8e1b9c2af516980b2113a8b3c01b0fda231c3c548cd83ea4374107479f919a1e7c43d85b2a2cb0f1420c51638ace1d328b0c4210865457e2a5855d096d45761b18bd0a2b707d4105474d8e7e1d328abc74722ad456621085f708d210ca8abc6e30abd455619985f9008608328a9c5f708da19228a8c38f0ff2231c40f514f853602f4091514d8e0a1d7a8a5c18d0b4a076207bc5ab081e1dda079c0f3003e03da8a4c57f087212da8a3c7450b461cbc3ba51458e021bec2f7514387a219dc3a8514190fa21fc41a513f8ac614c42d7513d835216cc27981ba8ec316143b0513b8e861d7c3b086e10c1e17ba3c8c05908951e3e00d87910f1d44e62da8769226f235c43c5135881a1de2899c60b089144c630f864aa25f10243b9512d89f613fc2af512b8b5a07c23cbc0bd05d2048a3c6c81f10461e343cb88b9112a1c842e28648a2530c841de51278afe12ea892c31906f5448e8858820a2430f7c1f18228a20b06b488247798e8a1de288fc8a9104544760fe805b0061446e26d855ea2330d141a583bca22f18442578448a22b18442578450a22715fc2af510fa21e19223e3c8c90f8d444646388a29b9f0f540f84dcd9b9e37342af510fa2162242886c61900b61132421c8771085442e46487ee8fef1b8439c479d8f3a1fda884c1b30181219e4548866a20f0cdc65951058abe0e9c0e351038af2440624684b6a1ff084c01850f58056066a3f0d0f50fc143f634f82f88f4f1f843d388790b6943ee3a2824f0c6e18ec3bc50f983fe093a87bc12105f143d646c8878a1e705540b28030a1e30484877c29b05f143b62bf8506a1d707fc31e824ea1d3136c28650e7907e1ee645e87b88f9322a43e4489d917a2272872c6e10e11438e3a18760a1c3232441e50df8c7a093242fc8d910bd21863eb887a900b233c40247a18f422182869d0d316ea079454e50d383be434a86ec84310ee1fd286dc585097943661eb90c2a1af14d441e88c910c9435640c88c50fb1434e0ed8aee8ee71d143b950d1907a232444848d19032231446850cf85360bd2866c5db0e69432e3d188d2a193030c33790c2a18f235c46550c58402080c1de50c385360b42860c74307c61a6c3b150af8e7e42ba1b6c3eb06d942fe8588418a17b20cc3ebc8cf0fad42ee10883db0595205e46788168a3b136428e50b982861bbc28450b7863242d614d83db077942ce0d48575037542c6852883286db0c441b650af8aea1d3a856c615089d20de46387f88f4b1e9441b48838f1a220c2ec4809915e2022855c137006142a626d8508a14f085c14450a5919e2332851c831214323643f0509f91ba1fa643f87e891af236446b509d81860b4284dc3db05991f7646b88d910611e8e3d187dca133286c0658a6aa12f06a42b483c5037542560d5859307de073a2dcc48f096916de2dc85390b6d424e33683b70abd) (ReplayFast.packedGroup 6 0x1c7c8f483908a67164489c424f810e11947ed862f049e486413f865b0c1210ce0d180c0849f3f6c317808708ca01f423181ff1c4a3bec7ec846f1fa6182c21986ad09821aec8c2824f09c20d6c394832123121bb2219cfdb1df6021c7ec846f1fa6182c232862f00fa118c2d081ff1f9214cc1ad824f11723f8c1b28fa90a46445c70f8fd91fb6021c2378fd30c1611947f084330c5e01f423185a11f92389471084c30226157c53885011f260d5419b8a3ca22f3f6c31781ff00fa0d6c12782d7243609443058efb23b6021c23284630b42445c7bc84cb00c212342498081089a44cc2f787b100aa1bfc43b812d147a20441c2830aa22f3f6c04384650c5e01f423185a103fe389471084c305d20464089855f244e13fc7a691171fba0b3c15b8a1a91733f6c31781ff00fa3f2477d853306b6093c0438fd908de3f4c305846508c616847128e210a42482470f8efb1fb23f6c043846f1fa6182c2328e211c4a18bc03e84630b4214849048fe1086614a426181130abe29c428081a48a673f7c7ed8efb010e3f642378fd324360944305807d08ca18bc23185a10a22389471085331fc618948f691891fc21b7c39088b9118e207c1c783371f2601642278501223547b67ed8efb010e3f642378fd30c16119431784630b421554261848d0a56113402a812d247946267ec8fdb1df6021c2378fd308ca18bc23185a11c4a38848c4852b0abe13fc8f651898c16151426d86e30e12113c89980550d1e12ea299cfdb010e3f642378fd30c161194317807d08c616847128e210a4248242998e1f8996151c246844d231244ca299cfdb010e11bc7e9860b08ca3884712862f00fa118c2d0921b0a4248247f084330a523ea4031825123b6144470f80f90986157c04085610f661ec43d4882f10ee231c43588250f9614cc1c88181082a164c90152098c1607fc90491e50cca19fc2af84ff2265005e3128016a4771b34367923a9137232444d5249891a157a8a8c26106c645448c652478202491646387baa45f0adc2fe84a7245d490e8b98308a40f471c8f148858d4a200441788ac904f2364413839c802f197c39088bb1186232441788850fa6176400b817e8f5f1f3c45487ae810f3f6c04380771ef201c477d807d1f7a017c12e80890f6221dc3ff92050c4e481a920c1f705be02248c0822ea47f04c42788045029d48ee7ef865f1fb948160fb825d240947f62ce85bea20f1b8439940c19fb23f4c7c984f11f923f841aa850b220d021e0438efb01823f6a8e9c1ff21bd143e0508a4481833f24317847f08c6143c7ec8a630182486c32d8fd30c123f842778d19033e474a060c47f0c5e118c2948fe31332388413f80971f7a0d8c6698195025604a40188f79092a0b7c06082a118e9143e7e48fa908fe143c7de8361247623060508a6290cb20047ef882f0c4e0b848fe450f8c5e11fc231827f2432196c7e986091fc23f642778d190346474a285c50b0a8a143a41ec4f1008a14d44328869119221dc41e88c1086a1714390523d8326292a91dca631f7a3f240948f7904b60b7c5e88bb7235a10141d882f2a2e745cc3fc52398c12196a90cc63104fe120490c5237808a13c4098843502fe20ec91ac8c70f9548ce1b287208b9317242e0923186c208d290bc055242d48a624684caa31b07dc8c651dba452476a8fcc36306c247e47f1522f8cbe19e2916c13102fd48ae02890aaa45318bc7128e21006600ec01b8fd31f26182c23d844d089e12c4256846309fa105a913c60b00aa11ec226844f096200c4912c4df0abd488e2f38030a42f12cc226521180c60212907c4b1095a157a906c5210abd105e2d0855e838b070402880ee810f3f6c0e292172422021a1b8c37106ea0ef2043c5f10b9217142e08fdd0bf617f47f08fd30c5e11ec2318511241e3f8c04380651f7a105c45f88a90f5e0222043c0870f661ec4417887711861ffc20b920d1f79105e317807f1c3e3f24390835b06ca43ac20b8fa8a41f18bc23d84630b423f747128e210dc214a42908fa900c6021c3d987b1105e21dc45687ff24123ef411a835b241e1cd2904c6e103fe479424986ad0abe1b5c27f9208838b485c0e25221905e230a90fc8c9110a1762126c1ff0499487646388b8a43718bc23d92198c16196a90bc2731f9110ce2748432a42b3f7c2648f78a31b18a48c64089810e000404441c59fb648440e252138dc21d5438452118d9e3f920e2cfdb038a3ef403280870f6221dc3ff9210a41b08cc90682e11fbd484603281f71fca1b347ef862723ed483e3b286b71fbe197c17086a6a41b132416f8f78a3f314a47d4516983ee08d431386cd1fbd07167e481c51fb910ce27784f31fa645a47c941c588663ea40e290eb1fb218bc03f8e1f082e11ec7e9803b01121eac464883d084247e220bc46314c606340898b77025a030c0f581ed03c633ac68e8af1082e42542b481bd0e471f5c3f1443383fe071486f90eb00fe05cc03180870f52231c3dd87230cb210ca39dc2a3077910ce16b8a63034a044c0f58f79025a33ac0808051070a02ac0188153195507167ec81ff0c5e0d6c39d8fa906de0dcc0e28fd308f610ca0e2c03b038a02248bed17d107910ce0c98462838b38947108421007610d421984f1011213a42538f930f623d3409b887700a22094018838f01720c9c1de81c502e1)) (q (ReplayFast.packedGroup 6 0xb5423183651fc63f6429080671ef213247ef861f0b4209d400680011c4238940bc88c108da3e4c7e98efb10d63f8432284f3066e22443e3814e82f33ea40608801000a01bc16a80671ef20d6c875812102f22dda16acfa90182019c7bc84c91fbe001423e8fd31fb211941bb8fc8859f0b3c1d182d48cbb151c26540c19fb200148f18e25000a38840608465100218f403784630b42021c2368fd31df63f8444c8f790cba013c7e485111f5248b419b87cf0fa222a443b87bf104a228c128838e9df7013c30a91ef089a13fc27d9248914718f4002806f03fe092c05482d702563bea44cc00523c6021c400863d000a01bc060846509923f7c30f865d08da3f4c0278fc908c616842888fa9245a1f3c3e88129115221dc0548895104a09441c783371fc2191430a886b09b647ba32ec0050cba478a3c6c6bb0da91976400800500de021c1ad90eb0cba187c8e3465d82861e347d480c108ca200431e800500de118c2d0808708da3f4c7e483651fc61484435835b23a643ac16b8251009e07fc322888f118e228c8e3869f0d4a132c32e8547091a4794284844a90d700140278e211c4a17c4435924908991e36400800506b6474c31e806f018211942318fc91f520d947f1852121d60b5c128808708da3f4c02785a103fe388471282f1098604647ef855f0062187c0a086e910d6191444788c711461a9432e865f0f1a17ba435c005010e17c42fa91ef09fe3f82400c0051f523ef403580870c463f24060826308ca3f649038fe5000903067ec8fa9000a021c7e480c11f7a07dc311826306c24724400882f10d622648a986491fa617c423e91ef09d214d47f2c5110a2a475c7f148c183460012060cfc9018200140438275107b23045f340c19f923f6400280a708fa3f4c1bb8fdf03fe00147e9842121be0d6c0438fd91f5203047f186210a2a20f48f14377810e09d4002861f233e478a060c0871fb23ea40ff90df06b63f4c2fb8fe5084200140d18f93018248dc370851106ed47ee35d86d891870114461517984be45e28fcc611242d42de20290b6a3bf09d4323439184c60e428e7c491097545de12f81f722620b848bb51b7891a12ea1bbc63306ed45e60fb82e122f1467e022915321a2230a89cc263239d3f7639087d3a4421f4a7a6d1750c913bee08080ad1e99388e27b887b10b7233c42d48c3884217dc8ef47cba2ae157c09e84e68f6304ec2af478d8c223f7238fc501236d10d621084348a6f13042af423583ee08d21c8c1f70c4648c21bbc76d0e65060603c81ff06ee467a042c60f2425001677d8fd9000a1444043847904ee18fc7118fc9051a02147d485291fc60e448e98fbd00ca47e48c68801105e06021c8cfc9010a064c7d441818c421e344358899118614d429b91310ac61c7a042c08708f209dc0319227010e11e413b81ff21be02241ad8063010e144423c82771c461ecc3d887a9105e21dc463886b1132230c41287cb0a6a14dc89883910302158c20a85930e3e44e47f1872f181100160438efb1fb211e431f8fc9051a4824241923d00b200147d4807b026e021403280611f7a3de40ff863d0496473608c8030810b04dc03d8087010a3f8c31091fb239a3ef28fdc05903fe18f4125803105ae02ac08c924f1ef245c692387a8810b021c13b92031f7a45c48fd8084a2e3021c13b87b30f6220bc43b88990ffe44c48f69214800b021c23c827724323ef40ff90df24a20d6c7f1924f22e2001290cc063010e11e413b9218a4a318e4043827703fe01f4125924f0f6620bc44c9131238d493e043924d84ee022291ec0870c7e3f6477d828d08f209dc7c981a500f648f403280611f7a3de40ff863d04960bc47ef91312497225c43b87b1011148f603d8037010e09dc04287b30f6220bc43b88990ffe44c47ef863509923de48f68fbd247707fc35d824aa4133f6477d8fc9010e18fc146847904ee2f9491d8fa900f606742318f930c7a00dc7de8065241148ee043847904ee14540318fe30c72118c03e92279f7a48663119182a3ef07dc8fb5209810e09dc04287b30f6220bc43b88990ffe44c49048fdf241b18d42315209810e01f403b8fbd23da3de2901c1ff06ee437a8f6c623240947ae2fb861f0c8d1eee8b887baa3571ecc8d58646a3d346ac3d951db8d8e44d28e3c6bb1fbd1496292920ca2d3020415b91178f620c2443b88109fb720042ec882f11191fe63fc88c70f52020245cc4c70abd219603d852908c510ce03591c6849f15fc28440879fb618bc0438465049e45a432d424f88663f8c7e4824f1f7a3f6c317808708ca22e4038846323f2144431491171fc21b7c39088bf11521ff40fb8251046a08c403482e1242910ce88b8fdb117210cc4325189802204028b4c8b9222e3f6c219c60b0865445e7e4824f1f7a3f6c317808708ca22e4038846323f214440fb86090cb6094488b8fe30c5245a40348f7909923f7c1708231100220bc45688c30ba31a942e88720a2d33f6c317808708ca22e403884631f92093c7de91f90b42182432d8251222e3f8c8c687f9118e207c2888629100220bc46187210dba068429584db23d60e3a88bcfdb0c1221967f2824f1f7a3f6c317808708ca22e403884630a523ea4035865b04a23f248fc91690d9a48ec4324e1fa38207c245cc24f1df63f6c0438fd908de3f4c141921a8e3f) (q (ReplayFast.packedGroup 6 0x9ec140903d2036421c0358623072220dc447915320b6186488e847d23de130c263910d0afe4892287cfb520fe19347c488e924ea1fcc13d8281207a406c1bf90870a1e23be239906c8fe749d412880c31fe60b3c01f82b3142a23bc82d903d009e068c7f98fa302620ccc507820906aa1fcc30a87c9089e13a40a7527580da030c054804f009a416c7f982cf056623bc5d18267207923be233906c91d319347c4806d0186029c23e847f20b6421c83684b90946280c36a825f249e406a472c275207919364778fb503463e8c098803d207a029c05680670c9a11fc843464d84ea23a432688e50f151936232864ca4e718c43069271849a092c11390b7044923de30c822691df498c01e8fb5026202b4033903d11de3fcc02688f724df01c405448f7a07a3ed4128827b0502406c1bf908706c2188c47b48ef807a030c10281f504ce0acc19982cf11de459e8b38208a4db1864112526b809a0882934c045084204c4467923ea4cf1684914526580e211fc054526383463e8a930c7c90fe52f561bf836117a9497e02385f90c8e2244870910b22c2456c24c82a923a949760d08fb4a38f13248464fe18c463f24448888f21c220dc83f88391f46067c81e91c71f6912fe3118fe0897312e42a384be88630114218525b8c7a044c125525994ee29e492bc52d14e1495634986d4a4a70bc4928c63721f1493e17888d89fc73f8c7de524190f216ca91ec3ff083d48de2d9882910f548c618c834ea44f18ec125522183820d5290cc3211131485e15185eea42b0be41d882a100620504909c54d0aaa132a082c8c12409040e082800b020548262818450a40f0e2c51e52058b520762335c66b01720a9a8ffc1850061439e2fe80ad00820adc06690e722c147b62509158a3c720fc267443189e210c28efc48d0969472e20483bca39315ec3ad51c780d60e428dfc8470fa946e62bb85069fc33f847e951afa1c2467e448864aa3231aec36b518382b605028bcc5f50c913ef60208fbca2ef180421a51758b52101c0ec515585be08ca3c9c79302014546027914d8c161132712c2df1c49452e265848d017603ba8a3c27f00de02a28a1c62d220d3f360ff80309f730c7c0a04e219c423f3412f8fb88f7b17048b047938f7a1e4a89ec57f2243141c2aa84b6a1f718dc91d483f90aa20fa287c36104c6143c5e8464d911e192e32685c10c9543ae42a84ce9fcf18448db4fcb9f963f9c1318fbea1bf140c85650d19a3605f466950c180e2231a857c5ab03b1424e248910887070ec41c148f783ee23dc11a87990ffd3f9625191609fc743447e44fe1a2ea3f227efcfc90bee011444890e108693f6624a84ca9fa701a416f862304653f262fb86469f830ab419588029f7b128c8ac4fa98bea19327c9c61108993de6202837a9df7125401840cf819e00c2712c101239608ca710c27504b63f0246cc6370495233e3e4801a919318f423148c78c5e118a462c5692279230e23e8efa917f097492048bd84c2460a457c62322f122a62f991de911b188c8bb488b80ca4542444c26323fd221e0ff90fa90ff1d24849487d80c247b243bc0652409172603585c890eb1cfc8a148738e8645320ddc1a90375072e0d581ca83a306ac0e847538e7e1d4a107c1f5041d08260fa8208841b07d410641bd835206f20dfc1a9037d06de0d481b6837306a40dc442f884210ba218c421086110de210843686db0e141b641cf8356073a0e6c1ab039908de0fb8236845f07dc117423383ee08ca118c1f704611dae3a0876a8ecf1d043b3474f8e7e1d3a3a8c73f0ea11da63a08768907311b446147eb90721faa3efc8390fbd20ae43f882a905f21fc43e479b905e1e6a3e1c82f0f851ece41787b2902721dc409479990ee1e62434c87710d11f4643b87d08f8321dc3e04851915e214240cc8c5103120a646788289007233c401484d919e2132423c8d9108d206e46c881a8f2b22a43ca4871915222fa245c8bd0915215645e8854862f232418b429991920a623dbc8c90f6d205646388148f17231c3c545d9911a1762437c88b0bb121b644485d89097221c2ec454190ea1502424c8710a81211e4368540905721cc2a0482990de1502245c84909152056423848a9027212c245439d90560e72401c82907390c5e40983168f2b205418b429990060a6200dc79500351e4e3c9801a8f171e2c00d47998f32006a3cdc79b003523060ff91ae914707f48dc48998e8e4642105c5ff041521ae3a291be90cb06bc8a547618e861d82412c26f22a9208e0fe91208f2f01d43cb414183620502376c7470dd90a9e10082a68ee31d143b847758e8a1dd23bbc7450eed092e0ff824a849307fc12441c7835a071a114c1fd0451089e0fe8226844707f4111422583fa0892123c1ff048d19b63a4866c8ebf1d0c3af475d8e861d723adc7430eb50c961018324844307f411041d9835e07623b1c7430ec520061e990ae8f9f169c8ed47bf8c7221922e1c409228d03de3a280f686ef01f487542d58b0a43020bcc3b107560dea060c1830061021e236919e801b170c3524005800a06847ec800d1f5203040338f79100218f4002806f05aa13247ef84630b423f24043861f04ea38840028e2502f23f4c77d8fe10bea191444a88a910460e3c19b91e282f3021c2368376801b021c7e48fa90182200431e800500de) (ReplayFast.packedGroup 6 0x406e278804521ae10d27dac60d009a08927d1c47f21813e26009833522453dc6304860b20b13d0603080808fdf49d43f780889dd3011c00990dd23e50e4603a925280030e44264800091df225c32348bf89ea45da43ec01f017a4464113450180ea493a1c8d03d0a020e447a08f8900c223bc80d887d1f6a0d8445f487d833a3e8a280c50120b60e447a0846b20d9140693f85008beb1ecc0444501a0da4a2494c88ef20360e447a08f890f5220dc280887d210d14062808f711f4601640008ee91dca182c23d9283089e12b4262871e8a033e8c02c88ef20363e241c88f410a02421c13286232546437c84785f520fe11e48d59170a54723bc80d83911e82140484386231f12099423291710f5220dc0308235207a23bc80d8fa306c206747da45018c163e8c02c9283091a3e8c305805908f6113c2809283018612ea950c03708de143a94fc0530449424619982089f473e8c848929f210d3b9e30c8ee6a53f23bc80d83911e82099401b8f8900c21fe47e95091a122000294ec27d044d49c630c805b24e14a6e8ec8080a51f015c30b834d044d4a1e02a844a91df4a1c94788ef04a249cc1289299872202247a052978bf249da949c61900b61142947c001210e42463669090a50f000491dc63700fa48ea939d1d924c3225c3255247901e0c22915c2a7077947de2f485dd0e1d443e2fc861f221e49da8b8c03500c2020a7f9c0650d4d3b9e02d844e91734984106485189324582000c0010da92126302850e8b8b016486f400390a22122000c00324fe0e447a08ee91dca01dc83685c50002018c0328fb5203641fc23a80890f561eb445c90e110aa416c7738ff31dc6014c9428f709dcf41b41c88f4120fe11d40ff8077251e3b9c7b88fa3016e48aa2e2d06d07223d0494385c4a11b0acc18445c5a11a49fc1c88f410b8a3e8c01b80810f5220dc353901b0f5a21543d590e1000641b403b8ee91dca22e482d92851ee23b9c7f980531dc53b9e1c88f41006e1814287907e91731eb442a87ab221641b403b8ee91dca182c23d88c70986133c24c9133221a4a0c7f08ff300aa13fc7b8908f0c0649da2e2c00320da01dc1c88f411dd23b9494485c5006600e401d80351fe6416c7b8860d08f6113c88688c70a0212b47f045c5a11a000c836807724fe0e447a080830f561ea43d690e1106e203c42a86a7203607fc45c8f71016e01442e28031026e3ed245cc8b900ae01647f9928f20b522e645c84ce9dc709f493948b98932128c82d88058c164a0a2e2c173211a49fc353901b03fe000c83680770c5e02dc02885c521f2092c018827d063e07041be839f07560b34267849901e91aa626188b88d4f189c8fb45c580a2000c93f82d706120aa4194c1c1024e46d2001cf89000640f2185c4cf002321543d6400387223d0493f908d0022000c83f830b0f52022423a906c86170e447a082e300c2491a009c335252500468468ee71dc649fc17183911e8245c403092970f561ea488887ad101e4914081810100260044058910b06120c2c2e583c3082a16643b388db11ba201440187e905760ca40e7820d06ba171418b45cb8d4e172c354517187223d0484682e300c249fc01a80ad22e24a5e1c880811e814a563029160a527180c106529186662f1a947c6051fc94a360b38352891f123c336528b86320df2891d123071d4986930814ea5130e447a0928788ea41fa942c4a3099d4a0e23d844ca50318f4125527fa07a0e441398f40a4fb1ed4066527b894612e45d25277807e0acc8ad5275808a0ccc106522580d60d8411a517b8c2e089a8a9c319080a0df2499c30922f6192a472c5430a550e4647280a30721239603888e522a649dc49951c787b6430a499c6d50c6a421c36a878d0992092c7c492252035239693b915312663fcc02683911dd23b94306847f2182471c1138225203641b481e825b24ea416c93c8be10946239293cc0e3097149d62d0804d24e949de8a989331fe6013483f8ee91dca119447790870c1a430411385a120da119c82d9275a21a113c461857f24c7059c85448ef91de41fa92ec1870281454e4998ff320fe0a0484388ef072224cc7f98281210e09ec80d82510c96223c41b8fd322a5489612f82df176d471e140804d00de49ca8b3c60d0449454e0948f8892670e44094893324b93f8626d841692670e440958f8900ce07d410283911ee20b3c01f82b3015a068c7d18131014240f413383331266459a474c57f236d23960958f708fe7011c302850f066621143ce820c8a1f13c421a439183423ed42878f7100920e447c4806700e21fcc843847f228e231c054901b0a22094416f903d06c208bc3fe91c5245a498a3f9d07f0fe641b42398a628fe741fc472846508fa416c325889121c220e493143918a1e3dc4024806d072202a43f9901b08ca11f423f905b210e097c7f047f380da143c7b88049072202dc0ff863d23a600c412584050c9b0c7c1be4391814e41fc2878f71207a01247da83911fe609443268821103e447c8858837112a23a43f9908704fe406c035822f05c2471a3f9c7f31fe523a6036835b06c2406c8a39253210e42342fc861f0c8919367f982510c9a0d6c4748361210e09fc80d48e99fe60944036863f0bf20a14929908d0c3e1914448910b0fe72094931464d871e0ccc931439184a202dc0368ee91dca)))) (q (q (ReplayFast.packedGroup 6 0x15742ac887f006636346a785ff04d2456c3f688370dba3fcc6c846dd8cbe36342ff803304d2456c3f8889d0cf2442c44887ed2686368c31890f90dba4d424a4cf411b0d1b766ca8d8d03ea008c1d283b300b2182c6c4834f0bde0ccc36e8949181a220c31286a31b621c9c61253438c3e191c23c8d9ea45b018c9164dd7874a0edc1688953110a39646e693431b1a4d14128826b04a6368c6eb8d90a68b17fc027865f00664d2c8ad53438a9615744a9804f097a0e941db82d1110a396432f8dcd26864d142ff820b26971fc444e93510cf14d261718308a68b013c0d981af1c36129c6098ba505c6025c0918db6a687013c12893451c36129c60982e12686384a9a2c251009e09ac1298edd094e3a346eb8e449dbb025450b4e599b9a15742a58dab1c6e3b749a28d79009e12f474a84a7174a09ac1298e58a68b36ac019826904161fc43fa87b923b24d146d54edd8bfe36ac019825104161fc43fa87b923b2210c76e804f1af24d1675584a5019a002c0404edd9b5600cc74a84a722c23b7404d8d789dbb11ac755488592a60e941db82d10aba06c40d6854b0ab206cc88e804d00ae12f44428e951b5635e46f784a7056e2aec76e8217183a05342838c3c9dbb2e9412e82771cb339647698dd78c62092a442c54b0aba06cc0d8911d097a254c0268033074a0edc168865f1bae3b746a7888525023642442c25d11093b7615b8edd094e17f49178c13113e0b844219161268635742358e48a687092c99ec6310da93b7615b8d651dba4a047224edd85c209745cd4dd780ae01340d981b1223a00cc12882171dba0adc6eb8d65267a39148b9c2e10c4e0194184917304654cf612881b30362447413e8e651d1a187c7e6924b11513f3623c8e889baf0adc0d684a70bfa48bc6098abb183a227c170884322c210dc0a68dd71aaa09f42388de69dbb094432f804d036606c488e80331b32353c4428d9104fa36546d184710c3e22a46cd889121c247b2442c2e10c4e0194442823292a74d549a183a5076e0b440d883ad03664d2c4a98fcd05e9254e6e681b103664cfc99e89531dba0b847e68e5492a74cfc4a981b10366129475582e11f9a392299ed33f036206cc6d582e11f9a36426e6cdcd267a369a6e6c2b3056e38c26dccdb905c60b7c72c4db98aba154c2a585591b720b846e65343a6aa0eb41d283b705a24d0c26482f3268a06c40d99357269200c26dece4505be36f29abcd911b0e363416f82b5267d4d269a282b7074a0edc168934526864d5c49885e10aba152c25d895326924d429abd3430aba152c9ac84bb26ad4d560d881b326a94d661288d9104a6097c6c691671b454d5e0d881b3056e254c9a884a5223a39241298004a6ab07f4018535387de10624a9c1b10366254c0185351a6a212942508d98a6a3366c2538e84a69f4d3c12982691ab94d3e709825d1ab14d369a6826b04be384a9a6ce2d04a639429a2c3a5076e0b449a181b10366369c72a803103fa178471882b304a624c49a293491d214d2e2ae854b09754d262ae854b268e12ec226534788fa11ec1435345874a0edc16881fd1c62369c159855d0a96109c25e934112a54d0e0d881b31f994d062518ea6a67f06c40d9894500614cf615a8d8c90e716041ef8872a4e318f403e9270a677032c0de533984720a2a99bc16703494cd62988a62a66719fc34585eea66328ac2988a26a65f18443078504a65b159c85f8750a6571d24994c6690abd4c9e10081ff05e54c9621e8482a64716443a081a90ad220a2990c34d25fd4c7e15082f8a63b1a2433e85eea6371bf438185eea63317942ed870ea62f123498884b4a62b21842d9531390c216d2988c6150b8a113c987c0e7038d4c362aa854f0a554c2e0e887e18fc216ca984c5910b262dd2983c23905ed4c162ed85e30d3a1b52981c3e50ebd4b5e2c492d6a603057c1aa52ff8c2e08a297ec23b05050bee11f828285ef0bec1d582f6a5f7044c35d82f8a5f3455c27352f78efe4bb635c92eca5c71cbc97152f599560e1466952f382c2141a978c17905e94bbe2048738a5db10343bb52eb89c60502974c3d921c54b9e2a2852aa5cb01d412352e383260df2970c3fd0b321da296fc49522114b763098224a4a7050c92950fd81f243f2111c61304454b6e11192d98c2e184c3b152d787ca438a43ac57110e9234637a88d0a5ab1aec08984caa5a712540849108a5a3090c8d652cf8e4e1cb4966c68d0d0217ba965c3f10ecd4b261e686f50e9d4b1e108831b069d4afe06e92bea58b0a6c08992c18d8e4b02961c29b2583103417c52bf81a200c295ec21105054aee18c8352a573153c25d52b78c22113a95ac71502e60dfa959c5092563155425d52af82ce14221b5c22b06d523461e688d10e9d4ab630a844c849318dc12452ab8d72103417a807505f14aa646b8768a54f137c0a052a587a615d43378750a547057c1a9529984224a243aa82cca51308441a8527f88ba17ba929c6ef06a5493e03a8030a3571a4487151778d26038c168512387fa1d9c88cd09f03a1437e061866f05a12346468833ea1bb0d5c86bc3b1059943061d582cc8ad720ac46e432f8e361d9a15dc32f057506fe1e4856b019605340df508f8c2e088a843c5090a0a01647c9507f82e641b638a837ca0b708e41794f51819619dc77a8f5104da3d7281ec60524ed) (q (ReplayFast.packedGroup 6 0x15742a584b71aca128c5dc865918dd253e0638d5d04b63582063c0c710ab09741398e40818f376400580c71b22019442a894f1dba020c3d488370d4e1b246d5494f90aa031c6c88065036206cc88e830b1cb236ac04191810d4d21560638d911b3606c40d9846b1b3244741858e590f5a36aa063c0c710aa392423a8e4c90ab031c18588551d5611d475f430b8616376242ac0350f591fe68468e1a8f5b01943fc86a686171b2400540c79bb2002c06386c9006a0c2c03280830f521eb441b88550d4e3aac9428e948617392472284a304130c2c04440c79bb2002c1db81b1074a06cc88e847b05961b2406380650411031e06382098d9e3982063c03501061eb442a87a9106e1eac88581b3036244740d681f70d4e38dc159820912a2253c55c803100b237bc0a2878f018e133c7554dd98c920edc0d883a50366368c6b88ea31ca209747e68ed31bb23a3488e82cb1c5a0a1c159830d13f137667e68ed300ca097401a84a308d6020c3d587a921c220dc8b085c110ef21dc6ec4fcd80ca097401a81b103660b8435387fb0ffe203c8ec830901060acc2358e2d223a3a327a0c2731ce13b7601a803b1b3137de3d5910b1bee3a6a73cc26904e6385a72cc039006a36326fbc269207937662648dc49baf015c99046498c92375c6b484731ad9375e23c84771d3d373688588910c8936c60658a0c92a711c47e6464992a619226bec5e90d3919263248d6c981b09ac94b4649801606c40d9864912a6353c6b2911d1ab209ac8878d790d96360a4a9c277129349cc04448a1a216467a324c8a104ee19248d78d951f7a39a2450cd610c9317dc0d881ad04ea228432480871122225c870910b23b202246a78d55008240f421a91f31ab213a46be8057069a05c2450c275233e188c13a81b10366438488588390c96225c8ec80891a9e35746aa903d03fe356402b8030913f198c8c2489d8252048a44dc21b059519ee2f1869c89a3128c50b400b8016254c33d8d75009a38c41d283b705a213447488da711363734753809b24f5226e1338e748cf7002c4a984d11d22369c44e8e3100ae3a4444f889b0cf5227e1398e748cf719ec3d590e11bd63a4475d934108612276134903d0fea4764044889b88d63a9a268c03300b6013c02c8dcd1c6235d46f5826909a219ee33d8eba8fdb018c040467b811211d475344d184d21eac88590911ce9082e23280888017254c1d283b705a2002c105854b009e157425e867b009e0adc9a88edc84170e941db82d112a6082c00584d10cf51ede05680cc89a30adc1d283b705a215742a584bb1ad21294268467b8aba152c6a7804f009a012c25e8dcd26a236246cc854b0ab2367c28384f11879002e0058953006606c40d98d9b0cf644746cc93510bfa11ac3ced1e322c119ee005820b12a600cc6c685ff04d219ec3fa91d90992252233dcdcd22b6363233cd29b0fe9002e005820b12a600cc33c84a526a23a8c02d8277000a4a5c3fa91d909923d046e046798aba152c25d82b700fe082c1d283b705a2134650b830d899204b2005c20b12a60c3413485ff24ee1fd48ec87f10f720adc01980810016018406684a509923702186c20b056e0e941db82d10aba06c42a581b3061a447425e9351187d0c363668e3c841f129c873420b8416083c1398d950a9615744a983b7075a0c34105820f04d209cc33c84bd05f20e941689351056e134233cc05b1c2d083e1058953041e19e421387ed04ce358233cc20f1a9e0adc1d283b705a20eb418682f90aba152c25e8d65094e13460898a16841f0edc1d6830d05f204a44a9804f0416134410787ed04ce3992107c3b712a601346e6854b0aba013c25e804b041600cc1d282d1041e36342538a16841f099c10784a71b29083e2fe865f035a2aec33c889f1142210c3ce8437041e05346ec44d18cf6099c73c420b876e0c3416b8953074a0b44268820a8cf735e40268e36841700cc33d820b1a9e013c0268d991b9a36342fe87b6910b442c406420b856e0c24406889b221648bc10587ed8fda016c0278d588fdb35940268e1a8cf715742a58dab1af20adc02784bd1d2a129c5d28097142d134618682d712a600cc33d8dcd09a217fc3dbd15b0dbb491c3f8467b861a254c02b81b30362447416b80330cf61edc8b486dc8f6f06cc0d8911d0f6e020a33dc1b30362447433d80890f6f1eac3d690e1101e0c2415b8d991b1217f49508d9e8cf7002c33d86dd9b3211ac6cd467b856e0c2440687b726a20332268c0331b9a3634184880d10221edc8ec8081001603342528004861b254c1d283b705a222146e68e591bae1fb46ac889d061a45cc709430d910a375c3f6889d0dba35641d283b705a2254c72c865f1b9a15742a581af0c7a43e460687ab0f5a226c407885526920c3418483ed0976001425284cf09a22cb433d84750ace30962c9930a981b022401984650102018c6fb8193119122766ac8251269e09dc12586311c591fb66eb88850fda09449a7826904d6092c3188d708fdb17fc36e8dd7074a0edc1688953110a396432f8dcd04161fc444e8679094a35a436e83a5076e0b444a988851cb2197c6e685ff04161fc444e8679094a203c3fa830905c239249a8895300660ddc3f6846508f6443c75147eda3b223240c9808100c637fa36ecdd7074a0edc1688953110a39646e6854b0aa6) (ReplayFast.packedGroup 6 0x6061800100fa0032000ce5504ba030c000855d0a9612ec23b846b1d9e3a443059283003a002a000c0ad00c239540008e07006a45c43d482df01fd000672a803500c22ee460691710f561ea48708d4f106e08d41ad80009a9f170431186291d9e3b943df847b1fca3a42606c4751d75000603081b1035e01ec0cd85290002463473a4bb984ba395207fc1f7248a20dc119822f01fe173c0ba878a973716640e8483f907e458252fc5f304ca191a4e4c57507a61d42488d0a30831233e03e9280913b42644ed4885835a06bc0f847f18fe21b2c1d281ad075a06bc20f81f08ff315742a984ca8fe3152c2a986cb0b7d1f0620981f08f6f0434096464985c2490c35344d1801a134403b8d5289a3003403e807b075a03e41db82f31aba0b7c2688d571aba0eb41d98d6106f2096c1b08bb28ab3233c0a744d1801a01f46ae82df075a03e41db82f31a9e0e9426882d11aea0adc0968a0c89a3134407c8de089a30944006807d1aba353c056805f1ae2188c71242098bc200c204fc04d059500fe0d18352801b003401f81ff036206cc04f809b0061027e01f90fb001a00fc0ff8d91036206b4324820904a209ec2ac809f1b1a368c6d58d991b2a011c2fc846923d62244870910b086a083441284e9064e36240258170813f003401f81ff1b221924104825104f615641d283b7059615742a584b704f607fc6c8855d036206b42a981b3035e00c404b809f1392132c09182d70f82134423487f08ab3366c7428eab1d46001481e861f0bee3732104c649001a00fc0ff81b1036608242ac8d9b1d464a0401882d7009a001413586dd18191566006803f03fe06c40d98bb9001a00fc32482090aba152c0ff8d91096e0edc1d283ad05961564025928105ae0be43db87c1022613423e0ce8d1c361f043fc888518191ede6d18d9908d21eda3e0ce8d04d6386a2acc1b1036600c2104cd830ab207fc6c882090f8211a46d187f1856638b23e0c1ff1b2208240d881b3006200cc02587b70566128c71691e322b11ede6c68da31b563624135861f1fbe13c46cf4649801a00fc005860704fe18c404c45599b360acc00242099b82366204cc47f0cb500fe00683b7075a06cc0d7803f01320bd444e4099807e06cc0d78559007e04a4006403f874a0edc6d982cb041200340058a5f013236e4364934d0f8200fc1598911181a1fc43fa87b9108619247de8dbc8c9318440278d9111da1924052844d09321edc3658dd09223371416f8e508f83384c16f8db68133297c1d683b705e60e946d982cb001615740d685530132251448882b3018a384c6db8069099604043e087ff0d92384c9a68fd31c5902661048a5f075a0edc17983a51b660b2c006800b036206cc6c88099006237849a68b9b0566386c2348e2c9737283404b8b9a9bc315742a98d869b2306c40d9804f0061026652f83ad076e0bcc1d28db305960034005855d036206b42a9854b036612dc0188099269a361e36484ca813302644e48097176d297e6d98209001a002c2ae81b10aa606cc6c88d871b1a094c2658de10062013c6cc8a5f0d9212fc6d14de1801a0eb41db82f31b6636346c882531b0e0b7c49a80a111e1297e6cc86c908d2368a4e4ca5f13aa032c50a4099813e02644e48a03019627e26ecc6bb05e937061598e1a9b6700346c1c1b10366360a104c00d036206cc1048d8383fa2ee60268030841308247248d9b001a0edc1d283ad05960014159825302520bcc6e082df1736025c99f4209841227b61db83ad036606bc09184c905e919260d881b3126200c22acc6bb024508267248d9b001a0edc0d883a5075a06cc1798dc105be23c4018804d059600141598a0c834f044c096400d8c9206c40d9800d03fe00c401981a71b4635c47518209223a01647168de704d20acc2ac80890f56442c8488e708ab311d475b42098c92069c6b88e8d1b463a8c251846b1ce209cc10441a780161b240d3430b8d9e3a6a0d3c00b0d9e069c1858d831d3611ac759443188623a242358e9e886311bc23a8e848617069c0d981b1001a07fc018800b06161b3c6d98e811d9209cc04487ab1bee43847598e9b1c7a128c02b84311be50c2e063800a83a7166489141a7801606cc0d8800d03fe00c42ae83b7074a154c88e847b00b20b2c26580c70616069c3df81a4834f39e46f083a507660d3c4648553075a15643bc852b02e637640d780f9034e06b4089823913da275450a8a3714ce29141e583110e820ff42cc8bb903a53786940811314012ee63f1880305560ab46c6430b801600341d283b7036606c488e82cb018e0c2c6cd84751b3d0c2e2a9855d08f6132c46481b3036207fc0188059223a00cc1d283b3061600146f082b317720d3c7348333141e044c6ecc19306ed2ee61348dff0fda1eac88590911cd10c2e23d88c9036606c40ff803100b211d4185837712a3064c0d2430b822606cc0d881ff0062016488e830b0566253e3678e3c86171b3c18589f904d2389a185c3a5075a0ecc11c834f083e28445078a13070a3a02063c6cf1b0500360d881b3018e353c6ae894f12a20c2c6bc82e10c4e2ee488e8d59007e0acc184880d1016442c888800d22b52ee66b48d6508ce35b24a8cdd900161b244a780c71aba353c6ec83b703620e941d681b305ea35e41708951223a11ec1658d59056630424a8cd691a9e))) (q (ReplayFast.packedGroup 6 0x102497142fb81220bea3f6c4db25e500de01b87ec9cf30f749514e7587b64a22738c26b221d39b603e925a8f2b07ec3ca431783f60c5a14cc1f90531122e211848a9027108c409481588462052716c3cf1c59381e2cc8e06865f0fdc1974e698b3a48a2732c59d1b8935761e98d5c9cc315e48db4e598c0e3dc272ac56d259122fe237920a808b011445f4e518c1a4a72726c25f1fa5379e2d48de6901f184c40747bd8c2a1ef2724c05b24d939162c493029c830a047da4e3d89024542464c07d1191228e02d88a29c6f1d0c0d683e50ec61a54341855f09c217ba718c3fd2142235c2cc8e07039e1c540b9852a9c5b15cc99d4e278ae6106485e933a9c4b44348fc82ca82d705ac0e34e1b8b32232c85088d703a2385e17192e09c0f0ff43b34dff87a615d43eb90a50376494c4004df787be059c38283529be708e48d6432f8b2a0cba6f7c4490b0e4c426f5c5992142235c0e783650ecd379e205812103b137862c885b29bbb3f9c25b4dd3863635e26e8c34f0d9e360a6d0c58f0ad216ca6cfcda11b3e157a6e4c19922e937162bc85be9b830eac6dec39f059936e626585470b7d1566056803d0ab136de07c81d09b6716cc89b87668a3b14b428e4dab880a416a6cdc5ab081e1dd26c6c18b080e0de26c3c6b701ed360e1d883a104220b326bcc2f505f202dc9274d6587b6435c1a84d6187b6084486b92889abb15d40de4d598d260b426aac1bd0fbe23543a84d5380ea46826a7c94f0995303634d876093db1e9c0e849538d6e48a44a7c077234d21de20686b90ee5215620790ae901f014c1638228895712ac257855e8ff7183c44f47f1824e47723dec05924111ea6305847b250601f422788c709a315fc2468fe084673d34119430b80e6066a063c30b0002031c6f0430b86161ef46b68d691ae211cc0638d5309a2215400081ad03661ea46c48d5d05be12fc7e98d650ff612cc40780f505520c223d4cd6d1ad235c423984d100aa120c3f840c780ee21dc4f688770f521ef41858d791ada134442a80011ad23624019805500a2014c6b28d551ab2119c2788605086a438444891eb018d21de18587bd024e1342428c06d18191ef66c687bd00e200323decd830f7921260d0852a818f031c6b847bd8f7a00023f8cd6109a20e941d9805100a635541a78d59051a4a423f7c0470c0a456a3dec1ad036603b4287c69301dd0c2e28780010aba154c185800d00ee361a218c07713d90c2e1858d890f7a01dc21847bd8002378428747a9836606bc1788075024510c609389ec8617143c00e800d00a610c402a803310aa1ea43f780890f564384885830b1cca212470b430b803a003402a80530002253c42a80010f7a0c2a3f7ce891c4e39b430287ee8f7b181493a47a988620074006805300a2374c02a8ddd0c0a00cc2878855000215740d6855301121eac870910b252a456c24c82a90d9203cc09384ca8863007400680550861143e00087f10a1e11948fc89530a1e1fc4000846523f23a342378eb68a1f366c6a78e5100ca1fc443b8e8d0076215400081ad0366143c00e807710a237140418e2d0f561ea416390e1106e03d48aa84990f79143e6cd87f1036206cc2878e2d03fa014c018450f8fe2353c6cd8e5110aa019443b8e8d0076020c3d590e10c0a2144028850f1bcd353e6cd87f110ee3a3442a8d8900a2014c6f38e2d0c0a022475b87ab21c24a82287c50f1d6d214643b8e8d0c0a00ec42a81ad0366020c6a787ab0552438442880f490ef215400081ad0366015425980f505520b1c71688771b12394243bc03900ca020c3d587a9221620dc8ad86a70b8221dc7694da780ca22ba6d1c5f51089366e42a924b10aa192a6bac5f70c46191a3f8c00d00fe000403b812d0fe21fe242ac0011b3621546ba825109a235c46ca826b1ab1366e42a82771e8121566ba82511b363654268800d00fa21526cac0531b29366e6ba80c704d2253a6ccd18902fd365630982c7044935d66ba82511b0611fc9378d8d8256022c0064d759aea360e00e8049001935d66c18e711aea096c7284d839aea09d412f8e409aeb06c40d981ff00de00c2606c125001908260d881b3041122f62f580308003000475348b98c060ce445c405f876e0e940d681b301de03cc02982cc800322f40008da700be0edc1d282cd025603fa45ec05f1c6235d401c8269117a37240308c0d01061ea441b80011b4e0edc6c18055075a362472a82f305063f4c16f8bb708f63b3a6c4c1b1036607fc03e80309b07017c7188e910c0a011c2a5855d096a22f46e480011b4e06b40d98d891aea11ac0308d830106353c3d582a921c203d40288deb25423aea6c4c3b7074a06b40d98049059a03d26c1c05f04d238c26abc2cd01fd353e3028047177345fc8ad48bd80be00046d383b7074a0b3409380ff8aba06b42a581b301e603b402a84b480bf00046d381b1036607f4029803100be03fc5dc8e550002369c029855d035a152c0d9807100ee35d46e488bd1d2212d401d80f505520b7c12e9117010522f603d807700e235d402f8e0701fe2ee472a8d4f1d9e188c45e8e749a9f381c6e48e55076e0eb41d9847b05e639d41bc82df06c2316207fc0ff181a35d207fc07101fd2ee603e80fe846b09e404440ff8002369c005c05326a900060008dc9018601dc0054001800235d406180710015) (q (ReplayFast.packedGroup 6 0x1d8aa26c8d71c0d4a560b19294a897029c32c828a91d319bc474544982b60d4aa23c63121f151168db84b5288701548da50b1a1622002a20c57f096950fe31c8734a87b1e8c46e543b8f8a053a9ffc7df27fd50c62019430a457448c1de40bf8ab602fc249922aa873183c30486d0a86f132c35985ef266650d630a84b4a867155c2a48506a8631e049ac542f84224c02a16c6911d214fce31593f2a85742f420c5429a34e00748c954278c9e1b52a12c45d28114b460c792d0a8470ec41a282cc869b0f6c167834d038d43063c286912182107aa10c45125260154165541f88021e1420f53d787b6086c9eb541d8b4e1ddc3ba86bd21ad506e1ed87030d2e1d729c0c71502e64e02a0cc7850d221b4aa0bc66f0da95056139827704ba3ff2a09c25b1e09504634f92e0a81f1aec17b540d87a642caa05c6930dad50269669407a4ea17ba9b4c1f107b64da29bfc3fd0b324dfc9704db78b2e36daa02c1a30519500e36387cf0c76491a84fc3fd213d500618c8378a7b7030c9ed4d5587a615d46aa53ff91aa1d4a287c50f05954ff60d08282a7f74a5c90253f99ac609d46b953ed87b64fb29fbc70906a14fd632885eea7e718b43bc53f1a29e469c16853ef87620b2a9f6c21d0c120d429f5c62d0e694fa603680a9003e048a9f3c4d103354f96273855ea7c713cc2ac53e18b2e0ff4197817d26fd4f7e1a183bca7bb050c0d253db8f4635729ecc3db043605a41a753c981ca4f2286fc3d321bd4f5e02482caa7ab01cc8a7509f85360bcc86780f90d3e427c5cd53d3a48e4f4631882f4a79f0be41798637279b01bc12653cb83460d3a9e4c3db03820354939834ea78f100435d90eea78b0a34142806f234149460379250a13f427c97053c389e61d3a9e0c29b21ed3a563468e94a1ef102c87b53bf8d6e1b6287dc58321f54ef62d084090e5e4ec29ddc571094a1d429dcc0eb0b0e46da959c57f256504de18d8137069d4ede16593b587620d5a9d9c3c70e9d4ec635b8778a3ab08f432891d505ed4ebe38a81d2a1ef1aec87b538d8d3e4e329d6c19d1bcd4eae31c85eea753168446453a782ce0d529d2c7150d3e1daa9d1c211059d4e863629134a73f1a4c167539d8ec64e6c98d51d5a3aa0a2a9cdc2a324e94e6624986bd0cd94e5e10b834ea52b085c1aa526f881a1b1417a863b221d030693780c110a9221e4439295221d4e563828ed2a727486c25c53598d6e4d629c8c5a724514e3e0b1834e8ec31a3c3b0538d81f248a29c5c5a70d6e353a9c4c0550a0d4e1e0cd81a4a70b068499c5383a0b6237a6e9c3a90762374a9c0ce0726ff427c0e7507f9c0e41fc0e7537b8b521aec9bd537da63e00c29bdc12124514de60d0885503e14dde1a780d501ca4dd61019272a6e71ae407b536387e24d8a87ed2e121fa2e6a9b8c18d1bcd4dbe96781f0a6db129c80f52b98a864ae2878c6c721e14dae1d4834ea1bf42943eb83db0aea37fc6ae87510762437a9b4c15f26b54d9e3a4829f07794d9634f86d4a6c7232c46a93619bd6416a9afc18901814d7603680a8a6b703ac92953598b4e1dda9abc183254d4a5e08e9296a6ab084414253519186141a9a7c4db23814d360619126a69715d43a8534987f207428e6c11f23994d160d8831b21694d062ba83d3268206ea942c11b25094d0e10d816306a94c3e0b4930ea683432c400533f8a9e3ed299dcc010712337a996c21b23254c868d3801d23494c4638f83529d7f0f6c15e8ebea6071c241a952e382ae05a401852cf8316379a8a8c57f22a142be32c90aea59310e425c52a38ca61b52950c3551c92142a8d4c3dd23514a761f683ef167d4a6e1ed83b106860b2a94bc1170061221e0c0888700ea215294ac391110e01e40ec529187620e8c1db9208a5130ec41d18350a50b045401852838432029c146528182a600c293dc31d0dd949de1a8835300ae089257bc5710aea2bda878c40d21e149d6249866ca4e70c6c018526f8b5606240ec526d8b5606740ec4f418afe10e47a08504a4b7232c85081d0a4a7161c0e350d78e5a435a927c6e70e71491e17a91e305f1490e31c8738a45f1d1489a855f0c721b9c2908738a42f0a8417e40ff8a96157407f84baa41701542415209a18a485c1de4b5f87de0fac5af517f87da45fa8f1c075049947767248356a31b1adc2d38409259e1de28c4c451090546068a791a7217545fe1f58c5ca2eb0c741de51738bbe176c39c5171863a0d5a764cec906ad45a61de90c5053e17ba8acc05508a1455637385eea2a310e425a5123817a0a9a88bc21b059d443e2d5840f0ef143ee0b681c6a1cf1b142f750d78e4e17ba857c239014e0a2a851c0a70905424614f848ea11b0fac85f505b8f4a106281ec6b91fe7196436a4fe78b2e07427f2c3ef03a13f8e35f848e9fbf0f8407590c29fa7101c1de4fcd8422360c1a74fb5853e19b2755c6591d553dc60be8f4d8b2e073a7a0c55509693b9610c828c9dbb3924112804d09053b4e21c850a9d9f08642f74ec987620b4a75fc1c1069d3aee3568eb38d6617ba755c0a71d4f08441464e9b8b42132a74ac3db043a3a4614d82cc9d1b1abc35a85ee90fb06cc43e45338e8214ca6dcc59d1b711eb612e87ac94bf188c52f4e89878e4cb2742c4691fc512fe23484be9bdf18546f74ddd891a377228ec58f0a391ea66c487a89d03) (ReplayFast.packedGroup 6 0xc04a9d50358ef6349c3c080f9206a557c5218b370b2647faaafcd272ab6279281ad0351486500e1f98c2513d540d6aad8ba186022cd24ffc9ff17413fee5d6838918551eb67fd903520423d6c78a80410f59494e229924292a7254c92949ff85fe27fa9dac6b70b4e1de400f801d02460bd4a01863b042e026c9da828caa97057c35b85a70ef20f743bd9554aa774cd450c4d278ace15942b18d2694af295c985c52d19f947fe1fa930aa3bb076c1ee81ad0d6e169c3a2831908120ef486287790e4e1cb4aaf90fb23fe47749b3954aa3bb169c35b84cb035a169c3a2858307ba102418c83bd21f602e435b8779218a155424990d7054e1c1c98391dca3ff0c641de80b9218a049ca9d8379295e01cc8ff555f8d6e169c20487790ef60c641ee815f2aa95576aad8b15aaba2c541808b12aabb0c0c1828b26aab7164c1f7930aaab33dfc81a8f151ff60184aabc25d0c9155561a986e12605554e0ea929706364a9a981d45b2605552e1ee816d21f60af41ab87070bdd283641785b693f7552c506830513f54ed63bd86b70caa1b3c2f7870909264ed4336555194fa29ac43a8a1aaa9f163c28c554d8f022962aa5c301060627e2aa4c2ff142543f646b90a10536101487e4723a9861c8c7b85547804e00740b85515891a038c8934b938996157c26e8e8c8e270fc41f78b9284473924111871309714d2e1e987d7214a35749a580c32a29551611c811305e5431e8638750aa8705840e3554184820a2aa9fc44d0a1554f62c187ecaa771e5c1b85539aa3617ba0e1c1c3096a4692a9bc61304510c2e18595358056009c0915155a2aa157aa99c38b1a1554c61cf875eaa5f085c04d8282aa5b1ba41924a97835206ac54b54d7830a535a9adc3e126b505ae2c183e101ca05aaa67c405299d0cfe188833eaa5716847184fdb83ee3f6c1185529878e1d42a93c4e10abd0da616c8368a2d718e48b55525879a1d4a9c0c40504720ff42cc8df327020dea606c3e31819548ea5b87e2aa4304f42af551f842a0b3aa8ec65527e90cfe1e5833f2985546e0168029024554663b6909121ad545e1eb841eaa2b19bc16755138dca1c2aa88c5a70bde435c3618778aa1f1cbc8f3550da19220caa85c6eb09c60c92a84c385297d541e348917b0eb9533620083d7299953be68594ef19bd5416190837a867b0c4419e465d8a861972a81c239080a433a9c1c3f12705540627286eca9ff13940a054fd91be1da2a55d4ab19bd53ee3a38323077953e685088d721f953dea6190cb1ca953d60c5920491bf0f4c46f54f38426487e04d828c8de71bcc90f48df91b6237c82dd4b720b553c60fe81ff05090cfe0a6833ea1670124077433191961f541e590b3066220021b6c71b06d953be1c28cbaa9db029c0d254eb80920692a74c6590db51e6e142879b0515539e07c81d2a9cb1b8439a54e38c5e17baa70c5850d1e46daa22c5850d1e1234a2254df8ef6361aa6ec3fd0b3214340e780f902e6536e6d583b11be5536635d9306a70b4e146f954b787a652da474c0c311d1535e18f8df2a5ff03e46d5479b809a4bfa1b5c71506d505160a281490f35534630994d0a9ab090c17954d3863e0ef2a68c04d044d533e85088d720fe0ec487e54cd8536432446d87e321f9532e30682cea993521c2aa9148a98f16848f354c58c16142aa61c3cb0ade05340dd48d18aea053446854c1906652fe1f58418a1930f4c2ba87d7214a432287ec3fd21f952ee14d94ba9ee30fd47b854bd8bb61c2aa5dd4030d8e433a864cd5d21921d42a5cc7d7037523de02d88f686771f6440c833aa96f1f5c85290b3066e2002a5ac6090e154356200841e867f435419f53ff8aea0f4c9ff8d5ca2f70b44166805322f552ce016802301dd52c671094b104d609a478b54b184ce3882a57c05300a20d3a9b9c77b26e552b666f8d4929571c6c6a0544da89a20c2873c6bf21cd52a632c828c9ba73a346e954a786325282a52c35300ae0d42a51c1c11b2a0d52a50c1c1253d450e8a18352a71f085c9c74deb87ee37ac3ea549f8b320ff40e7549d87be1c142c0876297370ff46f5450d87fa2e6a25ec57f097a1554286549ba8f601341a754998d7648a28eec3dd02da477428652178c66485c018549784c63c3aa4ad1750bdd524e2d581212923123436384caa91f18343048354a81f0484a07548d8d3e03e417b548ba3a60bda2f1c5e90bc61ce2a44c4db290f10e4876421f843e0d52a42c63b0e714e0e9c18768a9070a8496f5481840207fc17a546da39a51b2a3fc5a30ef151f61ee90fb02da4a7a88cd2e107fa166488c547b869e516c11254798ca21b52a3bc23d05ed51d6a1e87688e771d2439d5473a8d646d2a38c1211bce51bea34807905e551b617b931f048600c21b3c3f70b32381c1b381cea2eb1d1c8ba546b80a2014c1aa546985f20bcc31b824ca23715fc88d530f8b0e0f7498754678d6e132aa32c6590db14e5e271855e82d30f740b49396a8c70d4ca2d9461a2ae1c22a2fc1fd04060d42a2ec4cb092649fa4d0c9a100614a7ea2d929f069d41fe2cc83fd2142235c83f545b869e185c1a949538b4e254aa2cd2df006150de426885b095214fc27b51a9891a132c35694369fa70c647e94ecf82da46a41aa831d1d9d515e2469434a8ab1fa41ce54538562200aa28c3510c2649daa27c5850d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x562e3a28409218a4632a10c5ad0d6e1b54ac0866f018e162c2d387450d5255343bc83a9073e0eaca1055818c221122a10d58b08c6138ca1085e10c265602a10d42103fa17ac165869cab17179422e84e72b0b04ec09e81a4a843118c27092cd0e125142373c0c12afa04dc2d686e6a2b318448ac46e782261dec2c581290d6e1b5433780c70ef6169c3a288cf08a61aa43738779073e0eac241861108a25084010869d0bd2139aabec0c10ef61b3cabe9584ab13012c9405587a8d6359407a5585a266042408685a7024e04a4ac285e10c1a55fc0188153291d561632d85e527e61c241d4839f07560b4493b55838c5e231c354865b09c617843069581aafe00c29dacb71276a2c8258cca57162b2c5458c557d88a6130c0608113021a193c12586530d9e16b409b877b0b16169c35b8745024e0034354957d0dce1de41d4839f075649d41a8895322ae17ba373c76f0dce494c2738185280155fe0b1805caafb16b42c581fd2afa459c010805709ce0c748ab86e70ef20e7c1a94b37984a2cdaabec3db05a20eac14f916b0ef155eea3891d2aaf307c409089faaaef0f141e183c71581221e038804d0151030635b88870b5a04dc3bd8781018207c2a38d3bd11911f862c987e1039d03062d384cb092a103c887926d10aa18e40c585290e7217b418e86e1018255541aa821b252a0e8ca3889faaaeb01349ae51cb8e8a0c648e55573a2e64392ab1c1d5034954660b19518aabb1334501551982a64a5a764c3db00aa016476448878f0204dc443912a9b1b558c4f548c38d6e169c9de840908c61cb43bc48878d6e230c3bd910f0c7236342298725110e495434990a30e12358432d50a3843a18246b24887826e103c2d386b71186443c6c68121277a221c39284530c72045c851952f01da477436a94f1266547763678655089e12e2851c1212ab924d64988935060224e26c6c6b70b4e230c8878639081e06bc03b874508c64a8c6c683db0d264314ab8951901d21ce4ab59297063a1b8415e815306ad363635b88c30b4e01dc887863908c604840d781370ef61e043a28d8d0e721b9c8ee86cf0956428c4fd51dda3ba1b52a39d30b1a093636951910f0c721c9c6c652a38d164a8a6c6c3190e1251ccab8933303fe3632ab8c6d50972196490d48c38f0204dc461912aaa9b01dc31c800d2ada118a9b3c5ef290254e2917c15302c64732461c5ad026e1dec2c586b70e8a06bc887956d081e1d140d7922f07b643142d388c30d6e443c2d681370ef6162c9b353f786364fda917d22f0b4e230c09086b7221e047408b81af0b5a04dc3bd858b0e8a55b4aa6556f8bde1c240fe8354aadb1484354554d881e221c88785e322e61a7436a93f30cb61ce42f6831d0dce54bc018935f27ef054c0a0522f918604dc2d6922f08a6103c3a281af07b6431435b910f0ef6162c2d393678bc645cc261916aa45f114c46181210d6e443c2f1877b22e61a7436a878123bb19644fd48c38f0204dc461912a80e701cc03a940091871adc2d384090ef21cb43938319026e06bc46180f3232652cc1ed936700a2086c96690d727ee0d5a461c1af0d6e169c20487790e5a1c9c18c874511860f6c9b390c5259a435ca6586d49187048446151c18602286a5bfca290602285a3a6c5670aca2dfa09bc1e3245e1d348ee81db026d37462b393b2918755343f6ca1b060228b209bc5a70d6e48a41ee90fb02da132c2aa84950fda03c49618377026e4d541088dd0826f169c35b87ed0e8a160c1ee90fb02da06b48e085070e0e486c461844d0daa06942298457058e04dc0cd47ed8b060f7487d81ad00aa52bc3f683a9076255aa917c1ad0e9a160c1ee90fb23ba076c35b81270b4e130c9178d4eaad71de48ba92428e9b078c3a65561a18a49ce93983bcaa9320bc2da4a25944a552a980d56723ff114c6c1d33514e11d360af83dd0ef655843a6821126020d3c6c1868d23a11d363a686b72ac24b0c3c08a59144b28b41818a0693ff10343e791ff05f127ee4fd8a252a9227fa808c2e305be4042ab0c15f0b4e1adc3a6922907ba1dec2658547092a071ca5d80f0aabb27ecaa654bba95e51ac8e8860f27ef182436a50358bca176c384495383fa080c81a474d92a61d349dcc69327711d364a991dd035a1dec3a2874d081a52ec85a8e9504224744980474d83c61d3263bcc7d099a31da8ffc3b12aa9295eaae8c248e9b55844a991ff07560fa41d481db0f021dec07c83dd098601dc9c593f1217619bc9fb859303a21f8c852874d14ae55a6229954a8e9b349c73c86ef0e9a28bc1818a08aacf16b492c5565971214b45c1556181f21dec69391ff07d230944a983ab03b61e04261938b21764fdaaaed55b07f20fd462b51ff8b4e1adc0d683dd12a6076c8ff8778a80701cc03681a4a7ef27944f5830313c147fea8d863900ee453c9f89175259940d62f685e127ed2cdeaae8b1996322cdc17f8b2a92a7078c81a840d07d20ea48ee81db07ba1dec3c086b702be254c69380f900ee048c00f93030bbe17a434e9561280647fcaa55403984a558c5219403166d558e4f1830113c9558636a865928f5557e2c983ef13d9552e67e853119d54ed61c48b60a06b078c81a53319222074281ac6b70b4e1de41ee8745035a43148ee81db02be552c1d8831b063a4ed48e6895324a640d4aa691ffa662) (ReplayFast.packedGroup 6 0x38b45464b3781be00c2570c31b2305295e2b38569156122f659b8b152ab60fe45da411193fe049c4ff812913fe1adca7f86d50f021dec09b80c1178204343a285a7021219bc0638baf117a1a3434083db02ce044416583b1075608041ab87790dfe4eaa088c0c1026e27fc088878102ce1adc3bd8bc129fe043446186d50e8a042433780c7175e22f457d81132af603e40fe8e89221a4edc3d683e90a1611743778a570b2607443f190a1214a21e48b185b5180e31dc1818d070a5e2b8252bca5716e12ebe2bf84d122021aa4231844509be488a45ec66f018e130c0898109021a044407c85a70e8a19ec2318fe1025222f22f5c5e10bd61a7245ec67b08c6136c57d866f02ce2ebc92e83550e0e13fc34e805d1179497618d925c975f059c72481a50a161efc377877907d22c542c981d10fc64284852887922c62ebc2da8ced099a33d233dc5db0cf553fe5e089ff02120434a7f80c0ab3f1f8cacec7d72b0d53fe317921b0cb61784383850b02de53fa5e0c9ff02522f029dbc1fd2b421bfc9664bc188aa130c4ff8109021a169c06087451782120c21f84412b3e19bc063871f2b3a049c9db822506a94ede1ed93b72b4319bc063874503fa3a2496683a90ede2262acfc6b70da9567627f84fb0d512f0606089ff0d9e04dc3bd87810ca6486c22a84530d6e044c086811101f21d140938e6d001a059c57d850b0dde1bfc0d281732b3a0c642048b19162a164c0e687e30fae4294ac38bafa766567c5e08301175d567e18195a0ab3b169c39c819b0ef200bc1d5940693ff04dc3c085ad13fe07c2ac6d20305ed562e16782cd232a0ec4a575351a6a21422ac4c70706a12bee2b385690aca2beaabec6ff113155ee03a957caadf159c2b28a6ca9ff056c0185461890610e421f869ca893151c2aa87070c1614129c9c01f003a048a951c2cf13f527fe35b910f081e03042d389ff099649b442a85550a8e494e31c85290316142437f873893ff03044ff92532aea4d740b780490f02048495183db13f54a8e3c0834f07620b2c4fd52538dce0302927c751141127fe4ff80c0a2d3059c2834ffb87b6562a76ec6ff28912c661ed916893ff1adc08e81212afa443c20781d502ce1b9c04e9553280217b492946e782ce558a060c0c10b4e1adc3739229021a123496a89ff2b32049c0948b192a5e47741454b198182169c35b86e72452049c086848d13fe230c96a877b026e2c0408880f90f0239b433786930d162c64aa589992aee3b74231933309c21c9493d87790a561bbc1f4817314ae072c3f190a1214a20c48b184191ff60c041828bc09dbb179431c87090ef20ea41cf94509cdb4e4c36a49ff8d6e03042d386e7091a11543bd92290212043496a812702524a8cab886cf0cfe27fc146828b29e2085c1bb80310bde0c640a9818529fd27fe35b85a72452123409395710cfe1a4c086800d254604a422a87451cda27fc2418edd264a4454927877907520e7ca10d46106a12c062b385690ac62c024ffc31908120dec3939401033a55ba373c0c1026e1dec37394212af61adc2d384cb092a0284096954d03fe01f4ace9599081a4bec1d189fea6db4db4816558799e630c47168aea95c333b44008ae09333266429889acaaf71adc06094210b4e1b9c2658495092615742aa877b2af601c4ac486d5012a561c1ed80710ef606840d1958d12a61de401883a90281561e34e85e10c26183cac3558980e218bc32d85e10c1a1824ac3d58906a955ee37394210d6e0304abd85a709961254249855d026e1dec09695870daa19bc6ca959f2b1a1de41d483db018652c41a886ef180e4ffc557558d8d1a1dec3b786392b19567e35b86d50d3a03d4307946aab0f1b3c317865b0c1a1824ac3555995e2133457c54218d6e03043739421014a1964aac812ca843030405186e7025a1adca1095598daa456424154218182028c373812d01861adc2d394210ef210241f483ab073e0ea422b91352afa443c2298455099612542aa877b1a4e04dc3c086cf0ca65564ad182cd043607f401894092b3a050493d81730dde51ccacf95a508324ed484a87e30fae42940de93b31619568ea5d80f4ab3f0f141e38b0caab3349cacf82a9059a086c0fe80312b3a05040b987e1276a5562acfcd272b462cdaa10c76f0182028c37381370ef604b435b845308ae11542d384cb092a124c2ae959f0e7217b437094212b3a0d52ad2c831106642843eb81bd2aca2c147b88adaab474044ad0cbbf18d20c1460b559fab3e0674ace81ff2801567e18c87272aaa55bc1ed8653241603d2acec051250156664618376aa9b54bc95e80f48dcf030409486b70b4e55343bc84092b32030437381370ef61d142d683ad021a044c2c586a906ee5674367828aab3b0eac1cf86d524ea194432a88c709c2254c2f7554dab32030409b877b0b5a162c3a281272a99566e0ff8282ab33030437380a52b21565e3eb8e2cab2b2cd41808b40ab272a1c1808a84ab231964ac7c48325260a32abec5a706ee489c2048778a9f71ef41a850dd87b64372a10c5ed00a603d401883db057a53ea927c6a90c7255b492746e7818255f43738109021a04dc3bd812702525082939c5e10c26183cabf803102a60d52744c3db057e086c9394a57972a4ed474447ad94ae4ed43d6558d87b61d143bc90c521ca4b348ba82bf2511)) (q (ReplayFast.packedGroup 6 0x16dc2d681d703e2057c1ed80a50f1216240e381110d221d8c88a87031d7e4a6436a94458c5e196a99ec3db04364d0c88a834e83af16b48d185b707b606bc0eb5321878a06f292ec20105994776309869ca3a33b9c25c4a6794de13345334f51a8d64692785c28b0daa19ec87c45b7822202942d68f510b6e51143c483d503be511420d81e52aa647448ee8f0b0daa19bc06351d1842e4e3c94a957f0c2a4742785d36b23ba1b54145879722ea518a693c4e324b916de2db874307be1e142d68f511a4e07c40d78f0aa3ab272c18089cc9a4f0f7c0af81db0b12071c8d2932123aa008c94a8755273916de2d680a50f12077c08880f903ca349c99a94ff2a7616dc4f1933d143d16de71687d70fbe21ec46a85b710ea1334532553b93de4cf453754ff93be4cf44e34f51a60216b405281111ea251143c483d503ca554c73686cf294f40c450354638c7a4ccaa11c5650ac629a299ad5512a764cd446989d714d21e8c716533d87fa30927a8cf510f0a16b4abc83df02be076c2c481c7253e529c8d2932107520ec4a3582f5248e1d5499e52dd856a00128f1c19328013d462d680a50f120f5420d81df1ea21b5433d91f528a20ec418c91e3248e4e4c96e93d3a962281a7a8c5ad014a1e2408881e503be106c1ea94ff0d9e508c1d8831928c64f4c9c991672b325574a9d933513b629a47a88a72ab330014acc8bad1ed70ad41598f6aab33099c1348f12aabb5574500558fa21a11243c8861506a940c6818827304ea3cca818cf1504ee40c2a22c3df0b0a5114a27868f262d55ee18c940106fa09f48728350aad7560436a5553a97646d28fac60f23ea1a72a7fd4bb2349518e8c1902920c63ca47b38273056e27e2a11d4210cb649dc2f28708a84318243068350a307460c531541584ba09dc80753f58d9e12d43acc60b089d044608886591d4e1d629f2c5670ac633fa9dbc05906a94df638d8d04a68f0f7ca27929306a14be650f8a31060229723acc1110cb21b5433780c708aa1d641ea936b0516563c33f933324da45d41749122a4db0ffc20083768eb316b405281110cb21b5426184c708a619bc063878907be1d643aa885126d639e41a9951903e12bd62b485650ac62bd2764c05b1d91469e78b85b310f221ec85087d703722a745848f7115bd44561ed94229f7f0c6c0cd4f179a8a14b469e4efd80462ea61ef8b9fa6361d8a589cb9f17622ea49f08b1297832144a3144318b2236ca0e1c02103850446088845308aa131c26185ad17823c5c1ea878512a610c47df86cf0906184488a845110a23bf27dfc4310f0a114c03b84c709861b54329921b1f7d10c66c484309f7f0f5420d81df1f7e15242c584b9016e46d48d3937521693efe4a9885128c6054c917803127e202f493b91750e113c5e5e08111014a16b43c48f170daa1a2434791889e2f16b4052878907be468c03b84c30d9e486c9299193001a3c2e0f881d783ae558c862951897830444229845500ee131c26185ad02c649b41ea8785297600345e086d51f7e0d3c02d84829e075054785825f04ea3c0a785d4151e16096c78b4bc18d9e194c5e0526d8222058c2d6956303e1494e2c284b490a30c6c4284ffb8a8a49ea6bec5df1af93efe0118021063a2144999858a9f6b1a2434784509dfb4954999915728a12f0601094bb1cda162c428946300ae5082428c3b5063a4f92088c45308aa131c26180a50b5a057c1ee807703ca044436a88510906184488a84510966071a5d7c5890d221a3c8d281c690a3076c0af83dd0042120c0d281c380b648c40cd411187ba1b3c90d80c1004204420abc3dd26ea0d4c1a881fd25c504de09b8f0904a63bf209bc26904ba3efa088c3dd0f1203042c48763005e055c0e3931b1f6a070a060c1ad0f1203042c492f90ec503060d68789234616242af40a5826e030408880a510a2028435b85a7099612542499229025a2f049fa954d26d62eba5e0c6b70b4e132c249877b0cb21b542419461258a3fea5d7c1670d6e01f4464959909b64974206937c90a304dc2d386b7014a03043c085ad099615542a381f1081e443c936925310a9029608880c10d6e169c3a28bc1022604340849347014a4edc0928851175d4ede35b85a70e8a4edc052c48d0afe029432c84550daa19bc063855f09ba4ccca24c1fd03fe0a1a9fad36b042e4a5414687070dfe4fd29a3cbc10212043408981290ef603040889347276f4dac0b395992a5e0a2c01888c709be49729a3c6b7014a196424186d508823fec2f58031266e0a2c0c283769ff719bc06382111ff60ddc9a35223a446278a9d5c6cf0ca219549cd9366a6d707f4acd5351842e0a32911c9c71c5a27ba3d3c5930f4e07325e0c111018204dc3c08bc0a307133453550d1842e0172744c6cf0caa49d49b34c77889a008c2f74bc18e8a16b40f881d5035e103c0908167266e026caa982030bda17842f38b1911f227fe478830111d91576a5780f4858314bc86841118d6e169c4ff8111099615742a3855501821d141608bc10daa059c9a8850723f204b25e0c62f2892196a160c77b018227fc08886b70b4e132c24a84930a8e1554914845508ae2f0436a932f0d3a4edc35b85a7099615742aa854708a62f0436a849324524cbc34e8ffb07b6028c0b3812d05824dacab54bc1a43645a249cc91b2ab624e25dacb691656) (q (ReplayFast.packedGroup 6 0x48828b3ce9b08c545662599158826f459c09b5311a36e460c8b8ca1b20c60adc7b34f7f892a3a6a744c3b1063a501a5efc68f08aa45c2512c2a50cd9065e1ed8b9f1aca0d4c10e8f7e820b041405285ad284a289436681110d761acc0828ea7032e3c0c74483db0d962e7c0ef86ad0d661aec365869f014a16b43c486e7265a2bd4aae8c09177e2f7c1f685329d13289408283db0d962e7c36685a9035e120c2608e89087e3aec3a3831d0dfe4c42744ca250d9a16b405281050d961acc356848303be0f6c5cf878917524c6c2c28e8897ef2fdc5f1852d17c92fde298852f17ed2ff65f5853117f93b26764844a9f6b17bc14f9408944b041405285ad284a2892784c3db2b1528960ef81110b5204142d680a50f124abc7da8ea72066474c17b8a251e114abe34883db0c5e132c5cf854709262ea2784ca07282a3ccc12f8f089f6b04442d49229020a02942d684550996151c249849503be0f6c3c4869117523bf4a7f81db01dd3bce2ed8462820b041408880a50b5a3bca7adc5550a8e1422779c1df0b521e24a4e87050b021b2c2658555255d04160ef85ad014a04447798fb50d9616a426585550f121d547ad81ff0c7a01f4082931d0f7e49ea7adcef30d9e0a2c7ad4fb58d9616a4265849324521b3c22a84830c221a743aa8fb4a2e3120c7dac3df1f6a4a4c011805922e24c729c2c3cf03754d9e1ef8762a553552446e525da55221e2902c591259540ce20394f484930ea41cf8350832f09241258407032e48127bfc31d1d753d6e08889fb08162194ab394a69def52840e34ef3822202942d68ef326d63bdc36686bb0d661ab41458ee503be1e2498d8ba90a8a01f48c28105030249ea77bcef326d616a408880a50b5a132c36a8547092618bc5d493f89de7077c77986bb13f503063c483df0dce00bc0604ef38b52044426586d50a8e124c0ef925c841f3d6c1398f351e3e3bcc1078ef69eb73dfc8108f5b041e40ca92ec62f014a16b43c483df24b94cb61ef86ad0d6612342c2944f24a6515c77e844ea4bb1d8c98d820121ee27ea8a7d2290996124c24a862f1dfa03c288acf03140d3c2e12982691e0d3a269498d64973f07f492e494f87b60b3499682d08dcf1b9c3c4487d8b121d8a088c4c902211b9e2c48b9e82db0fc42994111822205b42db83db014a16b43c4887d05363a5420082f50dce1234349925528820b34318843927d91b9e08886e70b5a05b42db80a50f1221f408f8401129e059c14d82f51d2a0f6c88a86cf0d023a9c744834f0632474a744c66f018e059c10d83db229e11342859433068a42d24a7d48105360bd474a83db035a43ec8ba894f058e4f224a7c6d50c62502243ec16d0b5a04442db80a50f123a24367866f018e1a3434086930dce106c4a7942902ce3a9c9c983db034a500c8a793d502461134165850b286621f24a7c1110dce253c87d4e8982da044437383db27e2059ca014bf38ace15945f9430ba21a142a0b6c6e7022202942d68e8902da0c2c0f883d50f0a106c0b38119023e1b5433780c7034a3c2c246857f0d1619fc9c2936706361e9a9b3c3530dfe4d9c31e845d05164eaeaa9819aa70b0c649c2834f253e3d4672484b69e1719bc063867b1e1654e4146821726e93c2e39d945b0d390c2e36a90fb27561c143478f5082db16b405281111d121b9c0b681f107aa1e1420d830a975f159c2b48b0c8617059ca8d93932a6a1b5433780c7034a500c09180bd22ea0c2c99987a728f618f414547a7876a0c649f3430b82ce500c09180bd034a05cc36a866f018e0c2c9c980f90cf62bec7c994330a16118c1de8193068a3c2c97294b12aba1e9c590430b82ce0694a3084530e92199c8c3830a82db4e4c36a83dd02da2ebc9d5c1e50f113a262d680a502221b3ca4e87891d1212342bf91b7288211140f291b49d1316b405281110d9e52743c4841b07aa1b9c744811f273655e49e880f3001a51140b3957b0f2e45d49d5557b85ea0ec41a986ff275551160b3948f28894f46a40816d21f6523c7a891a50dfe52bc2f783b127a155e632786531fe654e493b86ff26cd54e61d88319248d3a262d680a502221b3ca4e878908361b9c9c98167291e54e432c844d0ca2059c28594030dfe048c05e8e88aa73044437385ad02ce523c367949d272602943c483d528f60ec418e92750c5e54e2619c3d31865554e010831b02b651ea373c6e7022143ee1ee90faa9ff07f410082caa84b16dc9fcc1df0f11453e03b8455229e45d49b34ae189be2b82917c31d2af9460623890409fa7120ca3084410e92199cab04e6d835e3f4a713c3cf1c4d16de348949c83af4fe413982771ce504462db811103ae460434992550f0a0f6c20d8e6d214648bc14d90cf059a18c49f6c2110cb548be34995529cdb49541ed8121022e04740ea8e6d04221954141957b06ed39b692a862f0d260f6c736865b29764dd49f6518183ae07942db83db0f0a254c20d9181023e046414d94630596003410d9175245e4dd4981518183ae53fc2db83db0f0a254c20d91812af21b54337868d018e559c03b9424aaf30f6c367955380ee4fc28c0d4ff0b6e04448c0542587b6453c8ba9424a303563c1ed807727e24604367953ba06255748308f29208211c45f354ff83be075aa31d4bb01dd4a662c885b4a22b0f6c08c829b238e0b3402980ee83af) (ReplayFast.packedGroup 6 0x468c93b86fd0eae130c3e547ad8b5a1e241ef875528be51441a99295250104461ef812d295e044407a8f7f0f59044608886910da91eb61ef94af0cba03d401680b90f5a1b3c317927517511eb61ef86d50eaa51445ef88c90515070e246868f24a616148db80df0daa182c23d844e81ff0c0c55740bf818216b40528a570f12078c5e081c3117a1b3c05f865126d6564407f810d021243e4a9788c700621ea60a98d2681ff1974096837717521ea4aa640bf917a1b3c5e080c103c62bd42d680a514ae1e240e181dd07be02fc08890a3173e03e4086812725ca0b3c168929304360ec414f87ad01fe193c229918f0bde4c6c39b950081ff078c57a81dd0b5a1e243fc954b17ee3c5cab2955f10ae0c0c23380fe817f22f43678a57018202942d68789017e114c3fcc45f07be3044084862f0cb6523ca10816326e90d1e3ab9582817f22f43678bc10182078c57a8a5703ba02942d68789038610441ef91a3171a193c32987f9021a049c00680bf1d1249da05fc3df0dfa1d5c05f831b068e4e1a05fc0bf0f97131c35487cb09ce04ee09d81a48ff304b474487f90aba02e41de4b8dab1e304407c812725ca1eb4aa58bf72aca2e34aaf4c118cba18bc91c9366917b295c06081dd014a16b43c481e31782070c45e8bf386ee0a2a45ec5ad014a1e241ef86d50eaa517c34486910cfa2bd493b831d24fe1b543aa8691014a2f7c1bb8f0317ee22f458a90110699070e1ef811305ee1974096948b03fe18f49ce86cf0d1e1d543488bdf252a232407a802b03852f0606085ad014a295c3c481670e0a1604285850909be484c0868109223a0d525c6c303060a304c2668c1094af07ac060485790ae3fdc12e8f1090af09cca0948518b22164c2c78b8c8f53124c05c866c8f4f16442c989f68dcf432c43a45eb9bfe35741d8909c88770fbc8b2438d8b260ff46d9434d97762f0c9f08bb2841f4dac32d41c39d36117c77d411187b61b3c5cf81110f11055e2a8855b09950446366865d0c5e1b3c957933f175104160dc8aae81ff31649f08c728183030408286bb01fe3a9c4679114820b03fc06081051d4e106c3c28111014a1b5492a919d119e19bc78180c717e6055c0e1820f2aba2abc60485910b6a21ec852924f07a62822107c3db08aa120c966831d22ea0afc1a787bd2511070e0f2810482af0f6c01681fd040653fc0e2834e820b03fc06083db020a044405285ad03e2057c0d281570d962e7c35686b30d961b9a0abc3db0cba1b5403d81c7058e4dda07fc0c107b6044405285ad0d9a1b3c32e8b9f0c5e03fc20d8157041e070c8518fb51d12196c3a3938f04224af478487a923bd070e0d681c10385083e9d182cf043a196a0e1c3db291e071c7da8e891d7e45d20abc5ad014a030408886cd0cba18bc07f841b0f0a0f6c3678b9f2426119422984570ca611ec32c87f91f6a3a248ba815723be45a414e83db28c6559c1078a0682af0a749ec8ebf069a055a07fc3db0d9e2e7c36690a31f6a17a45d48788818303042d680a5022204140e186cb293a1acc35d86cd02ce06943c483d503ca0e3409b8d270322064c87c8f030516295c604869f098210ecaae857f01fe12ec3d3929e887714cc59083f9177d0e360b381a50906114c22b843f08820e34a24828b1d761bfc77b438daaa651ec18c819a8387059c0d2865d242601ec28485070e0a1c1c37f878907aa079420d81c3071a10ec2d08e9b08ba48a42498c7688771efc03d88c9051644949d5438d918e486c2d0936b28b9070e21c847b088203cc36a85eb001a00ac7e9413780f6118a060c1c30d661aec3658137020a02942d680c103e2104c1ea87850836254c1c6843b01fe49cc22f88510cd645d442b485189723b9c146885090af3aec772885184964452076c025003a03b221dd3350b5a162c0799310871b254c35d86cb0b5a1194241845308ae13142608851093203fc21d8ebb22ea19acab383272062529c145837706b60e342679170871b215c42c911f0f660e340448f1490a34a4c079858b001a2f0442894fa81831ab435986cb07ba07940af87890b124d9c77e81c70e061bf4060922101e200b475d40c188a6131426080c09def06941a9807906323efa0e1cef7026e041408880a50b5a453c9c981f107aa1e140e180f3091a3a6c939c8c91e060a2c50341c38cba49cc24691011d364adc00e805903860692939d58f276e3a6c22f8493092a49cc34e53b791923c0c1458bf72a754e4e909865d07ba07940af81a5038e1efc3c483dd0d1219f43aa94a328be49ec14591598c7a17ba8a7c1370da93bde09b8105022216b422a848308a63bdc0f883d50f0a254c36a914f24524ccc2c6831d2ace2c042d9887b14fa37fc4ed514f8c224a4c22891f5276d3bde088865d09060f740af81c722b21b5209bc105022202942d686cd0d9e197409b8ef703e20f543c2914f091a46dca5d93f4a29f1974079930126213bde366865d0d9e0f740f2815f0f1206940e3807b229e168446341378d9a0444317865d0d9e041405285ad08a6194c23d86590ff23a2477b81f107aa1e1420d92770e1217a48ba91df2ace04dca45955113e629fc83f88ca826f281c46782a7003e04da77bc3dd02be3bda744c2031d1117aea3085eb0cce5162996c5090a0e1c1c98bc055089948861ee848d0b0e4c5c25a91b71dce)))) (q (q (ReplayFast.packedGroup 6 0x3a82314c27b076a0ebc0d08379086608bc23283b90aa2155c038852b241a0bd40ab81290c5211cc7278e6f1d8e3b041b182e114451cf623684731d0d18a61dc83af05ea0ed41bd8eb11c9639ac756836305c2317a219c28104f6394c1178251034218a47298e731c0a119439e84c91daa189c0d18eb91bd210cc288851523ae3b6239ece531ce638141b083b5075e0de41dc82f302ae1d243a3854903fa18d462c85ef1d4a3a3c30991df1da2128462d462985c220ea117c28104f61cf41288629106e39cc729822f03423812117c06b06c21a9c117883b9df63b5239ec629106e0944325889121c2068439e86231c9a20ec03592250d4e36ec2648e7a907737ec6da8e031076383c3a4855b077615442a481fd0c7245ac62c86130c2e37f47048e0d0ffa380241dc36304620b842648e0a8e7b068413d8df91c860ed41d7837904a218a4325889510ce48742a885570e7a18e472f8e4f0a5614541b280a719a11cf66ba87490e8e07f462c85ef1c8e185c72e873d1cbe0d9436f87210a2a393a39ec7470e8a20ec39e4d758e921d1c3a281fd0c3a188462c85ef1cbe391c30b873d1cba20ee2888e4f09de14d2314c88f10760944325862898b31d243a381fd0c3217ba3fec5fb09de12842174629850209ec3a4855b077615442a481fd1aea3a3c3148ed922d617c430986171d723b4476b84ef085e12847524629850209ec6ba8e8f0842394c73982510e921d1c1d783b503fa1c54314836306f631642f785f10c26185c7688ed70dbe3bdc76a87fd1df70b7c2648dc68ffb394c1b1862900e2094411887fd10e21c8428880a724193bde170865f1fb53166729836307720ebc31a82f51daa0b840538c589aeb394c73987490772156c3a383bb0aa20ebc2a483b503fa186423e916b0bde3b641bd863506c60bd476a82e118b122a64548e431aea399a454c7490e8e07f445485ef0c3a18d47e491311d2d22a63098617107e188c7d48e5c907f22a48bc8ee089ab12842fe883f09a908ce15a915a80d301a412f82df04653afe15a8f4e9d1301bc026827b015118de30a8c728c5718ac31b82868c0313bc30086f88467188c1194bb99bc24504a5f4821906620d440fc7d7214a20bc302c8c5100117362469112886f181421b45c9856a09a45dc438f86c20e3c40f85cd106e17222e6c821103e22cc41b85cc9c6f016470dc04f0349374e19983351f4936ce2798bc89af3019412e80828b9b1be42e69224916f22dc1064d658b224aa49654d278286142a63bc5550a8e1412466c54d0b7d2186430827304d23f3a430ceff04ce3c6221bc8cd086d092e037824a8b6321842d84c738aee42a2630c3192519315e18e8dd298670f643c28760982710343b94c118ad2276a341c683091d2ff634a87010ec52fde1e581ba97eb0fec2184bdf82ce4e525eac58325e512fe12f84be8ff30f143fc4bc182aa4d5a5c6c2a31fc52bde2b38af696eb0464a4146c18d824e6a592c3b7018e19bc1d282d0962b4c9c90a4b138b1238da55bd4811af1295e0b98bd488831104570803093330fdc62b4111878a044249ac26b04a6401a45ec3ed1c3519ae2c8925d0b65186e1f883ed07d63182230cf1f08d23cca1a3c3510b8a0d3a0cbc3d10e9d04161e781bc817f02fc26480bf018202942d6812d03d6078c08286cd051a085c35d8ea70cd63b9414594490d5a1acc36587892346065c11f8461068e03d488e834d891a494a1a3c3df03662ea42f7931b06e23fea0cbc6bb06ed041606080bf025a030c0ee81e303d61ab435986bb0d9a1b2c05285ad0f12468c1ef949d119e3c0c4cc834d173e034407180dd15ea0d1c18c8461020a16cc98d8031268e120c22f8bf6820b21ec3eb83df173e1ab4359931b032e050c082434787be2e7c208931b175235942a5821d057a0d1a1a6c0bf0d9a030435d86b30d5a16b40f580a50f12233c78183df069a513c49a931a869b030405f812d0d7619ac05281dd0d9a1b2c35986ad0b5a07ac3c488cf1e062664a4e83df2346078c34f8af50c36007c012802b005a06cc98d8ba90a8a150c1a6831928f60ef49a38143033a0fa4241837f0e2a22f45fe954b155e1da4a1e9096933316442c98b24917b16cc6d9887b17ea2accacb8bb0869b2bd433585ad0f120f7c8d180c30d3e10441de9175061e465c45e8143033a14ac4288b13234e1d044cc94732aca0f0c1f881ab069a4b84148919893332c842d9913725c122f657a80c3034a22f40cd845317fa552c5d68aaf0b220f0c1f894750379186e1ef855d01ea0ea430d4939873e0df230dc3df0046015477e80532636152c30d9494917b2c542c985b310f221ec46b87d725c22fd45598e2d1761215e43a8ab68ff30f3c61947cb96b60cbc5ba47ad824e12e2261c21b069d11860a9818503490d1eab0917508c2462a0e1c025003a03d2088d42b037902fe2d680a514ae1e241ef91a30182078c0ee8bc103862bd405f8319022203e40868109024e003426181930f52114c0d2958f02c600c40ff899928be4dac49c83471e05130e06085ad014a295c3c481e31782070c05f831902220434093800d07be468c2618691059e0b4436a821b07563b8c1bc8179033a450a261c0c10b5a029452b878903c62f040e180bf063204440868127001a04243d686d50986564446344c38b5a1e241ef83192842) (q (ReplayFast.packedGroup 6 0x1a470588450f664932034c895007e18a413b8e028083011444a803f000e18a402085f300fe391c03480651b7e22bc2648e9680ff001c0228629007e22540208e0b21c2224413b88a880833a3c729803b0bfa12840209160808b225401f862900fe3a4c768803b0bee011472b82650c463342022c07f03fa1d1c3a480871dbe18d42f786171dc200fc749803b0c52022428080451b960184041408780fe22549b2407f80fe225401f80070c9218a4044874703fa36543098be3259a382431a8087094636946d68d930bee369a043c1fd0c26382444a803f0c523a3c1108e4700ca223203fc03f00fe225424186490c5202245f08045912a00fc324874703fa09dc12e8ed11ca62f8c31e92cc807f2254003808903fa00fc04380451aee359c6ca8613085e3544704861f0462357a022c0070c9202241da855703fa01340388045044210bc76f85c11b5208946e584bf2476395a2e0c045044210bc76f85f7000e3ef487088910c52190c31186211cad10be00380890e921d1c0fe8d950c2638242f7861d0c6a36b472d823184be3a12110c7490e8e07f47498e970c263aca022c6490c5207f40228e930c262f8c70482a91c8e097c1708932808b187c0038629011217dc321889121c23ef41108839008a1eac94788b0844302242ad85510a92155c41d40458c52187c00385f70c862244870804509de10bc0d188b4810f00fc00386490c5202243a483b90e8e0ebc0fe8ed11d1e35cc6ca86131b4a38242f784a31ca618d476a82f505c231bc0518a28807f001c31487490e8e07f40438231007e3a3c76a86350bde185c76b8eb90ffa21043e481a1034638146f48e73066e48fa01fc5c11d2e07f43a387490c6a17bc30b8e990c5202242a485571d16141401f8e471cce098c4448dfd033e399c1d383b51bbe516c19b8db2807f07f43a387490c6a17bc30b8089119e0b5c026862901120e9c1da8e6704ea24cc154803f044117062e0866f0daa1886044923a8b83001c250866f0c9218a43a487470a92155c0fe86d50c6a17bc30b85c11cba393c28284ef1a49170612f8623094217cc32390eb112508c600386490c5202246b384a103ae120c5f04225824a02dc8c9803102a206840a040878cde4d92020d17d1af1001e31480890e920ee42ad8747077615441d785490e8a07f474388951d4a01040038ea90c264b34704916b0c3a18d472582f51d623ab412f82e123d62f0c5db888f08b220dc5dd871b0461001e44a866f0daa01040fe87470e9218d42f7821d112a3a947358275010e3abc74386290112192c448889721c247640228de3000e188c3108e4b1d62480c70085c1034635aa003ceaf1d0e438475285f7084215243a185571d4214148f984ef000e10bc5fd8bc90ce21bca043c8951d4a3a1c04487490e8e07f430b928f1c1217bc6f1861d1c9639ac13180871d41010674388951d4a17dc324862901120e9c1da81fd044a36745f18ea9008243844488bb31d5e185c947908f1c12526c7258a5f1ad52ece3778bb297c71d243a191dc844b2254752808900a6089430b8d951d5219245d9cbb31d5e3a1c2a487430aae3a8428284ef17da2e9c33b8bfa976709d4735483b9d7a36546cf47ab81123b846ca8dae8083010441d408381061eac87088bf1d7922d604484a1094622c66f68d951b15220e0d18de890b32fa45f186f5178d1ee61708bb68c9302243248d950ab6152425a46498112156c2a48f5107720e9c6ac464186c227f2314c4650c52190442c86a70e7a119432088590112221c1dc83a70c911a9e0448887112a0ee41d38e8f0c9339248bb910c8c8318a444a86411d1e191644a81fd0c32382472980891c9209743244015916222d444187b9002a0332320c62908ee11e4320827703fa3a2c30c8e091c96316430e864500ca223c41b86a68c831d242ad83bb0aa215240fe85f10c8238248b58e4b01120ebc1da837b1cde3b1c477c36317b1216644a8d751ae508be6bd8d5f07720ebc17a825f045d18a631484270e7920fe0a285d88c5322542facea508ce3ae2117c2e1176502261178c5b04fa022431e8c590bea18a46b9846f1d7118a6238846d1add17d66b38e8f08f23a2a2e0c0630c5102261288c5b04fa370c0fe8e090c2e02244a4803b1dae3ae46d191f2811317040448e868b83316c0fe8df88113316c0fe80890c2e3822044cdc318b609f40fe85c1107e18f462c8e090be209442fa84cf011212848ec88ef1d1d17d62fa88589c1700ec8f64df98c32382241fcdf90b82370c1288e0b0c2639dc925883e9c17316c0fe8e098e921d1c8ac4df998b609f43a4874703fa3b4431e8e088b83370c62d827d0e921d1c0fe861d18b217046fc8e091da137e61288c5b04fa370c30e8c5903fa17043a487471bf2382630985ee9bf337e473b45c184a21704701ce671d1e37e6325889723b208d22e0c5c10f3b00ec250879c9b87316c13e822f0e921d1c0fe8d730c7a31642f786130c2e35dc1288d7f0c9622448708d671ade1ff46b54dbb8e8e1d1431d87329b6b1d1c3a2943e9aeb35ac2398d6e8d4f39343538ead0992370a668c64723d235e2324c2a918b2019431a86491da9316e117828b112b07f430688678e921d1ca71483b894e4582314c47123c110ce38d8e7f1cbe0d84707422f845e10cc314863918b21cf639e8e8b08d2) (ReplayFast.packedGroup 6 0x19543a1874704da52d4107860b0c0e176c36685490ab612d400383b9074e0b342ab8505007e233c03e91670232044c2fa84d5044a11c40d28267038a067c5d38ba50852088226ac5490ab612d40038e191ab638ac0028e1d1c6a09cc23a955d007613522fac03f1192064c8e944719cde399c2378d62844b001c1dc83a7059a08944308ebd1cee3a4c7748ee084db0e9c1da9421041f219c2f3820e845702ac2a883af076a155c0d081a304da0124095914706f208ac2958fa284db001c1da83a7069e004c1dc855b0a92155c16586cf033e12ec1368e3d0a0e11c4304827f1836307c2148e8b1d3213cc6ef427f800e09fa238c5570a92141c3a18007076a0e9c1a787470e2211c413fc27f1c3238ec19b8dd488e3251c433427fa2de0cd419c8dda84db15242ab85510ab644141dc83a7000e0b2c1da834f0e86067c25d8e3d1882307455d850729ee30f20fac63104fe4f32055c007074e0ed4136847129e20a1403785f510860d3c0038e2f07720e9c1da85570342028404d8e05028200c40558da505960acc50740ab81563ae46f480071c5e07d405b8dc700ce49a4747836323f23b4415a8a0e9087068c13645f584da001c71788431ce511c613680071c5e39cc13384710bea210c5e345f58bea09b2238c26d000e38bc73985f508e2210e19988828beb001c1d383b5279511c60038e2f1ce6099c23885f51d1d11c60038e2f06c62e7415a82b3108509b6003828d1ae638bc73982671d4a11c4500826d1ca6222c6688ed884db156c2a8826c91171d1c1d78745076a1efc31c83790e69210e6d291f91da120f66ba847708f23a823fac8d11d511ee626486d488e311d475c419f800e11c40cf8e3488e30ad41598da886c7001c1dc83a7059647e4449426da5aa233a112c2b5187508860038e1d0ab615446b3826925aa27e20cfc2b71b1d00fe1dc83af05ea001c1d382cd007e067c11082251d4211ac6b7422588de119c6b54221844a09b415a82210f72395a136c5570a9214140038e1509de0b8463842258aae15242828ba318720884277419f800e0ee41d382cd1c722ecc6bd8ec11d5a067c23a8ba2807f001c7238e931ace387474b82b5007d088612982691abd067e0038e39056a3b7a009c0131b6a3bbc1108013033e001c112828d23a5089674180071c7e36141368e63051223ba110ce83000e38fc0cf8d8504da0e9c1da8ecd044a3bbc1b18eed06a20cd436f8967111608847318e9d0c1638221b1c60910ce0894777819f1b0a3a0c7668013000e38fc0ff8e6306c6222c4ba833308de37d42e28e9c844b08ac009c19f1b0a004c76d883d03fe38240038e3f1d0600e4136835b1f123bb430a8e9d08e2183c77588c9032638440318224802720f40ff8e091d06001c71f819f1b0a09b401c86090c163bb474e80130fea210c45f8ecc907b0ebc1da837b0f7e0de20cfc071033d08ae3a3874527d5067e766822b1cc620f46a88a571d06155c46485510a5607fc70480071c7e099c1d383b504fe1824a10819f1ba62f2a6a8c22b1cc607fc7048d5104fe181c8c892269aa320f47668a579db611cc75a483d800e38fc7418267107908ae0d083af076a08ac1bc8db51c2208ac76680071c7e3a0c13385510aae3bbc2958515118e0a1452b4cd1875e0ed438a837b22b931be26d850498b70b4416680b721fd01ce202829b063242dc9a281b3164a52bc018807329a92cde1d883a3069d036e0698b36819f036c0674c598c26227a5f6c00b00192fa65f48bed1ece12847b14bed894a129c8204be9a0c63dbc251904e97c7530c5974bb987820e145dc484f90ba213a28ec7150a392f862b48de122822eda5e4d55b17770b8c3354bb7878a14025d9c2691af5297e1ff928a81c303841654a299c42099c13582531ff9252608982f689df001c7158e1d09de38ea499c79f0ea1234600392dc91270ee444948b79e16001245ac0f9184922c61ea923c915f03e488c48ada18e4b82454c0f9112b030c0964893800e0b32447c3cf056e06f2446c00707720e9c16645b18b62530a444c6b9260d21168a08418908302949ac483b81424af241cd3fd06f120de1f186910eb91ff61f191aa8f870e7c9ac47b382c24d6a3d5c5810f3b1e1434892e88de71e1443946e787ca071a353c3d5257519c635b86d68c9342f40dd464786320ffc1bc464587e210c2321c87b214a3952314c1732129188e14082268c430784091460386222342300c26b04a6403a2ffc401219d17f645687c3020108ce2ff82328bef15ec2cd85be8be70acc7b74437808e10da217c42f281917263738e2c8b8307e40fd88028a030fc420c44bf87a61f5c85293bb1ab910be86589c884ef1bbc0a1934084bf19bc118c0c31aa908be024920a844b17fc2e442218c06011c45b860081131c1463040878c1e1d548d940838a0e4ab4284407fa21a038c72440698c724792022c05b000e3624938404187a642fc4e4400780820114003861903fa382403240418112001c020862908fa2f9a032c25f04ea390a022c041000e109c23e86a68083001c62c861901121d242ad83bb0aa20ebc2a483b503fa01046b188951c1245ac31a8d731abe0dec6c08363045d010600386450c7e075c3148948807f0194aab400783fa010470485f1008a225401f80070c5201a43ce8e8e80d3011401f80070c52))) (q (ReplayFast.packedGroup 6 0x1ddc2a1854f21c60e8c336433f873e0eac87185470cd9070686b912e833f1cac27740c1870a0cfa028c70524c5011e11c91248017011c592840105360f541d9805100160d3a023c04708020a6c1ea90c5216a067c1a181c1033e1004023829b07aa45d40289345083e0b1c1aa860f0a92049c3658ab727ae03022a4c2f9113e0bca1a1d09b043a014c62b41c1833e030c200829b07aa45d402390c5268a107c3c287871d2a3a348ce8ab7024e0394074946b129e29ec4ec86ef0cde4ffa0cfc047216e100485a829b07aa42ec165821b033e4dd408c9468833f0f5414d82cb0802011c8e3861322ea4314746919d00ea17fa028c29b008e0f54200805125362c941de405188020a6c028909b07aa011c1a183bd0017002c03b807d05e50146023866f018e42dc20081c1053601442ed86990fe20bcc0cf824d03d61b0a0cfc0510c0e068c75340518802011c33780c7216a0f54862805118ad011e1ea83b50e861d1c0038351008e224c307870907aa0ed4003834f08020ee402382cb295e107c0ad8710808f07ac1ea83b5000e0d3c1a887490772156c3a385490802067c0e0804701e60be417991850ff650d20cfc3d5076a001c1a7835100261d1c3a181a302ce1c24a10860f2506075c0cf8bac8e23001c1dc889305961b2c55b46f9863201cc3a3800711261fec1a846c3804a007407746bd9222073a341c73f0ada20a229fc4a90a7e13e2325c2a30d0505462c48151038d192630490e48c7f163c1c346238e561c942f7461f8ad2378230ec5890d3603ac8db45fd8d363f7a2fcc5910ac61e7c72a45f5853643bc17990c318b20b2a2f8c5fd0d4915661e28649176d14d6850909489df168c3b844d58fae4294a0690b90e9d12d636186bd0bdd0afe15f82c5077911c631686e90bdd024e04e8093006110d638290a888670d5472484bc875f0a6c6de90ce862f1fec33186fb0d3902063318eb2806b018401a8080826b04d41ae83170f9a05fa1c3c5630b650ca6a0685591ab909ae2cc826a84eb1f544658d5d1392030c3378e6084d70ff485088d70a1a1da407c869f1cd1091e1da8743074e001c1a78710844b169c24986bd0995088639c91cb0e65005600a86f8841b013c038847d08c647bc268844c82af015c7714079809a188a032c5670b2224ca023c051065100ee027844a8027004c0038747074e1d0c1da803b0c2a17141a7870a8077004c1108007076a0e9c1a88cab04fe016403281ff008e00ec03c90aa8077088400383b5074e0d4465587451a4200ec2a883af0aae055c295837d1a36334c38d83871cfd055e1108551008e004c00383b5074e0d44655827f00b2050c3a18d1f0e8a348401d825100ca07fc2ab8dbb00fa233c0188de716ee38c43ea88cb281a395457881591a31011e0098221000e0ed41d38351195609fc02c81430e86347c3a28d210076094403281ff0aa20ebc2ab8025005606749fd8b77007e2dd40238dbb1c621f54a0681c115e1011e1d782210aa21d1469083b50aae14ac1be8d1b27c2334a01fd22706fa091a01dc01300ca07fc70486150442001c1da83a706a200ec655827f0aae23242a8819d0a5500ee01f801300ca07fc7048615000e0ed41d383510076088465587bf119207fc7048615008e192c44b91d902ae383419a8dfa82af09fc0ab820d066a068c6bf420d84fe068c6b1415780724842023c27f000e0ed41d383510a2218fc3a18e3b008e14d44349260808f13a4a0288588077001c7158013044201940ff83a7076a382430a8351044a32aa009c22100ca07fc01f8007002638ac7378e8b04de38248cf80071c56011c737826f0bf2442c3f7820d044a183c15a8ebc8027088403281ff007e001c70488c90be214440098e1d203637540038e1904ea38740ff8e090c96224487081570076068c6ad4157800e38742f8843509de183c71a91ed0009004e0328221007e004c219826b08e2399c25a8e7b02ae39c46cb44b59cce001c1dc855b074e15243658e6b1cee0b3425a82b5094230da0abc26b1cf6055c30f925e88e318fc003855b0aa20a3446792d5140110ce110803f0c7e001c1378433051a2f9a219c03f04de01940ff8e090be208842198471008e1354450820c89ab00fc137822100ca07fc704843308e21fcc19384d5034637c226ac04704de17c43a1870d09d246bc21a4471800e0ee41d38e990c1e11c415a82cd187510ce00383a70a920ed42ab86ef066a3ba41a88505195213cc0d18dde844300fc39e803f00ca10cc3778007076a0e9c1a881ff044238ac1128e090c223af41b182b51841088623984330dde001c1da83a706a207fc70486110fea00141108363184110ce0ff84331cde39f42368e090c2a399a238c6150c1e3a4a219c43308e607fc7048eaf0c2a1cf2219cec30e7a001c715826f0bf207fc3a487470c2a17142f78de50c3a37344124065807e10cc41e803f0c7e001c219828900ca2f9a219c1a1007e0ebc1da8379000e18fc14280650aa21d142ab8db50a5610cc6048bd917fe1c6c76384731d6110ce3a28beb075e0ed41bc8bd10aa2155c295843317c909b63a385490e86155c385870d0c2a141a115c70d2362141a110c22508e60882112ce6f066a3b0a055cc1f159a032c657403f815608ac01f42219cd60cd4757420f9cce0cd474c41c5a6d6547201fc013041e) (q (ReplayFast.packedGroup 6 0x534a457c3e30e86101414d8b25225217d237cc3db0df1225e2d18896907b05cc9bf41ff83fe078c50345ed880a17b2123c747048d0afe00382be886b160421a420f841e20f20abc00702ad225e0c9950e91231014aa246578cae4a0a434c0071dc511c62bb91fc867f1dec19f4203840611c242cc57718dd02261ef8088908b16145fe48438c1246ca1d7c3ab075d01e630680788d0f1a1c848483d800e387241cc0071ab51fc60038e2e8f3f001c70c47758c76485a160c51105811cf61ee94a08bdb5204a3645e782c64cf22f0d5811d91156e75d8fb48a9f1024a88453987c64302287c31d1db90efe30390a287731024a0e43af87724a421bdc4d1036606c422f80db006211148af43358b46188c3ba42d986421bb2164c5a12931099e1f282018ef61d820ffc569155d07f6a678aa083e7159c50485670ad2078c558410f908a16ca075c31f030a46b2017c0e3273d008e42c802f004500b64308f8b05be4072011c02d10b208040fe80eb173e0b3c84d83bf07c60f844c58967018624540f9895f07da0c0c47f80e30046099c0d480c303fe07f439f8d5d0faa1f7c46a8801065a0cd441382d905b6049c7ba40eb805a21644c580eb073e08040fe82cb018619bc34888ff040207f407089151aaa2584181826681d719bc34880eb12be1a440fe820101c20c0c08782678f3e24fa087c3ed122a0f140d4866f03fe07f439f89c90082232c46987a306f650344b3832b0666209c16c82dd1f8e1b2c7e140eb818e179c2f081ff040217b410181fd01d60ef458c83e112ce24544788303120a239c1d9883911e903ae00988f10606239c32c94f0805b216401680eb11f2043c49081ff040207f4164826705950b260fe820101c2244c1d7866f01860b246aa942d13210ebe087892103fe2e7c133c39f213e225c4ca40eb90b200be0f581e50a1d00b642c81ff03fa099c075810f005a26ec44b855b0f3e24fc48d883d1282238446f8946805b07f410080e10f3e2432014c40d0779008e0118029005e00b408889bf0ad22682075c0eb075d0ece1e2873c875f07fc0fe83b30d261aec1d743b383fa0804a5982cb073e2242075c1fd07c203ac1e383c11376210c4b540eb840207f41f082cb01d62e7c33782671376225c1d98891080a14e442189768a7307fc9a98a01106626a44e190a508290ece44b866f04020ecc3f883f10a9e106429c8833214a54a487b892c8fe3076c497454f85ae07fc10083f1083220c441988d7214a1da434f82f50816153c49284158ae254a21d9c8970cde0b5c20a88af11c621a446d90a50fe224fc2a783b291c7225c457859111c6079c49348e3840243da457c941125e102c1d9486983fe08043b4869f05ea102c49447f1aa5215c44d24267840207f413389bb112e241448383c710d243dc4714267840207f40708267078a2452133c1fd040203840878267121626ec44b892d03e6156c497934b124e236c41985912596255c38a87f1123d099e0fe820101c24b1443481fd04ce24649a989bb10664d2c4e140e187c20382133c1ff03fa0e2412d8267071625f470a8e13216e25ba434c1ff03fa22bc500839f04b6099c5cf8a290d9e3f1a42cc1ff10b225344348931060623b44a2810f112e24744ad890f115e28042028389129528065009352921f078c48748af83fe080417a82f30d3e22ba4ffce170a19243e1e183c5121d26fe2b9811093770f8ca1649b38ef64d624bbc977070a259a4d6c3c50ae606ea4abc3d30712106249dc8df240924de2978da091a31bbc46847f3a5ce16fa399c56f0ab107ce2f085ed0e661c2c0f9891513761fcc9a0814318e626b4a7b89668fe724540f98733137617842f6870b0b36008c0fe802d0fe615dc26d8c6f18e6050ca0687df11aa2724337893712ae0b3c5cf83a5074e483c0f680ee926f0c1441fc86912751cce399884283e707cc3bf883e91c34d2c3f1483f8bce17b443592ef26b120f649b893106f70f6c1bd4733873e0f6c0f6889113fd0dee10181fd06a209dc1a741f3922a179c2f6873314f626fc1f889b30b2a0dec2ca89bb0aea23841f883c503e6078449493530d7a01044a98559022220c40b9817b0bf6428446b883d03a2381c9708967015a1c6438b865f107d0dee4dd81ff04060dfc1bd8173073e101c421892912ce548c0e74a7b922a26fc55d8bb71062235c53d4abb92ee23fc1c4879f127529ee4d9832f12ed25d62cf897494af167c97b4a019062428446b894693f30e144ecc3c7211a1d3a41ec1ff040607f4a00839f107925d63bf8dc492a742c420c494f878a24424a3c50d291a4b82499c7d51c5924462c985690832044441880c32142074407c812c91df159c2d948d1828631ca087c1ff0402102c08748bf8b221da2450c45309cd227e2bd878323f9225e2068890912721644c5489183fe08046ec46e78b121b9a445d44d176d220e46b882705ba1da2434c79f11fd218617182e11ef921660f588fe9087080c0fe883d869e059c4a948258b1e16d23f9c9bb0fe6259a087c10f05e51fd67e782b31eb91fce37a89ac8a1f0f5c011820103fa00b42878b9e8fe307fc1018f788f3f02849b5473d870a4d2ca6047118b3615dc2df46c9802617322adc3ef07e224ba2a7c92d081625822a4c72f0f9d0ece0ff820129e21b2417a4343873e0de219fc67d067e) (ReplayFast.packedGroup 6 0x15a40d4842508460e5c2a0833707360ea42018409131a25e463883851bee25a21cbc9b5001e27043f58f7112f2102419bc00f1366270200cc9b50ad613a41cc884f0ad2245c1cb85930b6621ec3eb81bb02860e6c3f0817310f2217c00785d50032002421285cf0a36553c38a871d11761f1c0a789c112f20cdc4c6839507160dfc49e8901047e090455d84628ad70e644278569122e0e5c2c985b310f61f5c0dd885b10f2217c3a5800f0baa10942e789b50a36553c38e88bb0f8e22cc4318399109e15a42ea84210032002421285c7029e1bdc27b43378efa3b2a007c00f066e077c4954337909e16441cc8569084a108c9918741035248dc3f188db25c21434a4f8e070d3e03e40b98715188215ac4da4015866e223c00a400f99a2248c495884f084a108c1cc932311b648142b487410352164491b83c50ad6003c3e98b129247213c2c883990ad2109421193230e8206a491b87e311b6248c970856b0a1a527c703869f130e03e40b98715188133460ee890099531bbc630485d8b0223d43ad44f9909e0e64a61814d0fb2217427c4c7789b654aa5f5c399035210942118bea98e30f140be85970d7931be3bd953126b1316e24691488ef31024393877898b3138493d4bfd8e8a1ddc478839f1126157c33290e2867f1aac19f44b58886111425a8bfd24512f462bf8bd098af03e4620d30d1d3505461f286e702a2057401849138e8606b42c4848d0abe138c27083e508a6117422f89131bde039c37390db02be183c38740e781ae039c018400f8032003c212842303560fbc4238b93106205fc1b28418978b26d429689ae8ad7109421181ab0ad60ff45e24b13884a108c0d58829162513e621084250ac613e261ec4d1091a1d1c009915108b2241261cc6b1033d30de20688408b871dec2e14917884a108c0d58593246d219620788648733245c0f18900872b109421185b3073221e41cb8395108d2ff65fe85cc87331094211810f07320e6c91b4c1f847e00c25fec4df123d26e60388ef323dd213e55089b8895312a442784f897d750342ba91be91a342943eb940d11a220025f2c59b23cd2f5618c938097a312347f084db036606c422f8275921600c4222850684d709ac13a4bc597262ece28a8e0697531e0c6e24ba7889a21625d2c7830b7d264618c8e80846310e44c886ef1e8231dc337823122912e7e37787510cde3d022dcc5b911e9000e00184a8972706ac21284230a821fac0e74b19878e4d4a589c3ef0baa173c46d87e31066381c0e7923326a52b363f1850c9577028c0d24aa78922242a550c1ed1201218ea6189ae8a3710940be851b10c61fac7b84a8387aa461a53dc639041928262d393b0842b085432a828c8c0318047e5491d8dfe17ba0ecc91d03b1098681d8f3f04c240624e1c40504720bd41d893809353428446b89fe934b1a443bd92d69343108c2128828932b10e40b08bd5107e137422a8904932315fc9a088010286234c9ed91209317346c2988d3492fb01dc4634977849250024b7ccbb1a6e1bd46a3496b8b22164c5c349678b6a16442c98b9692c31a4c86c495f8d6e1a4436b420f81f2557a011c023041d0cd6011833486f7008c1bd41c180460702049c023012502060118080896b008c25a46238046188a039c02300e5256e0118c5a819f008c06740db8046036a034c02300d1219e01188668883008c220455b8046156a4abc0231751253601191549297008ca8c494580464b8a4a0c023172524fe011916a9263008c9af454f8046153a3bac0230ee924be01190e6925b008c8d4492980463b3a493c0231d75249601193fa8773008c1dc49218046473248fc023252d247601192849237008c86b49198046463248ac0232599244e0118b12921f008c746490d80463642485c02321e5241e011931c920b008c99948ff80464c6a47cc023257d23d601191449127008c89d45ef804617ba018c0310047008c449483fa2a21554a434023907e0c1401148f1875a154c3bb48ed84aa4062473d03b1ffe09647e848e38d6e4e42457c8d72142166445781ce91c3428446b949f115f4ad4703487d842a3a4241cce491023015c28542098e3e111c104480d8476047c17b47fb8db2198c36d47f18516013414247ef86e60dbc1de479f8262019c3c5479380ce02b43c9476b863e4baa04cc60d0c5e026237cc07d10d11b762ed844c8d3308cc15a86dc8beb1344464455180b611ec463880509a23b9a20ac4dd0b990e9e1f2887c860f1824303875a84ff0b0c15e8370846b04c41b2817e841f06c495f8b2483af0fc42c894fc836f23dc25c40e1911a1d2420290ef05360bcc3a391850c0e0e9c2fa80e10256075a070c405264e0e9c3a385f521de0a6c179888d0ff619bc00380e10df222bc6d581b70186154411a827f033a07645918d55150506de1d384050e8e17d4061888d0e9243bc14d82f3230a1a6430886070ff619bc00380e10e8a4c9c37c824311c21a7c4578dab041e08d41e0827f028606741be8715036e302c6aa8ab2836f0fbc2cc876b11b61f5c85281b7154e10545584235979a3554551420f8536001c070874505520b5c1078bcf179a2a8ca668bc4841f001c107812b060e2034408910b23b21fbc3cf87f110720014234823491c310141d0831f06424afc2fa48af880a0a6c17982430e860f8c45792bf0362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28da4e0c87b0fae270453849c593a6530c51a49c193b626f6a618a3c936f16b400b81f0936b277c52094f71501265e77382ce92f7247c1fb494383624e5a301c3850c050fde4cb80d900610b4e77392b705a5005e4bd8017277a0fda014c745053600a21fbc01703b6269435b91ff1286267c1fb85930b6621ec85289af14f905761f08031111a05740e343f793d60fdc4fa49b39e2609747fc49b18b2627b24b8c32325d5250e42080a5075621ac0cf8725122a156c10e909a8c2f328468886f519f90cd620786810d1a188c19a86cb221d005e00b8a7e81cb0c0c5184017802e03942c48743035a250c7f0849308ba23d2072d1ff2772508c52c80171bc221e40ed80e512e2292c30b8a2d135227ca4b8cde106b625c451e83c1134d03960728016934f0fc443c9361110124ae5398a6d14ca10a429884cd20810fde4f889e91256279a0b5c4310c8a0fdc5214017a772114c0b58453277255bc2888d8303b61e9c4d385b310f221ec44090a1214a1e944f98a7f293e019c46b92e114b2005c53e48e58a8a23924d7ca3d1caa29c24d5ca7d0dea28f20b5d53d02d64ab49a749a78f4e16cc43c90a113e6556c2868a5c934329f451e85f914e1265e4cb8030933f159c2b18a7284f309e4130499d800e4f7a4ccc3f107f626620ecc40b03b1266e270852a8d0f4cac3434997a31e424a4c9c04b0dcd263627086ec930f064c8a940e58f52057c37380d501ca260e22f80309303084404892fc92ff15942b18d2492f754f43d9816b269e1854229844c92f30f04a84497196aa2ee45b049238322248a446c0d51119185e1f081ad053610143e9869113760e9c30b870e92db1a44861401791ae381c85090951ba254a458c86df0bf62e6c00b496999ea33c472a8c9892871a441d3493d85360b2a495c3850dea2762491c1870061245e5408e551481242648d8876920308e4a8248fba886477a013c02708c522ee24988f491674b248a8883f01da2a9a3e1c77b0f860802458cb7500612236072803090df248417c486d82fe218e8e2801a8d0b1a5c34285ee909f0f1ca5b935286e30dc43749484909752dc5db482b879606f23f5c43d097112d63a285ab082a12d23bec78125d91d6e3ad877c8bd71f5c2f5427984f2525a3e9c74722511f1e108909a8f3f0504018479d843a17ba004c0090f3d1e4e0048792865300241944145801205123ccc00927c5006e004801a8f1700243c540178012005a3c7c00910951df6004886e8bb300242ec4777801221b23adc0090f311c76004878e8def1a4c8c846a79cc24adc881456d8ada1bd4a9245d7881217563bf9358845f484c26f892081e308bc07891a51fb1174e34992c88b9f0a6c20581af0e8a16ac8ed86b924de0ef486786e906e21ce2110d1750441171e2b48b068ad72e7c3a74541a19221ea28dc3191bfd13e6a67887889ef16243ce43698fc61f94401881d06d111ee34885a90e8606bc16a858529c2123492991570c2a44b4074855b08aa113a212c90f05f1108e41b869128361bf4493855b0c9e1b421b3c3fd0e8206ac85088d706ce209a201c29b080a42dc84f9175111a091448a439987b2507a1cbc5750faa232c44789c8872b15cc1fe89bf1bd64c821c9c3ab20fd0cde3f188db1c0e527c38a817314bd00663c288b08013334400440158faa21e44658d5d277616d2004c0091255003e050812c8013003c4278593073215a40d484250846005419b873f07a6150441589a10fbe234c43d88010ea2231400494311305005600a873f066d00561cc81a90846109442785690b2620ac4698019002a1bbc400833680330e640d4884f0b2615a421184250a821f7c00c814317d62fdc0b3896c802b0e6442785690b26108c21281a90a821fac00787450032142c00a8393078a0f2c1e98b93132625b40b986a712f63dc44db85a323ce06949d38071121a186453d4015802a0e640d48423084a213c2b485931056234c33789c9066f00644de40158732213c2b48593084610940d485410fbe06f4061850b1eb6268443d85b51056234c274800f0032449c00a89c9134e13344ce86b708f61b5200ac399109e15a42c98423084a06a42a087df037a268443d85b5003212944d38009130207ac47d4009873206a42118425109e15a42c9882b11a620044d0887b0b6a15043ef81bd094a06ec3d285d70baa00242e785c70ba60fbc00a8418801f00644278593001e0e642b481a9084a108c4e2873f07a62fac2a0882b1342050c3ef88d310f606f440087510b6a030c9dd86ef118a19bc4d592b31361006600c839509b616041cb83370b46100c99784f70ebe1bec04084ef033e2ff227bc5a3073e0e943bb932b0669100e2d184db0b021d0c3ad90e30e020e7c1d2833526521dda1cbc00f0ef627021cac399072e13dc1ca83c5080513de1cb83ef080510869ee81ba872b00641cb839508a610844278531135d1086007877b133d100e201898c872b0e6442785690b2616cc43d87d70376050c3f08173072e07240da8aa1080607c43bd884f073215a42d9887b10b6003c2108425132e26c41ca84f909ee25c437783df257625fc1c4894301420692201c00f0efa07ac4844397909e0e642b483971d96245a1cdc61508910e5e00c884f135e14c4229899a866f003c4e040198032213c5e2884f136a003c4e085930732) (ReplayFast.packedGroup 6 0x26e600b8a7692a711f44dc46f99b121be2023c405008d0266140809891730f144a946bd87de1af2410c3d310410c5e30783168087010c45c407387b601ca6bdc0f9242638c26b7c3e30d221d8a62bc3ed07de2d02606c3ed07e20fbc5a24a25802e285a510c567144127c63bd833f13e128861e3810e93e30f7c3ad88ff0a8a1d7434489070c4649ea4f3c569078a043a4eac8db0fc6381c970949f0a1a1c5434f817318ad226644c89068eb70f7c47f875e885b38b461a442b885a10ac3ad49a181f20b8c4d047c98f92006a4d0cf8305be0ddc8054811a21a20424c9c2df1ffd215e42b8aec92f70f7c381875c92c323e485d4869892e28922ffc9450dcd015e114805700a61b9a2abc049132514e6abb897b2379107e3fc81bc84f349d447f4017802e0f5c29c8401083e005c29c827907ae0a6c34982cd12c203a435d93c7124217fc36a811f036221a213cc0170a72100414d83d700be155c0c981e50fa6334448a8279278d155e00b85390b5a017c3c286bb233a07942ab82789257279c4f8405f818e017c59249178c5a1b623d3c453015114e6229801703be50c43d3853903ca30440098bd114fe245c63b89f2922f21e48c185b490c321ec2f5d0a50bd514e600b83d71b0214e420f83ab10c21a4441b941b0f8e1bf449384531add218600b83d71b0214e420f83ab247a2184503837708a6117c12e93d7015121866bf80171af6077c3d391ff0b6621ec85283d71b0214e420f83ab07523aac3e38e75271e42b433786930dde458c49545399afe005c0ef83d71b02245c20f83ab2a0e0f5c91e84f714fe1a446b38c0d0f4e35eca8b94e90a720eac6c1918304260b442d991930d8621ec87c87d710c227545158a210b62273248bcd7f002e077c3d38d7b14e247fc2d9887b214a268448b4d819b02361436785e7017e068c34392649b0b005c1eb8d811b0a106c6c388cf23c5361e00b8d8707ae36046c28a0706ee28a422988869b0f02fc6c04d859d4e08449aa81a3069e0c641bb4d81802e07943c28d7f136a114c6c189a0809701340258b3727ad35fea1880169af70794608425d98fa3ffc12e8f1a98fb09cc63e45eba54a17aa6bcc7292a09279e4f394c3138d35d634994e89adf20dca0c86091add35ce36c86d70c0e114c6b7c45d0cb510de25384369ad719542f74d67a1c61d742c093188aaf1a342ff807503ca09e4005840105360f5c08c8bc5077a544c2ab858b08a6242c712850a8aaf0f5c005829b0802155c3544cd1848a334213cc29b07ae09e202fc66f00bd358e3a185811fc1357eaaa8a5e9ab7181ca654d598a8648026a8c8cf1e0534d61d88141231d346e2ef90cc99a31cc41bf439187220a2a4f6cb37217526ce027804b0a0d256e0d2845f121523b61d8829f06fa1ca42f7476b8bca43e20cac1950ed518ae8c7895a850f0a1c31590f891cf08ac2844279a1b227b4166425b936609cc12d426391ce23b4131826f1f8d098613082791e3609947ff4935926a0012476c8ed1fe118163f190a10fae429443c86049983084494490ba90c30fec430853284b7096c7834c7d84b63c3a2abc5572a160ef25e2c45300252d962b3856518f925ee1e683cb15d916c62b485310b61207e23c846d1e390d5e1e983568bc3024cab144ef8b4a06340ec435791b6207c46e4017802e2962028c58100a10cd621e957e82d7168c976406982ce522200bc16b09de16b400b833500d20d5c22987151822360c2f0494b87124e0a1abc16b0b5a005c19a81f1031a1ea44728693236e117c074897a82d716b400b81f102d60cd427783568d0f0f6c7e645e18c8a29fa0b5c45302d513be2d68017178a07c20b5c16b1b06460c833416b88a616b400b81f1178a05aa0ccc4490c2a17820b5c5ad0f12360c00b81f118220cd40cc84ef0e2a05ac53f44ef8d2206348e188e509c24d9c22e87030ab501ee03d91e680d315fc26d806903e1067e1ed86b7014a21040cf84ef07521c942ad821d2b110d5e0cc84db07b6114c0b391c30c721cd4a72831d06160d5a034c1af0b4a1a1c26d8167238643b4034824e89870fc41f58b64833337244a583db0632101c0cc92eb098624925f5c58512ad2f16207884106692c4e578853115fd2a9e2b3856915d929b62b4856315c926de6808ca529862bba49dccc11a7e530c588461b997e2c4c69e44d1a96e21ea19ac453002e16b40f88a59035e004c4db84db0b42117422f8a6d136e117c22e84db23860cd42d6878909a20cd44db84db23861c549e080170c3629f44ed8a3d127629fa268cdc90e52045c264855b122a242c368943929890cd635b910f0e561c942ad801710ca045c08e89b7002606bc26883351382242cab19575154d270632a86d4936f26dc00b89c108f627a25dcc3a127dd270600b85ad138207c24f6c053232527064f694df08a6005c6c18af514fe27046f04b9f94e22e4ea6189da9627530c58749ed802e16b40f88b13002e2bd46c389ed136a21ec2c891ff0b652c4e2d6801703e2005c2d6858b234606bc3c488650d6e55b48874b0790f622043d2884e936b26d453a4aa7a1660b3a550d0a111ae29ee286938d25c129b62c08a610abd29960278f9294c31604249849511ea242c28449ab935629c24f6c7d7214a26bc4ee8a73298628fa4f4c9db14e228f44ecd4f714f927564ea8a612986)) (q (ReplayFast.packedGroup 6 0xe0c1ef8949040235224a4c1eb1c55246e43b863b05ed224e35b8bfc90bb236c3f189fe8ee71aec4a44383989632ec0f581dd1a16246ca77838303c6224c3688b0b171e35243a1888b17a252aa368c68f0ef60cfc100885d073e1ac43b9862d0da1246e0ee891a8c671604319491b870607041e485811236342c5c78c871a92166470c8d2b0d1e37e46ed86bd140205cc1218733097538e60e180f512164e22717c107263d37e6050823929ae4ce414184bb0caa0074114434387420d0a399c31f02aa4a9a1c1c1eb197607746858e2f070653bc0f18b0b1a6e35246fc87329c5f246c3bd83831c2a337c5c78d37190e05ac3918d4087070e0c65d4d79880a028411c9339138635e432a890e8707077448d81e31c5e342c6a48b0b171e34dc6438df90b3215bc5fb87d5070638d61828c009c5f0c1c6434e2b9a16224e4498d2a9b37196424188a30519246e1808d0a8c671a3c25d40f78ef60cfc6cd80f70c6621720e0c77b067e070448d4bbd860a0c045de438387fa428446b850d293e03e40b99307274a0e0a25dc0db0975389615688269c430c3c83644b7888a12da70ec6ef252912ee25c84bb088a12440184e0b8262052c3c9486d828e21b26fdc8950379376e2098ce09b97169c08994909a73337c7b88d4099c3382c65d46958d2a2faa1c1c4050705015e1f2858925b2015a5ebc69103ba2d4c59f8dcb159b1f1c108868705f60a74704481791260cf470a895f190e32ec6a48df1135a15cc1818143018627b4600429f9d4e0a7c37e81c4867b0c9c4498acd29de0cf470a88171c251aae3558b8e902f20dc37787fd0b020f04348895f0dae1a7c40b85992705205e67080c11a710cf61938acd29de224c0f18e130ef645fc1e083e30d22072458589bf1bf6030c4188833059e0b443eb8817040a0a3ca61833d06ce337a19ecce11a720cf42c086ef1add2b364498e1517ae07745c787fd0b0220dc34883e31bb62b3470e8c8b060630126edc7fd0b020c9c41b91f70d22376a70ec3270142085438786e1237635225ebc8931c2a2f5c7094e17967e372e1818b1e97af0f8c3488bd7159b2b34643830318012b363a083ef03520f040508dcb190e37c42b989ad01860cac168812d051e03e44018acc9b970fbc0e489bf1bf6030c418839305a12f5e3bd8d489127312c6e58e171c2638540658893072a337a449ce151c5a1f5485088931ee235246c98d40912738b43ea90a107de33843bd8893060a2f5a449d2ed0b1a074407c86b525820e8c43bc33f10ee4bb42a188929c2f372c70b8e19989638540ee8b8f1c5a0c143ea8c012142537270bc3071a9138560f18b0a9c2707745c74dcb990e0c046254bfd8ef6169c43592130cba18e45fe491b867e1dec42e88f50d12246c48349f18ef630e44f8497b867e1dec6e591bb0e5a25ea6bfc10d006125864b081531afd3846061814313d90e4e1d883929c1f0a7c9cc4e0d811600c2705d5331801258614d89609c13054c0b18030930305cc9ee496193022582702c0a30259380e04581a493db08444f64e01853a4b4a6fec87f0bdd09e61ef83a907560d4c3aa827890ff124c43f4dfba6a610641f68b3e9237246c90c4df99976053469b47c98f92053a3cac1f903f6209a00dc795003537d60898e9a963325f42654403aa1a2c6213bc3db0805097e13b825f0f8d13561e984d4998319bc0204277842242ec6608277166d37c64d487d49bdf081c7a94dedab0244cc36d4deb9c5a533c3ea4de987ae507a6f2c5430a8e4b52183c77b060d15ce2b9932091771d0c45d912c928313044a04de3a08641842378f2a9bbf0424018432982620ca2014c1ad07c200a25f2c17317c937362b395289b971dec19f875b0383176c0e0497b8e4e246c483897a83831ac40e049458e820fec5fa882d0e2e1c643bb4909854200c2355c0f70d621aac6cd8691106e372c42e86e11b9a1c3a369c945038d0c1e19f86b925da24242a18689060e1b4a6edd1bb1b9a246a6ecc6bb0bd9375611e940e9b0f0f642c092e90ebe1a2433e86fb1b0e23d26e9c69d20792ade0298ab69b9b182436d4dcb8ef620dc19f8d9b01ee18cc47f489b8e8a10349a2829b07b64b049558107004623e444d95609b9310244204dc78542365a5e1cbc306022ec26e1c6ef1ba136fe1d883a306a51dde3ca877691230a6c4484dbd942638b44e94db590ea29326d9c87513b936c698f80309b5f4df46654dad865e2d82047c10d011e04b26d4c6d90daa1a443c44da7865e2a2a6d2d0a10029368e1cb83c726c60d9c15789c89b3f044c35d878d0df20bda6b9c1211ae5367632a869c86d744d41b582f68d6b1ad4a3b4d97880a461a327c6b50c9d0e0e11c83831b55365655a887515b9364e3bd816a9b23168c31191da885b10b45774d8f822653626c5c1131ae71aeca4548078d7635ca00ac3d30aca00523edc3a325f50aee1e886770e7e38b406587d50fb64ffc4138807057528562668a149b0f249c3274d858e0e142a170d431161d0b7e16f82e305c23dea10fc70702de087a327c64f0db1360647f927a98e336c44e642dfa0160b7c7c149c187ea31c213fc00704fd267634689c086930d244ce44b5835e12d2480c405120135fe1ed92c68c7f14b431f4a8387fe2a0a4afc77b12bd10563a384148aa3001c2a844c387de130a4b6c3e312d9) (q (ReplayFast.packedGroup 6 0x1d5e6fc8a7716da0c0c1808b1d0eae2cc26fcc3bb1bf2380e4dc84530fd537e65d08b709b83078c6cfc0171b19359e2b485631525171e2b385c69a73078c53b4135826a209a63fc8cb11a642843d181cf1302503262ac0a102e64cda5fec5930fc230942d98bfd10f50eee61e83bb17a12ff63eb832897af019c436495d80d23152314c3db18fd12ee0b181a4853b060499b42358ad20fbc2c9887910f642843eb909503a2425c705932080d32ff411a8421168231a46b38d9f158e28b469c8c1707b62f5c640816700d232142978c750bd6086e55d87e30c5101a611a8d39182e2f5c6408d9f158e28b41e3895d0b26159c0348c75043631ec00a84cd2142557c2da88810fbe0ca484a421b8f52059c1ed9177005e1a4c2bf829d043612ec4918e0280d3059c516859300d231ec00a90a10c522aea5ebcd670a5a14c45eb8c849a7308d46cf8ac71ace172463d8d39190208c40098c750a5e2f446424d398b260fbc6cf8ac7072e42840e880f9145a172463d8d670a5a14c469c8c8518ea034c06f87a908b600c26cfc1e31459359e1e383ef0b2606ac2b3873f0b66288443d882f0fae42946e88dcd0dde359c5638d23111e305a6b3c3dd02be39e495d830f18be0e741c482af177e50bc60b4d398a62381463a4d2387b6164c63fc56710c216ca194c067065206ea11ac23517fb07ac5164235884208d45a08c8d17fa32142968c81137e022464793e118bd2ff60288c810a622f5e2298c7490c7164c8508b9b212a0744088855902ea2f5a11ac421046a2d044318c8c8f9300f43e4486398d2321443185650ac631ec2f38c8090c70fbc2c981ab2ab61f84033817d18be25ec0448c8f19021d04218866b09b21c6491b80b30cc217c211ac421168232342c9851100a227c44ae8c691902323c1f78563086216ccaad87e110f6019c3eb8a2d03c62b1c4f39097264204c411a814b015a218a436c3cf020a03140dd803d10d92fae0c987310c7a0dfa5ebc03d0f252dee3c5927c8ec30f7c3b04b538bca52f2192c6eb06491fc614287f12a6d280643d863e937f1dec439499984325622210c1dd08412516682852f19d5108621081df14b120de2968afe8e371c6c525481f835e30f2219d0a50fae0f4c6ae940d0ea2030c0a1866f0865205e1ed851a82670fec3a08291079e15a40d48da10cd62fd4032887910f62204350871b0cea209c3eb85c1128a04cc0dd442183ba10823f5c0e30d26474401745e787be179a23dc7d7214a11ea359c6b3091a10544938905088651023abc211005d1bb606d87ea8dcb47bc09646ab8f12502a2f3c705289d10862108a2c88f7223c6e64421947a10848e081db08f61a441ef83030bce46541088a068d2f15a42b28af88c9b31142988c3a8adf01248da44618ad2158c57f442183b629f48e0830307b626e44ed8a071d5617ac531887b126d06de0718693036e00ba13ac57f04e90e9e0c2864c84cb19bc9a6425784ae3c047f782651f890cf61c1833c84e3008400e819a84b30f9c1de425784ae09641388f0c84af405412b8f3c87070e0c40f8de28707119c23984751e410cf62308f28861b037488b403f807e0de217dc6970e020e9a09bc3830d2210840f583830d22014c09b8d0a853f463c120c08b0f6d084e3d4845f11f104de09b8a0103ba0e0c70b81c58d221f1c050829f1ac104de1c18691026e014e4dd896d00a6367a09bc1dd038a342c09b881718f20c0c5f741c596de0cf45bd41798bde0714aa041378706090441b86910db619541f18d670c5647dc2f786e50dc21aaca7486d703c604dc4cc8179018615ba0bcc0a1061904de0bc80dd026e370417d837d030a23e20bcc2cf05a2084c7288178867b0cf45a9462b8d2216044768d6f0e020e4a2b7d4ef0add090612094ef0d5626641c180a103c61a4410a839311da18ac061856f9a162c2c4df81110ade348a315c3830d22028410a839303ba0f8c3a18b25059e0b440968213076203e4086862b09ca1bb43ab86a88ddb1aac5f586ec848302841c18691042a0e4c12088ed8b021bec6b743938ab6249ca3c424187060f8c34880a1042a2ff40938241057a23b406e81dd07264c6438786e118fe1a7c5eb439387262dba5ebc1e30d564b8446d87d714022f5a63fc6d50cb204de728837f032604da476c7630a8a152c32e89270d9a0c843e986ed06ea0a2a120c0a1042a0b346e08283051a0bec120865911f223240c288ec97fb0e0c05081dd0d221aac1f182cf05a204b410983b1075603e4086862b030a0df45f5c71503a62e3a5ebccfb193e530c57447fd81425342355c6ab0ffa07ac68747fd92be0e0a210c0e308411aae1c189491a92104c1c1877b0ffa150c97686ab1403205c69546ab87061dec35549ff81c646da4a4c0e30d3610862c291b68727104c1c18b7b067a2f5a1c1cc4b03ba25246198d0b1c2a2ff45c7839313fe0f3c1c18301190d0e0e1c183df1292513c37e87030d1e243c32586d517d61944318933b14010e4e1c189490d1e52740c9842107260c0463f4393870625240c98421079e27fc1ef856f07262ef2210c3df289e1bf4381868f121e33443258bea8727064c18c87a907e202849c783930faa10821c9d0a1072622bc286823f01f2036c849803097fb27fc5c78bfd2956381c46e87e91a712ff64ff83830602321c5ea8e3493ff) (ReplayFast.packedGroup 6 0x46b415082451c122832621cd7307be4eb487b8dd5076228325feca770b1e559c57a8bfd0b6530e60b387052541309e2168cf697fb21e446b8a7f17630cbc52549fd90f2235c4fe4b8d8ac618fc26c8e2295ab36f4529478f860a286a32fcd9515a9122e0d585b310f2428443d83fd0cd610c4286949f0b82197c31287170a2e1e3c91b80b30915110e35c857f0b4644d4392872b120a2e343118707088643a25cdcadb16622f545574b3195b62c3c2a48b048a3b05cc28e47778c4a429440086df214a1cfc1e989c91002170441385fb0cbe1dda596cad3144a309a494c569262a06e23ddc2a1020e1244069910882df036c018844502de025c868473b85160a3411d8bed12520a2c01893752ac208f439d83af09ca36023b6c0db09711a56206876d0e4a1eea2ffc5db0bba1a5208fc48d22a1046608c811f0bfd2c76a5c887a95fb151495847bb875e491a081c7bb020524a604b93509213086449746afa8d224241d894a485e71ad41ee899905e60be435791850e0e24a2484c90928d126661d88999075d255e1ef868f289e161438186fd121e192c36a865112ad28961e785690375247638386ff121d087ea52821f123917fe2ff93750e7927f64fe832f1415283620581af0e7623fc1a949f1ab1a443a496c245220d23164ed86b19aba041450e415b82b600c2340c23d214d18c61ea90d48ba70f7c347944f0e061bf4487864b05ee1b5431888fe8b8f0a8484944b78afe1234086810901b612dc01843378e8a169c92442e58d62196a12fc0e30ba5023e12f808f03d629da12fc08f04be07ac210895d033e171c0f29431002e0fe42c98681143a272c50f83d3002a428446b81d1039e381c45f82e502e61c541b38336908338b46d9468193b6172453e45c7802e067c0f2878513e20a7e24c80f314fe276c14f8a1a866f297c508429f819638b47af87d50fae2e6c19b8a4a84bf023c0f5825f011e50c453583bb03ca30cc00b83d513b629fc4ea87d7214a29f46ff940d1aba272440083190286030c33786ef09720d547248ee706ee512a12fc08f0842067a120c0951c19067e0f589f2811f067c53b895d0842023c1208b890b26171c0f1892d04be2c146a180151352351212fc5c710820eac5828d4304be0a7a2e3c92d038a0a7e1818bfe8483067c682408f833e023c6944213935200520cfc19f048225742c984210b5a084c2b285c7053e1a043558789118a23a400a8861060626a42da8c09099a3aac69048e99a9a37c41818573135a384460348c58aca0fe45868b0f117a373433786d70d3e14cc266879988a62bc23abc3f90eae348c5e48d4c8eaf0fe45e48b0e8d03164c89587990d021d5c1808c5318a22afc63b80148f3315944c886b708a60c0461d84cd1342557a14fc7a907be1e6414f89b88f3301444f891c10d021d5e22983010c991a0618185930aca16cc180887b0fae0fe461280f917922b0c5d88573014222522f5c5930b6621e44d492f88b8f171c0f191c08427067c120895d011e1d5c10985eb0f3226e40b3830317e2084434380a11d4e08549d386810ca224723ccc8f112b917ae4ae879911d223141ed8afb07f2164c2d98bc910f62bf42f58d3291d32bec47488c588a623123ccc6ab0f31231669285311a2d1e664c8859312ba0fe405286b710d6117c8d088c503a203e401642138f521e6410988f1860230fa474c3f917920c046214799860228923abc1e314d51d3600b89d314b61724509460587a62ff2120c08f12ba067c2c982410c0a33cc57585c9002a30c435589a91a25181612087a91a220f7c4f88d1314b227543eb829f2b0d108e05f84228b8f078c4dc424183c629620cfc42112ba023c2e382410c0a1d346e087570f322e8454c886108a6067c5bb8b97099a4a62430c3db10c120f64198835097e28323ccc08f08422df23abcdc104822e843ab8b830a622ddc3b8ceab0ec30c0c5904757953218a43558591172d1aae05286b710d630e436b872512290c361808b2c848318145ca42138d220c341098e01048200c2302cd9f07be1ea45d0829f8d22084c186829f05a1171e2108b70869b1f5c8528d5d11d22722132c3d30c09023e3cc875712ba23c453b834d03c6171c047848d0ee2350c5828d45117a37c4a9482651ab9023e2e38a770b5a1d8449683db0d2645dc071830d1c022cc458e91b7011e382442086ab0a8a3c5c34f883d1a6924b61808c468ec30fe46128bc901f2238c6a2434d8ec21a3c2f380bf12a60d32478c7991a091dc635b8841014a169c478877108121054921439187221b623ccc75712ba37e40368e05125a0eec701957707f2164c0d58b011c2a23140e8909501fa114c5898e170e8227546f885c1214a06ec0de81310f320c049d98c509c2f34f42988d209c2b2c041fc8bc91c170c046294e0580da0fe42c98745014a238c35b886b108203e447885211662074461e86a90b0e2316abb85930fc642843eb90a510f20c046288dd1157e23146224df992ba1d5c1dd806d07f237e42d0859327ca3814ab485b29c0b21e485088d714f6344a496c7a907ba161c0af81c708be039a036c48d0b421d0c1ef87610d1e1614a709253289e02fc4a180550dfa24b403680b7006137e64f880a511c61adc22980f911e230f49f2954b18492cc61d5839f22ee26e23abc4210eae257258ec7eb1371)))) (q (q (ReplayFast.packedGroup 6 0x2bac2c985b310f642941e887510e7e21e485081ab07de556c5109095060a0abc07c8173155e209ca6d835d15b51a564ed820380122c042c985b310f642943eb83cf04060d5e44787508037164c2d9887b10f206ac3f08c250b82209c033801a84072c040048a7d0d2a164c2d9887b0fae4e140a183cf10f242841f7955b212a0c1407c817304060d5c67194cf29b6302a1abc9a71a99080e20686b906ae4b0471782f707620e8c6df8b37040608ec98186e3042e1e7a34ac1eb1a210d5e18c87e1184a05cc07c915325820e8caaa416b90f642941e887510fae223a004c03500122a640048035172a002401a8b830b9214c44f981eb02d614c42d68b71172e2ddc3c4859107e20d5c3b4869f060a116e36c8659164105aeab28b7d02d62dda004cc370012164c58085ad162620dc4ed8b0d03d61e2457583d1161e116c1828b9a88b74d8c3a8866f0db61b5c32c869f12962aba19ac837160905ae4c885a323b61c9431c89050b46476c0b586b90d2904d635d848d1be9002661b800914fa07ac6888d3b07de0f3c29685311a9a350c68f80a3122204d469780cb1bd60e54671413581461ea43dd8135034a064c0c8892319c6036c1c48335180d04d622d8e08801330dc2c985ad001204d43c4840b0d7e0fbc1cb90a111ae074407c86c51c2e368ca678cd88d8b028c09680c31aaa19bc36b94111a791afeab49472826b07ac53840098b9230dc1e7859303560c9c296853106ae0994410800908161afc1f78397212a10640e88067060a04d463f80a301422f9a35fcd132a9651cc679850d01461ea407c845b01b604b2004c1eb0802360c004956714fe29ac4a380a70cb21ea4970850d264a08ec34f80f91b6107ee2c9882104ca1cfc1e781ab07de0e5c84a841903a2019c09a80f911a64b043d1828f104e07ec1ae886c8d2b40f436a86530d291a064ea845319dd04d639f83cf1002272437882af026918c6704945a8a3b08e48f144ef8f0218c2219c319008e14746f941198866311a00cc01900121d0c1ef825d09de057c373929f07520ec49e78557023113be00483df006a507c89543b59b4218fc55e425d863213ba004c00904ba0ac2004ca7d00321a040b3825d001229dc52c83d529360ed495086ef006a286c4f985931822065c46588d3105e16d4358cbd108a6168463b877d14cd002650d8681001214bc53e89db14c617241188a6a8d034c0400444bb8ace15a456044338a5a3112004c25d00120ac60f28a588013097400c8035064e304415884e902ce10cc2c985b310f61f5c25d83d529360c643408903143a277452686b1144a0fd406280c90fc230940ba800928751a06193816707aa526c18c8c110b2616cc43d90a509d21afc60889cb142223ac1fa8604897730442c985b310f642943eb89d314b62b5434088008867059c60889f5138e278c4f585c907aa27bca4d83b5086621ec6d086c48867429421986ef09750ac6608825d00320b5c52c83d50dc2164c4ed85b310f622043eb86b10562240c50e8a73144a03240a3814329360c6452683f50fc21e4c61242b193b630443eb86b1214a06ac39f83d31bfe2724187831914360ac441683f514951b8601a89f28d8b2f4453b46bf871a065a357c03516691a06377843289df0d14a4d44bb9002065c5424425860a281a205c03522550e3637792a084bb1e3c503421f998e333c2b18daf071905460be86bc822b14b45fc4019843e16b401a81150032057ca0f81f08033087c2d68035022a006405f90d503e21b9c722873d0e061bf41d483b1121e474c17a40198e86045418c92d104c2006494f815103e1091e78b95650a5a4f8466c421f843e16b461b8789048e281c8e9825c848f091c10fc5ad006a045410f4247863210142d68035022a30dc44281f102be39e4a3e945b28f6091c3849555261e365ca828d7d05d616b41a5c7890dad0d1618c92d104c23822101d47b04060d4a17ed4210cb509860d98dc6843f02fc86a4203a06a007412641f3880a0c648a992d1235a091495d923128b61b84003818397da482208ac3dd1b9d00d60ee81db006a04540ef85ad02424de208dc52f03e5045601a811b07be0bf4130811510aa060c0c4819d043e080c88786c50d7e23fc5068355063a2422101c855033a0f7c8b985e304060d1494a868111fd0d160c48183081606bc498877505420882101c3df0b56102c9f982031419087e42a83df08161abc38186fd125e27c20f9c52d1a31046e01a81f305fa098408a8855033a046c35a92c10fee36fa08dc035022a21540ce826103e60bf42f1840b28de0ec41d1947b2aaa18e410f4115822a046c704956285fb0c640c592d110aa558c08a8e0883e716ac8ed403583b64b3c0f98de726f603cc5ba8931252a4eb40d090d10c2a085c59b93710242094462181df0816072416b80350dfe1092130c18d097613ba0f9d37b01e6379c9b893ad16ea068449881f306aa20e45fe41f3a6e24eb4090840b17fa24740f98b3723a60bf20f9c1df26e22ff437f870714ee163c6f38189188616b43c4840b035e001c1a58345241211548e988c704c255740f9410399b60cbc69f403594ee163c2d687892ace23147c38f39020600d2277c7a909dd0cd610b8334918b2c042d9887b0fae23120f9c1f313fa16d204ec09d0349310e3a183df18860c640c592d11cda) (q (ReplayFast.packedGroup 6 0x1ca4383812b012a04a41d785ef00620be4334910881cf073c06bd0a10e7e06ac0e88795065100f618c823929ae4b44a978031020e0a846d5401981ce00240b3801902d200f406b8a77039a042c0f9856714f907ce1f785930b6614bc50d8a7d03e6073c3f190a51ba221d43778a6b1da6298a0f9c17329da0b02085c1cd07de05a406b8a770012059c00c803d07ba039c2c9887910f642848528f7103a203e435a810b25821cdc91782f3075239e43778dd114990736158816881af00240b490fb02ce00642c184db01ae114c9964169806a16b43e080350b5a07c407381f314ee006427781690ace15a45888bd527c22b720b4c4ef08020f5407381f314ee286c00c85930012059c0b488cb14fa065c1e886ef0ea24e9c1a98dbf0cde086418e890f0daa09f417a416982ce42840e681691ee233920f9c0350b5a07c40738baf07aa002426d81f3143600642c981670b6a08f41e8821f1196065c3a886ef0cde4e9c1a9850b049e086418e910d121e3fca11ec0e714f9087e0048bc50d6107ce50d80190b2621e443d90a1214a07cc53b8f7102d2332c00c80e70012059c27781cd043e0064073800902ce0f5427781cd1502065c3778c61149d07ce43c8a1b0032039c0048167006a16b40f884ef039a07cc10fc567150107ce00484db10f6429443c801901ce059c27781cd150221d40cb86ef049e29ba0e6c40107aa235c85094f9128e08f408541698632101411c94d725a20de4a97803102e60a8497f81cc807b0f7401e80072461042e4cc86ff1b7d039e004870502ce00641ac8df7274e36fc1d4831d0636086407340eb8a5e2bc2073c90f10dd01b65b18b99065e2e2a01ec3dd0632535c13092d102d200c2004c00903c61b8400481e3003200f42b3856312fe255c69d403d986e00f40048a7701ce03ac1f7859302be0f7403685b30fc221e40b988d703e62ec452740eb87de05f4ab387e081cf002400c81e5007a29dc2c994730b6621e4850885f1ee230dca39821f17aa10cc680403d807a158c538403d8032002401e80d71b06196432b80a70216462201ec019007a03ac1f78593001216ccaad87e101f2039c43d90a50032011c1e186bb186e499c0c18db5148d039e0b9815f01cd060e4d38a7e8217085c90f40eb85620022073c6b501ce1aec40680bf04f2155c58a40e78b124b5c33e875a81af1ea40af83dd261e161c0e380d701ce248c075406d80da00d400c8a7717aa091a075c091034901b600481e314fd00f600481e31435002603686af00da00f455f81190c9a00241cc8183186230ac50d83ef078a028c4888389175a1aec2c6403d80da002455f83df04ba164c2b485b310f61f5c43c90a107320f7c01e8c31212a425c075817302861b8c615403d8b2615a42d9887b0fae21e485083990a2230c4aad9095212e4c840758067026200f4056817f0f9a255438e40eb878a269c629406d821601b401a8a9880db00d40858d6700120d7403680352aca364c0758b7d1c5a1f5c43d8967099a0d162298b7681d70f7c34785ff289e1bf4487864b0daa18bc47f406d806a30dc03680ea83070f7c3a1834525761bf418c945b24624b44202819319a2060a075cb970c3e21ec3eb8e2d16f901b601a8c3707be1d0c34785ff289e1bf4487864b11fe01b442885b3081621ec18c92d1068a098491882450fae03ac082911d018612e2205c3990986279c4ab93b486bb0e645b8419f833e2dc2085c10b08160cd4589883700120f7c3a185d317362b6c1288319068a064c1ae45d386b6276c58980a30d76362c2c6c0bf28c9102e0858aff0216102c1e1859300120f7c2b183872ab621e407c8695161e269ca678ada881700241cc8aea8217042c2c6800907be097469e840b19b22f541828bf888171634085800907be09742058d3c84bb1ae43bd8c13122e21da085c58d00120b5c08582350a5a14c4205825d19ba2f541828bfe84bb174c1ef874323e2064c6bc834504ba06922e9c01917aa292a205c74107de0f3c2b4839903560b5c0fc87d510620414716935301860ab41c4840b0ba603e40e9850d06be51522e9c12d0ba602845f842358e820fbc1e785690b2606ac2d9887b0b8208d2085c3df0d7e14b43278f171c2e29fc3d480a302160c14ac88c088c9f1dec6c988770c9e262a35fc5690b260f7c2d9955b10f603e43eb8e2d0d2a1afa371c319080a4aec8a9892d06f11afe2e98d308d2b1ae43bd891b182516362c6800907321afc34a46c588a651ca085c68f0ba61eec08586ed00611a561fe85690732164c2d98c2510f603e43eb85d32b0d1636004858d0732344a2c6c5690b260f7c1008d9309de51cc2d9887b0fae38b4679451d9612114c57941f98ad20fbc43181f906cd0d7604e947a808f101428e4009806a002459a8009157e0c9c16b8b010012011c1ae816b0c9a114c08c435d94360d5e0f58c3084070f4c3eb90a5278606ea0b5c3ef07a61cfc2c981ab0b66556c3f0887b0fae170411a8328808f3144004c03504062a641018009160200d402385c906ae30dc0b58de117020d7447742af855e21ea1aec58d091a4b521abc2030dc1011e1e781a904060024580803513ea07ac5b98c3717321d046f0864517c20fc443c887b0e2a0c143eb8b23020a011c1568b6306be209a157c7d7214a0d5a101c0091602080c586869503d6) (ReplayFast.packedGroup 6 0x32400c832703ca002404780c5175e14bc1ea806907f2059c274858f029e3184377819f0232276a0cfcc51157e0f4c0738800829f07945d7852f1436046456d93e105c104661fc84e90b1e0f3c53e8a6301ce1d442e4866f107e29aa062c1e5018a07ac60840c583d60c9c004808f00d20fe43f0817307aa00640f280c909d214440628c6114be191c31d9431220d03161fc87e102fa293406288f30c090326193800900d200640478119033e078c0a780c904020c040448511128a332c5ef959f1ee108061938009011e00640448c2b27c226fc629414f864e067c0f18119001201a42b48aeb020f0c0455f40c9864e00640cf81e302320224004806907f213a4047858f0a2230942d987e101f621e443d817d21421f5c083830115a62cb408280c9029d041e00c819f03c602240838ab4833f0464193800902de01a208cc6f300330c9c0048019033e078c08c806904020c0457542018032067c0f18abe839b0c0452a419f864e0024034811902df286c099c30114b104660f58019021707944ed40c587f21f840be89d080330c9c0048421003201a40628301033e2dc200cc019064e0024047851100d20464085830103d651ca085c119064e0024034810b07f200642b4808f0fc205f418081eb199604cc6e48d1282670c040998d108233042c193800900d20fe42b4808f0a2204643f0817d033e30ac6e48119036a3854618410b864e0024034808f0a22042c0b7819f060251ca0cfc1eb003105be0b7835b02160f3c193800900d20a441fc80190ad206d40478c251b421f8407d887b02ee1f5c0828301018603240f5897b033e1d04218801b8e2e006a0cfd4e1184d05be0858019064e0024047806902de14b40f5830119f905be0858327001201a41fc80190ad2023c6128da10fc203e443d817d0fae38b40828301018607ac66285ff0b0a1b94880410b864e002403483f9003215a40da808f0a2204641da8c2510f603e43eb810712f607ac618932117920c0c061812d01422f0a083c3270012023c03483f90ad21f840be8c2a80330c9c0048421003227ca062c32700a300242108b34803300642b483270012023c288806907f2014418c8a1b2ace36843f0887b02e61f5c9c28301028629641ea8d5e80a30fe42b485112ace00d63f0817d149500661938009084227cc00c897b0ad20c9c004808f0a2201a401a95670bd500d61938009011e00644bd831907fe00d200cc3df036a0c9c004808f0a22108400c95651b4221e443d88d70fae36b44fb8201244500662b483270012023c288806907f2006402895670fc205f41808a4280a31e146199431064e002403483f90ad206d404785110842091c14f87e102fa291a01ac5110b5a49646d0887920fe29fa00cc3f90a2204643f0817d1421002600c80350216078c54c80c500a205bc1e285690012006401a819f172a2e242e48b7d020e0abc6d0419f818a014400c8009006a2e542e483bb16f90146085816f0826006400480350112014459a8b6107d6093c2f393b51c4e2df20b7c019006a067a0b5c34d10f5042e00c86e0820f14bc5ca823116ed031600c86ae808f03d40d340198032078c0628047020e042c01e816a8217042c0838047018a00640f1816b860a2aba085c10b018a041c1e1804707de002400c81e302d62c342b38b0515b605f47b887e10fc614bc8528af110ea15ac57c416b83c61ea41308173032242543f190a5161a21d457c87bb02dd042e00c800902ce1c14028824f2541041e00c81e3157e011e0838047018a0f1400c8327001213a40b5810b001200640628047020e30e40b5c24f02d60e5c8508c55212905ae050856902ce05ac1308173212a1f8c3eb93211c5a030c69794c91a8614bc68f416b8ad2164c2d9955b10f603e43eb8169912a4c82083c0c5001200640f18107011200f40e64107818a002400c81e3020e073461c8008820f011c06283c50ad20fbc00c8593001213a416b8327049e31440b580e70ea219bc6158c4727c214bc629903d1875011e06283c500320c9c00484e900a2011c12e8107021705a41828c06820f01443d48569014209840b98191212a1f8c85087d7072e4c8471680c3025a041c0b78d2e808f011c085425d80320024062859309b6014412e909502e6362c130c0a1266d09762b487e32142314426a80150afe30fa062c01903c607ac57580090032078c0f5826101122a9c062810b0b2609e415085c904ba006418c840510f61f6c6ff42a183d60224688427986ae0062130c0c51b160062073c8cb11a642843d180e6847b1f5c06b40c58032078c0f58aeb001200640f5803d1862164c2b4823d049e34442e480c504bb16cc10c8944818b17241e781eb02ce13a4193887910f642843eb90a5037a06ec3a787510186032406286ef0cde053c1fa92b31989093e01e80a10e860f7c439949d137e37dc36586cf0d121cdc1d48e2f0e7508f6004801903d6028401e8c310b26059c02881a502e634442e4823d07fa0fd46678443198908f60e790a1072d087e7168cf482d305a40f941cd897655dc1f78593064e059c27492a10dde31443a78169039a232a10cc23119e5053e0e881cf00ce04c40a787c50f1625cc0be898483e7159c1f78593072e073606b853482d3059c3ef88d5071a3742085c7a902ce0c6420292d10326261c66892a1034a))) (q (ReplayFast.packedGroup 6 0x2d2a19bca8f08a62a52194d4c30fae21ec30f8b96863b0c044ae430f85e630b4183d4c318310bce7168a2519e2053464c42e185c2041e0838ac685c3093c32f94db155d0b0659782b196f217244498b84855f224c5a142a1a5da1dec5ca418990f606243eb8be2853f25ac5bc85b311021f7c7168b2e853300245948b4d151202d418085c912ba2d5c127d2c107461a520fec4051c5d076643d8881214a1e944bc8301035e395457f41af95b62b1c1838b0c831321ec44087d70f4a530c4bc830506022d7458d88891679006646b90a114da00245a48c9b159630644b192e10a1a527c5128105079e1a7c098814b0f26499c1488c9d06ce00620b8c0211ace04845cb8de110f61f5ca618b828243008454c40b580122a246b38b2916b237841f88301043202d433540f7956604640fe8aa4816b0c144ae8b470d3e4c1c58b408782e206c43d8402183be076c0c494df01ee077405a800907ce0a640438021013b114c8c14021881e28240ea811d022e242c010809d123e2f04399832308aa1ce2010c40f1412048408e81171216537c3a281af118645cc0ec91b3004254fa043c009016a07740c48299081e2824a6f8121023a045c48580f70d6e4d641278a7708a61c9414f82a1010e52d436a42a18a163e4c40286d4853f002405a81dd03120a642078a0929be0f9c09080f70842093c53b8453112e047408b890b01e61d140d780212a5a0ef489185dd23662044002889d1e8e0ce47b642998d6e103c50494df0b5640cc432885522e606748d98f5b0995093e2c78afb0b6a21ec3eb89db14d62b548e08c71083d03de0ef80b503b606bc61e80b50afe062420785ab035e0024a4984b5066e105426f80f707ce28243a288e303b2477c396890481ef062407b80b483b3178ca96922a839b11140ec40f78d1e03da0c6c57f0abe124413a418983be07340c481dd14ee114c8c181cd016a06240ee8a7703b606bc2d2818d23ce18e422f82990e2a093c57d8d650e9a294a14cc4db14c2358a127c1dd0012287c52081df03b6277c0e682af14dd073605a81dd0312207c53b418983b6077412782990312287c0ee8a17142a077c05a800903ba283c509816f054228420c4c1df05620a7c14c81dd049e02d400482c1099a06240e68a5914964b3c3f64189884228dc09086bb0b52379c2e484cb242611540c48a61147d0b060ee80091472294c0b78a47259e2dfa158c1dd049e0a7c0048a6f1482077c157ca5d1c5a0c043eb8a3110664b3c155c979149d0a860c590330e66045c08e890b0bc10a6614c81dd14350a660ef858f05320a7e0ee89da853315a40d4824f03ba002414c85b510f622043eb87a515aa38b45128105040229ba14cc569147228d406593130ae509e6575825d82de2b6a127c1dd03be093c12e80b503161ccc203892502ca1114a75913c84bb0734525424fa6f61082100c3c90e820fc47e08500839b29fc0b78a58833f14bc53140b583b602d20cbcca312d221d460c40b5816a077453840b583ba077c52c81dd0fda4dc40ee800914ee18fc43d87d7016a077c4e240b583ba29dc31f887b0fae02d421094c323a902d60ee8a770c7e21ec85287d7016a00244de89cf1caa4dcc4ee40b5832e077c05a81dd1456073450c4197a6e2065c05a81dd03be29520cbc1dd14ee065c05a81dd14560c0450c4197816a07740048a75147605bc9678a48816b07740cb80b5033e164410094c30fae21ec31f838714ee114c0ef954a8403077c0048a34833f077c52e40b5832e06a42b181dd078a067c21094c3029a1f543ec87d711ae2064419887b12f218fc53b818d04021d042c883f1240a378445f87150c4a14c48e184d7108e1984127840706fa0c3c41380b505ba1a9445288a7053221c415587210dbe0d02127c4531489080620992f8833f065c0ee92cf0402067a10cc3f10e820f140d4887910f6220446b87d70f4a48140de8bb706be3892100c0090c7e21e443d88d70fae530c100832f14650806a618a40832f07740cb81df13a5065e0cb81dd23a9065e0ee8197033f4dc453b419783be0774004863f10f2220446b87a5259e067c0cb81c395de0cbc569419f95a20cbc564419792f227420b7c32f0fba25e20a7c38515b504661808303153d03f613881c321ea03d206bc0552571032625b80c58362137c19b406990f61f5c1808bb480a334549f08ccc8037019433a848a80330fe43f08177184a03ec3a0801b17e9002600c832700121084034805113e607ac1808b7080a30c9c0288019819203145d78018818b0c9c00480c500d2078c0b74019864e002404780d7018a032403480190a2203f408c830115d625142e4821882330c0468840fd864e002404780d70a5e032403483f90032059c274858f157e31440cf8c3b0dde286c769850b014630fc21f8015214226a47b880bf18a60ee461540d7818a0324193800900d2035c2b380fd03c628741808a5a81fb035c06280c9064e00240348aa7060212ea06bc0c501920c9c004806907f20064047858f0b661f8443d817d214a035c1ee81e301fa0c0452d8a431952065a07eca11142628746e18c6081af0c9c004808f0b1e16cc43d87d700d20fe43f0817710f2309407e80fb018a032400c84e902320c0457587f901ae4e14082898f0f9104661fc8327157e1fe406b81bb037a25643e440c583d6) (q (ReplayFast.packedGroup 6 0x2ac00c85ad02a2028c09686bb08a61154909865d1c72007c0158e2f0bda0ea46c5865928ca1e343c487370eaa22620a8c0ab003216b43b986bb2426197431e88c900fa3a6c24a8a611c721e24007880681a716d443d88810f4a1f5c9909097035238b41008b808157238c00c81fb043208d40a88c5b023e1154069890509ba02aa0a8c3bb078a15a40108c0d0afe093c7058df117924c8406194e1236e003c33781510602312445e875082a337c42c9852f032e0544180838b174505461e284e9001232b40f98150849f0eec0108c0d191e32144ae8171002631d462f893710f22a842a985f5115d08d60fd810684330084aca81fb83f60062103c9370a2a481469041fb8f7652643b982c90a9a02ac46441d980a208c42978cef27c2330a0c7c18f034906360d9818c832f0f1435e85151115054661182311835051e002812d014249aa080c5690aca2a42055d48708ae242a00cc0ab003204049858cf9028e114c674414788ca552a080c019015606bc00485310a5a051c0fd81010faa1f5c3ef88d502a207640cb94f71a210766449956918ca26a4684415180120544a7b81d91a0e114c67641d9849e07620fdc00902a2530c3eb88e303b31a04682415182a2325a0a3c0ab15d5006605581af0b2629b400485b310f61f5c852801919362b9461683cb10560bcc061800f17b6088c103888f0ea23fa43478cfe803302ac0d7859314da16cc43d90a50fae21e4004801902022b8c42b8147158a224c4d4842c828f02ac00c8009035e164c53685b310f61f5c0808ae3214a215c43c88d72142093c21683fd293e4b8421881730d3e1c546208ae7299e070a00cc0ab035e164c53685b310f61f5c43c88d70356002457594c3183228941e78105028e030c00c895d05220fe447194e1136e328c9708bf506ce1dda00cc009015606bc2c98a6d0b6621ec3eb8879004200646e58ca4835f00845b8415188a63272080c2f3060d02d685088d701632ecca4f40ab816a02c405580f702023114090c3c50ad20fbc2c994c3029a1f543eb8df10ab242840fc887b071642540e8863f0612019c090880a82033114a6194f70fae20cc43d89790c7e314c6158c470b86314207bc009184102ae05880ab020203dc0a88301190206bc6928deb19b1062684a81d103121d9a0a8c1d91a7a093c69d85c91a4903de09c810102a203dc0ecc301190106be180817081ef0f142b480f70faa06f418280c3001e2fe207bc3c507de164c85088d7212a1d9c28a83ef0b2642840e8909505ae03da0c4c51501ed05c61e2897903f220c20a8c10111c634f209cc3c50ad20fbc2c981ab0012279c3f085b302e621e443d87d7037606f40a1832b06660ab40d28827014249ac7144101878a0fbc2c994c329ee1f543eb90a1106621ec1808305212a07444bc863f01ee04046478c5f02723212080c1011812363c67241398b863232080c24f1a86152467140ab816215a41f7800902a204044b280ab195e15cc2e483010faa32d44ae824f196e218c6f58c908203002408085310a5a05c40c483010ad2164c2da895d027238b40658deb0fae0e544ea8c9282730f142b48ca70272028c3ea8dfa82e30c740048171197d0546058800919660c0400481010a5a14c424c83c50ad2164c4ae817102a206242da81390faa06f40618305025a02840518bc682730f1485081f9027106263a083c50ad20fbc2c981ab10f221ec10c90a10f2a1f5c84a8bd703a105c62b481fb049e32f20a8c009197d04061e2856907de164c3f085b3060208d4182817310f625743eb90a50376223c0a18751034a02845e7824f179902c655f80b115fd037e1c2815081630c040c480b115ea164c06f90a10201037e0c480b115ea164c06f8101906221e418289790b6618fc2988ac70f322aac6c78ad881bf2b1c40d90950b260fbc0e88189078602c457a80df0b6618fc29880f70a3a1ae45988311070a169c1b540f791ae019c0d587410ed21d9c31280f7104e04041b383151fb903de14982950be1037e84a8173078621ec44090a50f4a4d4c182897905c203dca6d814e81632afc2308aff0b26037c2da85b3031212641f7863f0a62133c4299111243a02c441888cb060225e472a81af161e04e43f488dd0ed21d9c31285d082730fbc2c9909502e20742058c59301be16cc29884990b6a133c42992350c7e06241e183ef214242540e8806701620a4408088e30a3904060d5874106ce209c189817e8163019c24c84cf10a6444492283c302e2040409c80b106ce172a06fc87921424254180817301bd04e646b92e1158e2c3c1278b0d0dea27e459840df8312002443c888103b21e94182897901ee0284587812d034a034c06f9547006204e4563938115b506260048ace82e3019c26788530243491491a8d98816b008405a812103120a6414f82a102e22cba150c189056205c62968170853f0a64010829f165e2de45c3830107e22cf47138305070a2c6c6c78b5c853f008429883452ac90a66010800916a906266b38299053e06246d082c102e353dc0b88ba1055d0a7e194829e816b008400480b511c60cdc19c8b9705422cbc1a0830116790d06a4c85a12ac90a861f88591298614b43ea88d70ed21a7c9338b8882e30a8412785a3171502d601088e302e202d219bca930a5a14c419b4339969e14b42988b5108a6) (ReplayFast.packedGroup 6 0x2ac50d81050b2607042b28057003202ac0048a3d02d220d4417809d0b6905a618289790fda281c5258193215e06248c1820e81ef164407b40df8aca1334214853101be21ec2d7853d0a7612a206fc84d10b614fa00cc0191a7207042b283c3003200242c7810503c628f406f81af033e47040b441c180ae02ac53541af87de164caad87e10b6603e4182817311021e940c44169949628b48578424828f1d041f781ab0c7e13642968879108e2f24aad866b0c8a1f84243848900ce18942f841198b1e296c52885670a5e16ca069c6610d4a204c45540578156296402b80ab1435015e00c81ad028e30f40a38057020a164c055801914ee046406986d114f9051e02b81050156006408c816923fe051a0b4d567028f164c2d98267133d04661f7859310f2220485087a5212a07440b980f9060a062202bc105015600640048057035a046461e8593135e234c41791ff11dd04662c98a7702d2051c069c11911dd015e00c81ad00ae30f40694189801228f450389790311034e02b81050b2602ac00c8a77028e29fc08c83050b6607fc06993e107de164c84a81d102e603e40c4ca4b29b61fb20a3c14710f1034e3f488dd1762034c3f64119932a067a02bc105078602ac00c81690232015a0c1c59323fe0e1a08cc18314fe114c2d089131b0629344cf811880af164c1828a7100120e1c53e8d83140e015c05394a882d329dc0b481478602051a0b4c8790c7e29c20a3c8d714fe2ec4a678a2c82330fbc5e48de109f228ba083c6430c7d04160558021804227ca07bc3f1021d0326359822f1a9d02ae0f180198232032407b801901f2044c0d78593020a02acace8c0f0fc64d22082c147003203e407b81070192044c0d781050b020cfc3bd8c6f10d618e447a4147835e006407c8107019203dc689850d0fc61f5c6798e2d186104162c98009061e1f5485081d107f231a2064c0212256041c2b480f7003203e408981af0b2604142bf83bb096e032409c80c502a2074461287e303b20d3468341058b26044c2b480f90012041468987c30a72051c30b81691a22318c3a783f924b5041607c8009020a14e40c4410581f204120d7c0f7035d06262b481a900121d041fe850d184a1f8c85087d7214a107c0c494c3185a33fc19894530ea1062664d820319450416347856907fa143461287e30fd2552c61887d711ba041497080c30d3e55c20b4d4c329ee1f5463590a12691051e2c98c9b19462574132934881931614064874317a203e4089814702a22514612415187fa0fe463641478212043425b890b0872137c8764119804244aa083caeb01ef00842d681f1020e0f142b481a9003203e400481470b260fbcaaf81d10fc642843f487d71062237484b843b01ee044c08c8151109e530c4bc832b182e31446228c2b0382314c3a092e105ba200a0a8cc1d12ba13341818c1b173a028c6cd41198fae38b41808c7a81ef164c07c83ef03a21f8c3eb90970286428441894030fd2044c08c80f7109e530c4bc8c51188a30ac09c8632823315a43eb932101860fbc1e2843b212e06a4004811906020ab444782b312ba0cac1ce81510d1e32320a8c4b9114638ca0a3c1890226006209cc1850e6504662b4847a820f008489580190226041a080cadd1caa2b5a069d2e10d3e270a00cc0210b5a00640f840698462298a00cc0690032238c4498c3101572bac68885c919e5006603480ab003206bc5758d1319e630c471687d52142235c28692e105c631a200cc0691862006405580d30ee61aec31e807d0cba484c08c8569020201a41e7813913aa3a6c3eb84d514c2087a09cc65d24262324051812d018638e40de801f00561f542f688d71b5e381a069c6bb0cba484c08c8101015600840349309003230d46138cf701a61f5426690a119de028c229812d1a1238e47b8801f005617b4667410181560084034930900322a34595810116d238b42e487d50fae2dcc46b887b0b0216d426686bb16ce484c0518453025a2db471c81fd0f9502ae01080692612006408c83bb186204e411880ab1a2104e62b489450b6621ec3eb834d020a030ca708d10823301a4575401b8e8214bc00d40d38ad200242da887b0fae041406182b3028d02ae21c84550afe1a3c2dc8f4080d30064055815100d204e42c981190ad2034c0b4830111261adc2d392130cba132c24a80f703e616d42668201187505a660b85c91126323208cc06902a202ac00c86b70b4e484c32e84cb092a2b1c71c800f023104e603481510042564c09c8ba1164e17241574139804202ac0a881fa80d305440558069014606240698565020e04e4180816918a504e609c8c1682d337c40b4418980425652034c151015601a406982350312382c18085651be24c84061800f02da13341818ba28313305c6478e2d0faa1f5c85088d710f6275484a861f040e321209cc95d078a164c0108c0d1c5a04e43ea90a111ae06246474235958e0c042b28ac315720866266816daabe0b8c0b640d391e231ea034c151004202ac080821900d22e844ae8b45164e2ce42c884cd01a501a60808a8f150a2a1c54e84cd00d24a6210cc02103f70c3459d4151815600640a8840d0d724b0498f82f70546484c32e81fb0403028c71c812c83f7103498f807d1216197490987cf0f7e232458a8623088e141a0f9c87b160e1f5c7168c5082a3))))) (q (q (q (ReplayFast.packedGroup 6 0x25742d386b7044632c4266955f060603e40828bcb014b08940b8407980a603fc05283ef0b26000c1e2801b0ad200640bc81b9277a01e40e28979070a20cc41a86bd02224cc44a787d7105e019c0ba80ad01422fdc2da81b7029213344d18b7a838b338c1078223099a335a03cc3ef0b26000c2b4801b18be32341c28b070766253c2da80a100f2119c23988f7204506e602981790a5e006c6428d43041e13341118d2882f30fbc2c98003078a006c2b4955b0b66043c2d386b701f22c1c1c58385044a301c6718171814208543bc817881ff014c05280ff02ab07745aa40ff8036014c001856901fe14bc298815502e207745ca8b61170627e41d9897909b61bbc41987d709aa2fdc2bf8143061505c60ee8b8882ab07745c48897170503fe0298003003603fc0ee8b9516c225e441e822316f903fe00181dd18ae2e54a7b8b83112e2e242c7893709a22882075c1c5043102964af801a813b16442b4809c80af07745cb405383d6015c05280531a42006c0ee829b05ae000c2c88b7719d6347c1e280eb19a605c40fc8cab002a0f6c8bb8d1681d7006c0ee8b770b22000c44890fd0402005468b4053803602943488052814b07ac02b8d2100ae07740528003003616441118b7718ea347c1098d16814b015c690805703ba006c0018b7718ea33ac1818be71be2071431590971956053468c40578036000c2b485ad03ba015c14d86bb0ee6044c97d81eb1b52484c1d4839f080a07d4464845f23a64ea409688f904fa030c0c38e9113760504337814302aa35540dc8b950faa164c7188e171251015e0f5801b04460774001856900ae03fc0528b971a9a34c465f859301d502964ae8591014a099c12740a58b222e54052862916a903fe02b801b0446077400180ff172e344c6478d4d1a62133410740ff8b5a1e242c880ff02a208d4634824f99e6084c68842358ad208d434f86d70cde093c2668d2f18f622f4a94424f8b2215a40b685b5160e323211ac56903ae14cc2668d2e81ff16442b48b7d099a16d443d88810f4a03fa02bc01b04460774348823512ba015c1278cbf038a0c0c604424f8006099c1274057994233cc047949d099a046c0cc80572081099e4ae856902da07cc266852f011e32c2127c95d00362dc45aa81c50ec108d600d822303ba000c11a8b971a26323c6988593099a16c469e83030c56302211ac01b03ba088c00185690b2208d40a8824f10f627542da8937099a34a2127c74100060f2c00d869107c6088c2b481a90fae20ac5fb80c305a20b3c147910d10060cac1278cf3099a4db2127c59100060f2c193801b0b5a4e0c4a7869f00f236a211ac59116e22d045be84cd0b622e0c181862b164103fe5b8884b172903ae26688610b690296297808f16a9000e0f181eb00062baa016c0f9020a51c416f40038006006c962802d01461adc05286590daa24645f940a58036000c96280ff158d00b6001801b12be4b14111824f158e00b405286ab119220ea052cb0d046a2b3a016cac707de2bec35b88cf04ce0294047802d01d622d2133cb0d04ce08d6aac820e84330f8c348877b0eba1b6c36b860905c9000e0f58aeb003608d40f585ad000609d410c8b0e84eb1aec08990ef080a362c32c8da8846b158411a86968433093c001801b03d60862133c303154508662d68ac704322c343c488bd2a5219bc36d865901fd086618181f3155e18ac229833480072c3c00d82230d2e093c2c981ab01a21d0410c829b0d761dcc08992fb075210149d4807d1192362c265800f090a030c06e88f912462bc457c92eb0006055457f4219849e006c1118af115f20864563424f83ba2a6211ac69313fd088e34995150fd5037e1fd87411105000e2668531227e10a406f887b286e13b400142018d2600bc10080e3238d087e0688d7e841f159c39f83ef0b2606ac1e0955f0b6a0b6c43d8881100642943d293b3065a4d4a0c6c18d04e9081e2968b8c8407101497840219b760082100c1b7044503162bf80c482a30fbc0a8401985520062047c327011d04fe09f832481a3034470041ff809e11f485684fb00e2243430a85cd089907ee1f0935b038e160c94982ca83e70fb45e4418387e60da2085c2511aa1041616b89a080430ec41b8401b83e600660fd8019020a042c53e85c914d50066082802102160f3c2b48183003600640f28009186622cc345823103fe050c05581bb0faa50c41dd8a77016a35320ffced3290e137438541fb803600640c187851b0d006e0828a630042042c0828183003207fca1885c90b260f3c2b48a6b14fe006c0fd41ff820a08040ff8a7c8403041453e810b020a00640c181e500120f643c28c330b024b6c0798a3d140e42646f741ff8032060c00483d90f0a30cc2c0875f25d21bec48386510f360c5c36c410b820a042c00c41fd9ed600120fdc3bb14ed060e0c181f3820a286a0ecc3cb038106fe07c93ae83070414538801903ca060c0048105037e28f472a88d30f462e4a0dfca3f13b227720c1c01903ca008408281f3003230cc0ec852d14ee29ac4ed81bf0fae21ec0c141d983e60f240ec4021820a00820f9c009147907664ed81c18ac6053405541afa1a617e454d4189a1a6369c54a416982d20adc75f41698be63fa2082c1eb003102ae2c98b1d0b650276a7c9240803300640558a5880af33f42148cea8033) (q (ReplayFast.packedGroup 6 0x508cab38c250fc210c43358a2d14d629c447e806702ee1c6438b86a101f600d20bcc02114fd05163eb83cb17ee17040a2410f945605c44e640358856081a010c02102f200241ed8003002e00d42e78420806b05e461b8179001250c42d6800326d2000c4f98183021e00d41e38567004225741f68179000600244dc858f149605f43f086bd033e0e247558a06806b00844ae810f07da060c0018a7d13e605e40048003002e26e42d689bf02ea496401a41839b9205e60018021147905d62b28a6a82e314b40ec415594b6041c52a41498716281a0a3ca7100d22e7a090caeb19fa006ca6189b900d31f5c500402180d2537c01040698006006c01089a500d104563d9801a820b187400d4069a86244aa029c017003500a64e28a548043006c001801700d2014c1f08029035a1034010405380d2000c087805300360a6c082801714ee163c53589db002a428496080f91fca43c44f94053821e01a408280030036005c53b8107079a159c4ed8a7100a627cc2d580a510f6039c3eb90a507d62fdc0de87510e9e292c0a180c30cde1bbc0c58139039a12f2052c58f0ace0452029c10700a501a603481db021e000c09081050036005c53b858f0ace29ac4ed8a2d07da039c2d985b5033e12fc052883312f2292a090c10f020a000c00d801714ee046e083858f0ace276c5168a7107da039c08ac5b30462067a034c10f020a000c00d801714ee041c03483e114e2160c0b080bf064e50c4001810714e21cfc2d689f3145a015c525938b081228242aa822b1c3d01a608781050006006c00b8a7700d2041400d801714ee1cfc4f98a2d041e015c8c180a5149501a608389f313b6014e47e8a7100a601a2087d43100062962082c00314f900863e786c70042433a07fc9b9003502fe2c1954281630f2c193820511ee349c19d8bf681570e8449c407991921dca02bcf7102fa06ac1e083850622060a029c3ef0ad214bc49b8b070c0900b643d888101ce1f5c3d294c312f2336a00cc32b01bd000e0f5801b00064b1400d8003005a16b413a400383d6006c01680570b26000c051801900a632840478423017e34440558d130d6e0294a058079199502ae00d90df11b61f8c43d80b11b41014e00c801b005a015c2c9800300a6257c0528d11199653dc67e845304be341403cccf31b4a3dc2029c0190036041401680570b26000c689805300f234444d4825f002a33ca029c3cb19fa1b140e040198036015c08283f9005a028c001894f0032014c4af86b7014a03fc64a80ab071232c45e5865924a903fe35b83f90b2615a400d8eab017e233c36b8c7d0cde301c63f95288157015c2c98003005a32f464a801521423dc42298cb880a70064001801b020a00b406880570392028c2b485ad015603fc349802f01c6097c4a491b724f21edc09687890a8a016c01880f900a64fdc229955b011e061412340ff803632c4755830317e102ae00d8105005a000c02b80a30ad206d407f80ab021e023c755875706060452087c3c50ad232fc65e816d1be222f49dd93208157000c01680a300ae04141fc83c50036114c055810f11d2059c86f821a821f164c65f8cbd197202d400a40ff8b2615a42118079197e32cc0f9816d1be2051c990909719721274275932313a90066001802d0146015c00d810507f2253c2c9856900fe0e2c1c2801912be1adc0528ce317b2272432c941680330c9c016801b0b5a03fc001802d0146015c00d810507f2253c1c2838b01a216b400c807902361e240878d3117e2519434f81d68033000c0168057078a006469e81c108a63c5a00cc003005a028c02b801b020a0fe44a7838b003204845fc8659042a53cc8c4411b800600b40518057003604141fc894f070a0e2c2b4859300fe0f1406881a908a601e4055810f0e7e083ca5b89c9002a1f8c24d885d212a211c2898d44821f301c671865902720a2ca798c1e820b04140f58c68820b006c4ae802d01a2000c02b80a300320fbc4a7838b070a2efc62f8659014a0a2ca798c8f047e048401881391901015e0f581dd1682015c00d802d03ba1dc45b8405783ba2d045b883ed02aa015c00183c5003600b40ee856912be02945ca8b6101ce180c4bc8385170620cc088845304be42945c48b7d2776209202bc15503ba015c5a040ff92921e2402940578006006c01681dd16e22e5c2c8805701fe2e5c5b885ad0f122e540eb869f0606116a07fc07908a65592073c3cb10f6416c440405787da000c1e58569035216cc087887910f61f5c5fb832b01be015a055c569015626043f040a58d6e169c48c87791c1e1b54329854e80ff232c46990a10f460744454882a80f31a442c088ed1ade1c042ad8927284d014e6ba81b6805b006c02992c500f2164c001802d00a615a400d81eb18ea33ac1fc83c512be347c0528cab011e348c296811b01ce059ca9488010cde1bbc6b090dd0a163d6c886807f224d0296016801b00a6000c4af8d1f03d633ac1e283f90b260c9c10785a70d6e088c68b84bf0fc620cc18181d126a62f9c07c80a525e903ae11e883280f300b40ee8b76805b014c00d92c503d6014c001801b005a023c0ee858f0a5e24dc43c887b214203ac03c8f7121be372467140798c522e52016c0530036000c2b4807918d207745b883f90d6e088c67984cd005a26c203cc0530036000c2b480ff00f2) (ReplayFast.packedGroup 6 0x14a033c035013e09e2032c065003600a43d5801b07c600a42c0801900ce0b5442286fb121e024a033c01b005a00a42c0806707e20f8c04f80190d2e02943354067813e2baa016c02d00cb006400d8569006a014e6d0887b0fae20ac061896c805b027c01089de8053027c00c8021005a2c0401480530b2216cc43c887b1102235c3eb87a500ce0f2c01a882b29860cbc061810300360194a5b866f176e43646634067813e00b458080530b2216cc43d90a510f2235c0148101065e00d2014c09f005a2c0402985910b6621ec3eb806929860f2c00c801b00ce00a41f880f70cd6039c1c5869f2a062fea033c01900360a6c04f8b010b2216cc43d840507ae027486481df170900a600d809f005a2c0402985910b6621ec3eb8069006a530c1e590a50e8200641ad8029093233fc03288010bf6122c967806680d3014c016809f1602006400d803500d20f041f880f70cd60e2c34f9503022901a604f8b010b2216cc43c801900d22b94a6781df152501a604f8019004217e457694cf03be06ba029c02d013e008402980351b4221ec3eb861a80a7027c0108b031622041c01a402d8052014c0168035013e006403480fb0ad202fc30f40fb82de027c00c8ad70ac618fc05fc87b0fae046a034c01901f615a40348da110f221ec46b87d7065e20ac66380c3017e006a07dc0ff01f621e207fc09f0c7e30cc57240fb8032006c14d8511013e008446b81c3080253e40ef8188805b00d400c80290a2200b408b405f813e44aa029c0ff013e04142c785b310f61f5c010861a805b0f64010801b05360b5434d931922f621f488389010e1d00a604f801900a62bd402f8a770b1e16cc43c887b11ae1f5c85280fb065e006c01483c107e203dc335838b0d3e0464a81802d0201046608a806901ce2fea08ac09f1552041c55840298032017c04f8af500a629dc2c785b310f61f5c07d801b053621e446b832f214a00840148401022a0f5c08094f9219201b60ef806c8053027c01441158fae03ec04f8019299e077c49540fb813e008408a893a80bf027c57a801901f616442d9887b0fae00d408c83f10c8a19ac38a869f00be046e00d896d018620ac12e405f8032080c122840500360e9c1f1829b00be1f4c34282d1156e0b3208cc01b003237a452c4117813e00642d6936e81f7027c07d803481bf006c6f4801881ab123420b40bf8d364362052c69f0125027e001809f006a006400d81db035a05e44f98a3d27c209dc525409f813e006400d81db006a27cc1f0817927c2292c20280a50b0602fc09c80d502ba090c84f40a594e2041c53e409f8006027c3a181ad0032006c01a85fd02f2029443c80df0b6e28f206fd25728463782052c01911ae2ec485b8a3c813f027c193801900360f942c486911ade23b417d829b072645ea04fc003006a05e41938a710c7e21e446b80190d760f942c4801b1762024e3488d6f0536540c8bd4019800600645164035800603fa00cc0a5012600d4210809f0032037c001801b137200d408d842081bf1d2c001801b1372274c0aa834d046221ec08c409f821e00d42108019013e1d2c1fd8003003626e401085ad13b61e240eb80e70d3e187c181819f28ca281a04fc01901be043c1fd8003003626e42c8803513a6294c00a88d70ece0cbc38a8a43080e40cc0c58139023a045c1be891f12160e841d881a52166027a06fc003003626e401a8421020e0f3408783fb0b22048453489d702de00540d488df1492037c3b384070316388200cc003003626e40878035084230440a28a590b22276c53e869111da0f8c2c087630e02156c00c861f08aa067a00cc1a907820fec43c887b11021f5c3d28bf7003210620a2c0030036051c4dc41218006048208ac02100061d2c4da410f800605e207dc02114ea277c034c069298502960ef80348127076c01ac0030069019e0338a8d102e2d6a033cb49020e2daa01ac9f3145a00d4049806702f229f4608801b137213a44ed88fd01f629ac0b580a481f70f4c3a083f90b2606ac00a90a111ae02d4a4f850d0ed21d9c6d080650c0a05ec07d86a30d421c5c43d8673028a1762049c067006a043c08a8b6500360f842c18161038e03544dc8593004228c49f08a23027222340c7809300de289c470852f2481043e07f801b03ca00d403387b307c202fc06a81612ade05e49f08a59149605b409c9183111a024c0c7406780ce28b2047c7ab0035019e00d8067006a26e43d585b702f2164c60889db147a29640f981970c560522033ca2d006a05e41f28115017e05d400d89b927c207945258a59027207cc4468457033d00d60338035011e25745158a2f29ee2732047c03500ce023c580801b02a226e2047c593004226d453a89df150200241ed808f04ca18fc7b8887b0a36293a033c03500a629dc033815f03ca043a0afc95d1456041c517410f80a6267cab381f314b1019e0298a77133e008453a8a311502006c083863f0a5a0fe41f08a4110f61f840af90a502fa293c0f292bb1b86297201ac5ad006a30cc03381f0820b00842b485631605019e0828035803626e401a8067021e2572033c01b13722bd4033815187f2495c5dd8c2480cf0fe400d869107c626e40108a7513be14b40b887e1148205f45278acd14160c0c52e8785247900d60298a770b12006c27b8d6f0dde05e4010815100a6))) (q (ReplayFast.packedGroup 6 0x15c047851103ba00bc09b8af7078e02bc0ec870d276623543d280cd06b64ef43c480531e860194139821501ba064c01b8fb681bb07d47d2905f00b2114201bc0370f5e48b2066c1cd039e1062057c1eb03c6015c1e381dd01a2256c0b98193124607340e780dd083204b441880f92142072c05a40a3860606ba04ac6d50db61adc3c4408f8482025449184e3012a022c0d1812b25d634d45dc83a10ffa0b42017c223011e038c0f180a308a607ac0968057005d023e0f980d101c603340868223087a0f6c0479375164a044c057834f13da051c2a8810a815f034407180ae819b04b4057c1a104821ea49fb8ae10a8a254c880408f81a2058c0a98241043e04b2017c0e303ba00bc2bf8c5b096e44041b18139018a0dec0cf80df023100be08681e3022607740e88183021203e40f9802f031e04dc07381e302ba0f4c2ba811d07f21cfc154849902f63b9c88e8453025e0624047859709b23f9c10887e30fce05843eb8829101206ec0de80af029603343da88150f16198414b822d05cd07d60fa8201026e00840f181eb016610bc10481b90cde172410280288413081c0f180b3268250343ea87d7106610ec104842f0cde1bbc0dc80350b920c0c0148d61028d082637781e303d6109c09b805703b2136c2858505033a150c4728e31039e1cbc05f41c1935a0702103c1eb0011081609b86bb258a0d2a100c42703ea078c0f581f904020574a06842f0faa19bc85088d7097235640938a7b11c60462100c42703f2078c059820103e610bc3378d590972049ca0682052932071a102cdf111c6043a100c20104070c0401a4201885e19bc25c81271ab252620fcc137004107d60ee80b483e7038c34984b883cf12048b641e5857210da001c0032539077e0018dda83b7000c5de4137800604da0ecc00312dd075e001871283a3000c54b41cf800653ba0e6c00316bd0726001933a838f000c60a41c580062cfa0e1c003191107060018d2c8373000c69541b78006134a0d7c00318b906ae0018cd4833f000c66441978006337a0c7c00319f5062e0018d368313000c6814185800635020c1c00316dd05ee001898882f3000c64f4177800630a20bac003189905c60018b3282df000c617416d80062eaa0b5c003163d05860018bdc82bf000c601415d80062ba20aac003180905460018aac8293000c5f74147800630020a2c00318f104860018c82823b000c633411b80062e4208cc0031a1d045e0018d4a822b000c645410f8006313a083c3fd0b32234446d87e31c0e073c38a8be4820b1c344c641038d1a547a080c0b7024a42ca07fc6d90dae124c6ce4025804a125410440fb8f22016435340f78e564e82075c90f075e0be2073c00303da343206fc00316de4f8468140d38e8e1d242f740bf8006352205ac003171d02ce0018b0a813f1fd415a82b71e91027688685f51dcd024e25b88e2811f015c004407f8b2a1d040d48575072e172485088d7293e143470392e10e32145c42380b301a5015e001805703da2c2c0018e130006350403f81371a8e32ec0478d2b0602372c643408f80060fbc0d48e2d05760c043ea828f190e4b048508db680ff000c6a48595026e1e24709800307e204dc6a3807f197501b62e483011919015e001809f00060274049806d03da2c2c6258d490006384c0018d4707de015c64386b9258603e47f387e3214220c442740578006351c39f805719be000c2048d4714121adc48c87270e5a1b542ad860d133a4d2c032808e813b000c04e40a587de15d41e2843b0d7a03ac418409f83da350204ec1ed1975024e001876500da07b43c4801b1616351c70980031a8216541f8807f91be4b8434f85750dae19bc02089c900ca028403f408f906610ea036c00303da04da034c5a3081a476c17a82a30c45019e19e838300ce378c235904c80cf11dc8c040538006014a032c00319c1017e0018d1c80a725bc386903e806b000c643402d8b3a157a014c003189500860018d468037000c65d40198e3629fa00bc003295900560f3800b800629e2004cd0b0007006400a80092782005400180090032002c02f4015800628f40018015005a006400d802902f229f4a6681df13e50056014802d0b5a00843c480170032006c0bc86f7006a006c2c7801914d629f400a80b5278227ca016c0df000600b40878a59006a05bc525402d8006005c01a801b07c6006492b85811ade23b40498701121d00a604f89da802f000c014802d0032008400d8035002e0a6c0298da110f2235c033806908020194a7c806c80d300d40298da110f2235c033832f10f601a4a5b8be1148501a601a80531b4221e446b8067065e338a033c053006a368443c88d72142006c00b802100ce01946738f7100d9019e02980351b4222043d2802105562972029c0350b1e006400d829b013e019c034840100a6159c2d9887911ae53e419781df151501a603380350b1e027c03485670b6621e446b832f15b501a6576816f15b9019e01a858f013e008456f8b110ace16cc43c888121421e947b8897921a5019600c89b907ae15046d0402d822e00642028029003600d414d83d703be00b46d0887b2192019404e89f480cb0084540402d8032077c01a858f013e00b402985670b6621e4a678a9880a7027c4ee402d813e008458740298052023c01680650032006c01a80670ad2) (q (ReplayFast.packedGroup 6 0x78c0174087800e016c6c4802b0c3218f41068051025a01f437c80db09661b54ac284c5241d0206003805b1b12027401586190c7a0834028812d008a0ddc03e86f90bde020404380db096213942af84c509661b52043c05b0c32114404388a3053a48ba043c61900b6114426e8007057a09fc16182d90fde1ef455d40818c7a18642f7800700b63624015820d00a204b4022837700fa1be42aa84ad017600c426086d50c32016c228880f010206045704051808a0ddc015800700b6362404e863d00fa1be430c800b0b3a014473484510daa132c2aa86650bde0c8424a8031010206041ba8441057e08a2040c3210c32016c22882d9245e1ef41148fb906e60afa028c63d0c3202042f780510016167402d919b000e36242df8045005601f43c3802d09ca0fdc099408180a2002c2ce861900b6466c0038d89013a18f410685e90cc64cacac280ae80a3002c2ce861900b6466c0038d890c7a114435685ef09ba14da022c02b000e016c6c480450c3218f41068239010e020422880510cc602f4005919b0b3a250205ec61900b611440ee812d101e0b1c04b826102ce1a7421a80fc80a3186402d80071b12027401580870102011431e820d00a204b440782c708a6025c6c4863d041a04b40ee8451047203f499b4051800e186402d8d89013a00ac04380810df2002c2ce8051058e03c2028c02b2906002c2ce861900b6466c0038d89013a00ac043808108a2011411c863d00fa00c426f855f0cca17bc229832314ee02f41cf83ab07d249b4460840d0a1e08a4083890b028214240b988bb13e6276c7a687e30fca432440e8a4d150201441b68a3e820f05640fd40bda1de0be445183a30a1d02066c4863d041a01f4259812d0b8e002c018859d095613940408e68810f001c30c805b0df2362436a863d041a025c05e8229041e466c2ce8107034a04ec26080868277362431e820d034a1674260871e820f001c30c805b0df2362404e804504721b5405e8229041e466c0f0807d020d02f6003861900b6362431e820d008a027404b86f9005608e436a82ef05d601f47538349034a04ec0ee812d08a603f425880bc8277362403e800b23360784083c453017b131426095210335025e0f1801480db002c51f8a41020e273a015c02b0c32016c0038d8905e2025c174806d2526123c31e85ef1242044c272802d0015025e015806d2526001c02d8d890c3218f410684af0d525614490402b800e016c6c4809d08a601b4003861900b61be46c49293012e04f431e820d00fa1aa40158109027600c2015c00700b6362437c806d252604f435484c7099201f400585bf042a00ac05e84e70dd607e45168a590602495450d42158c42002a09ec4af0f71025e0369293000e016c6c486f9027a132404b84af0da904f602d8d8900da0ddc10a836f2526001c03e8031016e02f409e88a315064b4c099ca1b026628b20eac5230a4e12aa09ec0b7057e473c2bc8109001501b6003805b1b12086c09e800700b6362430c863d041a0694003861900b6362431e809d0872086c03e81d50432002c354879709ba136c26f85ef0992066c00a9275045e07bc3f782c51046286c52c89db00da29aa10cc05b00fa08640898376843715dc005811300b615dc005807d06ee086609c8dde842b0bb41b98376827b13f43544097827a1aa2046c097011a00c2033c0670906017a109c4a526d905460a8857b0015083e001800a84131a2c48280d32a4d081e0668f5709423d62102c42900bd08061ee86d283f3106c20e83bc814b166c5d44093814a46dc0498e6880bf298c0f6805e81af112422780d71b8907d62a288cc83e7166c3f941f1894e12947cc413f827e09620efcee7068d076622686370895075e35a80ea83a307ac00541c1a986432c2b641bb8f0617da082c1930e520c848f3810482f700840aec1370015054e06f81f08293052460341518af604da0a4cbf90dea2f2a016c579091a00b2097c15f02da05442e48148823f18bc9824119a26655aa085c10b174d04361ed83e316a5042e42c805918e5039e2bb8fe081c719446b540e18e9607649a040df83c203760ee800a81a31e4470d844a819b409481684a31eb90316ac08996815f047c45040a58af223ec730409381da483201ec57923bd00360068bed076e0e94063866f1aad008e00580231b1e077a011c00b03ba02d418c92d1007a226c0118277017d00f6005803d028e023e182802880e703140494053920a1db201bc60b0c221b6a017c1b9001202cc03680288007078c05981dd00a64b141038003006e0f6c0178137078a01cc46988d50f461e9420c80a50286023c918821d015d023e96280370392028404740a5a81a0702039c1370042014c01b80a5040e0f140ee92c5000620044e486ef0cde35840e48073083102960298037026e0c642048a090e4e1cb40528020815f1024504872d0e4e156a052c3db10022724377866f06a2383c3ce405383d6002409b802103ba02d402980be80e7437c4194053805e07740f180370166014c57b81d703d604dc3c483db064e166403983b1063202bc0e488b90222156444580a50dde13d4061801709d2114c9a182d3204d02be068831b04820c64047c377257901ce6ff88db0fc64b8428682e30069014e01b83db0226258420181c901c201ca01bc1eb001207e406881eb03c6) (ReplayFast.packedGroup 6 0x28401781a3025604a40ca824116ea4b7c1d5803e805f002c050808b0b420ec418c831f0482125408492d3019e4b54467802e804300840c9845f0b4202340d2890b03661254009871f00a500860c981a50286002c04b813703d6008408d8008804302cc0708020811b03ac44b800b026e0232075c00b03d604dc014878881771b34367886901c5028e09280891e49027604e80a31d4604746b440a3824a03f46b8409d822e35b2046c1eb0f1101e618c801300f2064c4a8923103da3a241bf81bb2aa901e601b859b02ce136c284895103fe46e2032ca4914660704526403594060814502402f81d601943c4803513263e02014c0a302f650c43a58003022200a4504839f0752169c8ed86b7005e1b5432c81df028e0272017d43102f6055c06e866f005e078c0b1402f805221ac367866f02f61d2c0888a0908120e7c1d485a723b6078c059842f1aaa050c06180a126061edc3b5828a805305ec3a5800302221adc2d380290176028c01781ad07ba01e404686d480f31adc2d393f30cb2088403c816f12fa0892017c0a302f61d2c0019431005203ac2f19173005e372c6e98078805f05ec3a58003005250c407591730bc6028c05d93590d6e169c050802f0d9e1a741458d53245100be051817b0e96000c0889431005203acab992950d6e169c36a86590eb200bc0a3c7ad2451028e0ab9431005203740f180b301d6051c05a81c91b16028c4e08184811b05ac8e5808d0cce05be15391231fb105ae2f191730d3a12342c3893e82c702cc07581cd02c502ee0bd874b0006055c35b85a700520eb41f484090ede178c8b993bf0ce21a74316866f2452123405d897d0b0e19640598163839201020abd431001104460f19431016600a406e80eb00ae067c0c1818f03121c8c0bc402982f600a4043c087016500a6a18815701ba02d40058003005206d4075819f02ee172418081ab1b9606ba014c00b08be000c3d48009022200a406d85c9037104461fa800302c6000c01481b501d615d4088816f0142069c10141638052032c0dc8dcb0405055ea18815702bf025c0754157812e006e059801b0012062c301819681cb039452e4155a0de022482e4153894e0ae461f4151a03e40a402f8f12828b05148234039807219e411941459e5e017c8324121811204ec79a41179d3e041c75b4115827604948274113a91e0d5481a865a819b0334109820680fb01f4899805280fb15dc2c1815280a7014c829906702763ce2029c0532096049479340538112017c7984037806e07b401b85770a8a064c2a1852b02a215e4068805300ce19240d281ef0e2a26443d481e10226152c03e80370aee15140c985430a5605442bc80d100a6019c32481a503de1c545f5899103c2044c18c854723c646b41cf83ab05fa39d40798d8d25f2074c07c910908be382203ec163063201f40ab8e091bb24a241a883db01e636340f492f880a700dc2de81510aee064c2a285430a5615e418c81a32aaa0e7c1ed91e31d120d5432491f50db500de00587a90a8e117c01b8e9b021209047048950806f117c0a8899103d61e246f281930f52044c2a184c9006e479c1bf858b119e036c007403788be11743d481510e52249c01b80530b16059c6c241138afa021e0f1800a81030204043408d863210140898d8f0ee61aec98f82430cba1cf4100407f816603ac10780dd022e046c08a807f02e2071c6f888bd281a3574400814301861bbc005808125760d546df839f011a003c0df83a680ff02cc180812100fe071208ac00b021e04b41808114825b363c18281548237002c08b80eb01ba02cc0968301060a046c08a8d8f02a9046e1cb83050236363ca67816a825b002c059811701ba083c09687d5119650346ae88010286030c37781951b7e0d5495d839f011b4b4c97d8081011a085c3db8030825b03ac08781710b420c6485088d70a1a4b8470380f90d3e1c54933921309961254424812d20fe0e7c2ae411b8b4217241cb8301038a2a840a2411781d6037410781750236045c0e18bd5060a057a0e1c301038503ae004800b000603ac6e5820d806a0c0401440eb8016002409b93bd00ae1024504872d0e4e000c35b80eb005d07e632a8ee481d70c6408992d125f638bc07583a30c6103de07b81f883f7166c8508d7b0a1907e625986cf00cd07c67b08f69027a3d9a0f4d4e725bd079e2ce920d2295077673486cd1cc904b6096800a83b7166c88d41b789423bc20cdc1ef001506365358a1b0cee29f20c0c0891e2905be0e4800882db1bbc6398148810715dc0414161a0ae022483c41598c0224d407e80892006094c7ea414188ca06da02fc46f00bd04f6236805e827711ac02f413388d2017a092c47500bd047623c805e820f11dc02f40fd88e6017a034c6b900d1031694380c480af104c02b40d381a6083207bc1250add03d630581e681e3168c07b405980b2113422784fd0d9102f62ba84d48177034c4a640af9f3a07c47a3408988ce017a043c161023a0bfc0b7408183b6071c181816c80a3136c03d91e7030e0632022c45f0d8221a4091402b80b61864003807d0c7a3624106802b008a0ddc028812d010e1144040813911f102060438081000e016c6c4802b0c3218f41068051025a01141bb88a3011207a454182a501e9022602283771146186402d808708a2014404481ed013b)))) (q (q (ReplayFast.packedGroup 6 0x68401b8047002201c400986cb0216068c06880df0052017404b80ef01c2149439a84951afa25c40189343013601349e6815901b5038607780d100de14ac62084e109c626ac48a8355009a24844f992f901c21f54465803e81df03bc0b080fd0266414201cc88702b20d5401c410b81fe06843378611018e47bc069d4c70c72034a07fc05d00de03fc22980370216027408784db002600ac25591d3022344349e9410fab024adc71b801303a9042e03786cf014601f46f6402b851600ac146410982a2042409d818082133c44092902081ff019c367845300a5022e0a2808b1e6e04ec828406181e602e484d400380c2000a01ec03d000503ee8e4800281e3077400140838106000a075d1b90005039e0ed800281c7079c00140e183f6000a06ec89f0005036e0b680028127024c00140a5814a000a06bc0d7000503560ec800281a306ec00140cf8216000a05fc1f3000500b60168002817b175c00140b784d6000a05ac5d5000502ce52b8002815725d400140a38e22000a04ac4710005023e8fe8002811b2164001408798e6000a040ce69000501fe6dc800280fb371400140759cca000a039ce61000501be2cd800280d3167400140638aee000a02ec1ed0005015e3c18002808f1dfc00140438b3e000a020c787000500a60f78002804716fc00140218b7a000a00dc5bb0005005e2bc8002801f049483b400b8006068c0d081ed009e40dc7d88fa1001611f422780a9001e01bc84091392025003e27d847d00063b14763804f005a1132005c0031d8a068c7d081a11f6240dc763804f014e113422784e90016420427d802c80170944098804322723fb413d90128013440c001c1d10012002c001808f002e02fc209815f0016083435c840d1c5e00a4007815d0036025c09780570142011c06e800b04e2098200dc0dd039a083400d8087041a103435c947f0e4a03c400580291c5e003c0bd815d036a04bc0508021004601040348d9103ae0ebc03a890b1eb6330433640418caa1b543088066804705748d988430c1e1b52010c2611246387445c401b881a1ae4a3f8725001600a426d80dd039a38bc0bd8413016a07240e780a103c6059c13081f9016605cc49181d7042e4a5407c812700ba13fc0e580bd0fc5003e00d820d002e104c005800f025a043a00dc00b00e600a200bc0dd016a005c209815d0eca003c005801b0046025c03f805680371664209876502f60f1c0ae878907e24e0c34f86d70cde0104043401788261d9400784530041004624685a10411003e005800300c6002c001815d0f1200442d0817b001e005c005815d0d7603fc96a401788a6002c050800302ba005c04a86d90ff61a74309845f050d005e00580a100a60ddc402805b0505003e22980130016028409a81e308be2f4400d87a901b6003c08483910062511ca97401182ba1e240058003002e1cdc83a806304a202847a28011024a4212031c063001501e6463801d229900460a080110415018e6c5808080c315ec5d2403f9436210453540399796301c55794f717f100de055801d0326008405180390136068c027804d0092440c01b80610f06038c18c835500f20e7c1ed803f23ea1e32030c037015600e402780210092440c02681a30136028c04686cf0f060b3c22e8113005e196c4d58a1b031a07f40448e58806f02ac01c804f00420124026809b014607bc04685a1032616fc0f9857b006e1cc4030865b0c0e018c9519103080a1aec867870d01c205544d5905f1ee6054c7fa4063a322092a030c04523f6092a022c70d01d6098c0a44039815600840f7808d0b42064c01c8e650b7e38dc03e4039814600842d085bd0026011401c809d00ce03542af958109821b5201cc0210b42064c022852b0e52117400985bd01560074051808d0d9a1b3c3c1800d10fe192406a86a90bde04643068039135651acabf403981163e1479b907d1fd6018401c40458156007400f80a30042023406f81930aaa138405b86cd0d9e3a6c3c1804508ba148409185ef130e1834304860b1356022c79b907d1f5e3fac031803984d200e205bc0ab032638dc03340ab88be039c0c980b70042033c271803103ea138405d80ab0346034403c40ab8632028c0c980670a4202ac0ef40b78042039c5f58319019e138c01880a3011a16840c980a9034a02dc03382fd01a3148405540b781f6171477380d1016e25dc734949911b1039e01080cf03ea1e0c071c0a3012e02344f440cf88be038c06781b3036200c2071c0210b42064c29587290e5e028c0f78097011a037c73285bf089600dc03e81a301c6039a077d06b208e04f483240e7832a39942d085bf0af6158407340eba116420c07e907281cf11742d08dd90db21b6c34f866f122a14e46c692f9115a38c450d8a6b12662772071c021011a07bc73285a10b7e028c225807d034606540c9845f0152151c29587290e5e1c5422e80df01c619546ec86ad0ab63a6c07c92f903a63632070c70d1356420a03ec07d00cd033e01085a1032614ac394845d08be028c04b808d0b7a004c06a85250896124c24a85ef006203bc3d481950346019c30686090c0e356c3c1802f1356022a051c0210272117c00980a3006206cc24a80e6814700842bb819309b605944d981a4811b07b4010408b81460512017c16917d230fa010c193004205740e8800b0116) (q (ReplayFast.packedGroup 6 0xf42468069004e03242e6400780de114c006801d002e004c003801100aa12b406c89431305004600e801100e5001e0068453003a01bc03e8041000e009400b8011012e00dc8db8ee700de01f4020805d288601540768759293248a414389fa803b0034229803700ba0074016845300ba00dc0068095003b443401d913307364a1c22584492b02000400e85db006a03ec0c68199020626ac1268257140d00d6ac0803b0002015c062818c805b0104003400d81a20134229805d00520094033800d0e1a26ac045401b808e21aa007c4a5036d000600084270242006c02f8f2c800300040168035008a00e400b848d00e600f402a800f0eb23f844be80f0808b3b44749860b10cd00e601a8039022a411201cc035005a00e4007c00f20d100e602e910d229a01541678a1b02d204940fe4035805a3c8c79d860b006a44342268eff00aa3bd402e82cf0566286a01ac60b1aee0004034848d00e6015422780e700ea1b3458c402d805a3cd407e8f2c805b041c08e9062804f01cc0168055089e177c2ed802709cd0086010900100be3c1a010c089024a3c1200fc0050db1006e827812120c50016008801f002200143aa860f0d9e006c0108013013a019c88695811f2647e427d912d003a1aa42608463006a2d4c5dc810d068d007e46480050eaa1b3c00d80210cde004c0388a6508c6483433d903516a6031c00f9213009604a49aa935c803f157c4d980eb092a056a002c6cf003e176c308806700e20014231401f80ba007a01ac67b0d3a19948b3401f8d96015c3678021003e01c453280ef007200d444380050346118c285811f042226aa01cc01f14ca0014464403580421b3c02b86cb003e2994012807100ae0084231811f006a484c282809703460a1401c4035808a00d402480972325011606f828527d1007e033910d2b023e4c8fc9087019e007c00e92131192118c08f8215006b24f41cf90ce804b017401280050067013c038847d015100be167802e800b009402e8005009201c43d34005800a017400884b917d229aa002c02500ba01c422980a900920144002805d00e2009422980a9009200cc01b91d3110e068c0d080df0a22016c01a8fbb1f4e3d2c0fb806b02620d840bf87cd0fa21c743ff80ad1eee4fa426482d71fae189c11b403580ba00a40d181a1004a01142298037110e474c002805b006a13cc503826f04aa400c802862f2471016e7c68f911f2a0954320403599fa2fe41c48cd8800b016c229808900ba01c401280a9009200dc8e98887034601140d080090022001401a8f8f1f2e02bc1b0825517a500d604484f1066600d47aa81e5201100d612a803480b7114c02e8071004a02a40248051801200440668a6a804b009405380370122026c0d1809701be00a403780a501560134008801300a2113c773890d215a346c1aa884909c62bf401880b901b204fc07a878d08210146008803d004b00440d180a701360354022809700520174535802501a201445f480f30d0e1c344d59051094241f2028c0d114d60044022808900a21c344d5905900b63e6a028c011001a1a1c0798050804b00440d18045014e00dc04882510342025c02e8025203e3e647d5904514e2276c525814b06c20d9480090491d12468400282d70d31016e53889db031a05343438a3c80a3022407e9055094a3d92026c029000d00960508097014e08144eb84990076004401280f3143207f40658e4103e1009605080a7006e292404b8011009a0b3c01290b2809b0a041088a3b009a0e140cd8a54809b40ac09e9028804b02e404b89d7002201841668a3b07ae0f8c52a83b314e5003601280070022003406b91330eb2008402a91b6801b013431780250cb600dc008800d0f8e4af414d8376801b004431780250cb6025c3d48037009a0174028821710ce117c0068031092a018c0d28dd700da016c292406d817e316405d406388be003403785230abe016e010805280a30a0c1bb823b007a03ccabf88b0809b18bc012865b01a21ea4003806f0132026c04880a1001a00c424a81a303420d54324870911ca455a012c037004a346c01b865523a6182430682492512523c32a805d033a02fc36683bf05ea27ea012c6090c1a092405a40078022028c06880070d9a009402d8087009a1bfc30584db00c601bc3178dfc809b016c043800701a2009430580a3008e018c06f84db00de0174008809711ce09b4385807b00a204140068551100a01541678a6b13e6286c036809f009a17240a789d280b7001c068802502ca0eec402402580de0114046819d02ce210c8f34007800e01140d18066800f009430a8007034201c448680d2800f009430a850309b6018c03781a50322061c2948085000e447402d80510366020c2af8459092e17bc37f802b044d02160128503034a064c14691d32962019602e8a06804b0eec043808d00de117c229890b00260094067401181fe068c085804503420344014805d0cde025c00886cf017e192404c847f06aa00dc51e8a5913b626ac03280c114e1013667183851a21004607f81a3021601142298010808b136c0754011806e117433780c701fe06840d180d101be00a4037801100fa02fc3fd86d90d76494435b84111a36539439a869d0dd20afc9e283550089004607f81a101a201bc00880850c1e266c38440118cde031c010845d01fe) (ReplayFast.packedGroup 4 0x27cc05b80dd14f9002600a89da800b00a452c4003860628aa000c007002200044648003221a01e4144804f0dba0e02001c011000201a400388c904a2017453b800d002e02ac8db8ddd091a01d4337867f0d261b3c063801305161fc402c893f12a607fc19384e9000600640d080050012405c81c9089071e3eca004c0fd20e240bc7d6900d22723e7a002c00b20f5000e18c816706a606841a140018022001c00680690012000c0008067070217942ed8635023e007c1c94001801223247d188c712fa0004029805d0d9a203416f8a2c800301740298005000229ac5f48125001d00460068007002200744648065004e3e8c31780250212196c01081250112183412a8ef8804f01744648067110e28a2012c0091f4618bc029865b000a1834017401d80ba003400388c9243600cc00e80ab29c2037c781805d002a30245578c07016e2c8200ec05d0066486c00388c902210046008805d0066001c464825b140d0046003805d119200447d1862f0cb6183445b8a068023232402e8067110e24d4503400d800e017400a800d0022005c02e80ed241a024c03a80f701010036003805d002a0034008c05d0d86118c46385db262e019c080804901c5003606f805d000e005c34980d901d201a40478013001a06c4018807100ee02743669228801b))) (q (ReplayFast.packedGroup 3 0x292c18181bd145a030c202829b238e0b3ca7c89ab240e28f419880b0801b4f841f88595078e236c3f188330ece1da4286949f0832281c525871505c605cc90391531459002e06f89f28007002c0018005001a165c7f280f9001e282c014807f0d760392007c5971fca03e402180230a8e519a006c0df0019000e06f8005000600364fb89e101660c0c4f240038006002e0238a7e800700140048a6b002a025453f85970fca1e843f187d7016602f400d87150006136428f817d13a2002c4d6400380062812005c7e50f421f8c26c800b09e61462005c3d3035215c43eb90a50d0606f424f8752801302ac53f80df0012) (q (ReplayFast.packedGroup 1 0x29da000c05d0006000432c80a70056019a001c0dd14fa281c00283c70006002453585710016003485287510cde1d3c37780150fae037401f93e113b6) (ReplayFast.packedGroup 0 0x800700ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38407 : (runProg 6 (evenMask 217) (s38407,get4 s38407 0) p38407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h99 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7589 u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4789 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6264 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3764,(R Z7830 u108 108),(R (R Z162 u8 8) u12 12)⟩,⟨Z1031,(R Z4903 u8 8),Z1031,Z1031⟩,⟨Z1860,(R (R Z5569 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u120 Z2764 120),(R (R Z6530 u64 64) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1203 24),Z5176,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2180,Z5737,Z2180,Z2180⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨(R Z537 u12 12),Z4519,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1411 u92 92),Z5284,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2361 109),Z6024,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3299 120),(R (R Z7127 u64 64) u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3582,(R (R Z7690 u92 92) u108 108),(R u65 Z21 65)⟩,⟨Z930,(R Z4813 u8 8),Z930,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6370 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3817,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1082 93),Z5074,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5605 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2802,(R (R Z6604 u104 104) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z346 103),Z4210,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2229 99),(R (R Z5787 u60 60) u124 124),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3023 u60 60),Z6842,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4602,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1485 93),Z5316,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6076 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3333,(R Z7276 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z7741 u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z971,(R Z4837 u8 8),Z971,Z971⟩,⟨Z1753,Z5479,Z1753,Z1753⟩,⟨Z2644,(R Z6406 u92 92),Z2644,Z2644⟩⟩,⟨⟨Z244,Z3856,Z244,Z244⟩,⟨Z1131,Z5100,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5652,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2829 103),(R Z6640 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4310,Z455,Z455⟩,⟨Z1332,(R (R Z5232 u60 60) u124 124),Z1332,Z1332⟩,⟨(R u45 Z2312 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6876,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4727 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z5338,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z6138 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,Z7495,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R Z7797 u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z997,(R Z4861 u8 8),Z997,Z997⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5531,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2693 49),(R Z6446 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z287,(R (R Z3963 u60 60) u124 124),Z287,Z287⟩,⟨(R u24 Z1155 24),Z5138,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),Z5701,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4414,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1368,(R (R Z5255 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2329,(R Z5986 u92 92),Z2329,Z2329⟩,⟨Z3208,(R Z6993 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4768 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1534 93),Z5373,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R Z6202 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7543 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z7607 u104 104),(R u1 Z7 1)⟩,⟨Z904,(R Z4797 u8 8),Z904,Z904⟩,⟨(R u93 Z1592 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),Z6276,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3771,Z7840,(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1039 u92 92),Z5060,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1880 45),Z5579,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2771 120),(R Z6542 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4047 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5182,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2185 u108 108),Z5742,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2993 u124 124),(R Z6811 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4533,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1418,(R (R Z5300 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2365 109),Z6034,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3313 u124 124),Z7165,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z934,(R Z4817 u8 8),Z934,Z934⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z6375 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1095,Z5081,Z1095,Z1095⟩,⟨Z1946,Z5610,Z1946,Z1946⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6612 u104 104),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4242 u60 60) u124 124),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1309,Z5209,Z1309,Z1309⟩,⟨(R u99 Z2235 99),(R (R Z5804 u60 60) u124 124),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3041,(R (R Z6856 u104 104) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4618,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5321,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6084,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,(R Z7312 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7746 u104 104),(R u65 Z62 65)⟩,⟨Z984,(R Z4842 u8 8),Z984,Z984⟩,⟨(R Z1759 u97 97),Z5497,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2652 u60 60),(R Z6418 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5658,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2867 120),(R (R Z6650 u64 64) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z476,Z4319,Z476,Z476⟩,⟨Z1350,Z5236,Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6948 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R Z4752 u8 8),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6150,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3417,(R (R Z7514 u92 92) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3730,(R Z7803 u104 104),(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),(R Z4869 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,(R (R Z5539 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R Z6502 u92 92) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R Z3987 u8 8),Z292,Z292⟩,⟨Z1186,Z5143,Z1186,Z1186⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R (R Z4459 u60 60) u124 124),Z502,Z502⟩,⟨Z1381,Z5259,Z1381,Z1381⟩,⟨(R u45 Z2333 45),(R Z5998 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),(R Z7010 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z817 80),(R Z4772 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1553,Z5380,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6212,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7547 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R Z7614 u108 108),(R u1 Z12 1)⟩,⟨Z920,(R Z4801 u8 8),Z920,Z920⟩,⟨Z1604,Z5421,Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R Z6292 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3794,(R Z7848 u64 64),(R u76 Z175 76)⟩,⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5591,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z6550,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4134,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1255 29),Z5192,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R Z5750 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2997,(R Z6829 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4546,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5305,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2385 45),Z6050,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7205,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3614,(R (R Z7712 u92 92) u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z958,(R Z4825 u8 8),Z958,Z958⟩,⟨Z1734,(R (R Z5461 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,Z5086,Z1105,Z1105⟩,⟨Z1968,(R (R Z5622 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u120 Z2818 120),(R Z6624 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨Z2253,(R (R Z5815 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3045,(R (R Z6862 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4671,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5326,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6094,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R Z7381 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7751 u108 108),(R u65 Z66 65)⟩,⟨Z989,(R Z4849 u8 8),Z989,Z989⟩,⟨(R Z1763 u97 97),(R (R Z5506 u60 60) u124 124),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u120 Z2661 120),Z6426,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨(R Z1145 u88 88),Z5126,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5666,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6656,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4331,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1355 u92 92),Z5241,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z5956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z6954,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4756 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5353,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),(R Z6166 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3428,(R (R Z7521 u64 64) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3738,(R Z7815 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1005,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1834,Z5544,Z1834,Z1834⟩,⟨Z2742,(R Z6510 u92 92),Z2742,Z2742⟩⟩,⟨⟨Z296,(R Z3994 u8 8),Z296,Z296⟩,⟨Z1193,(R (R Z5154 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨Z2952,Z6721,Z2952,Z2952⟩⟩,⟨⟨Z510,Z4467,Z510,Z510⟩,⟨Z1401,(R (R Z5265 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,Z7029,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z827 80),(R Z4777 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1557 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3491,(R Z7556 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7622 u64 64),(R u1 Z16 1)⟩,⟨Z924,(R Z4806 u8 8),Z924,Z924⟩,⟨(R (R Z1629 u16 16) u64 64),Z5432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6360 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z180,Z3800,Z180,Z180⟩,⟨Z1065,(R (R Z5070 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z342 103),Z4186,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z5197,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2210 u35 35),(R (R Z5771 u60 60) u124 124),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3016,(R Z6834 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z557,(R (R Z4578 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1475 29),Z5312,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z6062,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,(R Z7249 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7721 u92 92),(R u1 Z38 1)⟩,⟨Z967,(R Z4829 u8 8),Z967,Z967⟩,⟨Z1749,Z5466,Z1749,Z1749⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6388,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3850,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R (R Z5640 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2822 120),(R Z6632 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5225,Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z5846,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),(R (R Z6868 u64 64) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4699 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),Z5331,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6118,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3375,(R Z7490 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7760,(R u65 Z70 65)⟩,⟨Z993,(R (R (R Z4856 u8 8) u60 60) u124 124),Z993,Z993⟩,⟨(R u99 Z1799 99),Z5522,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 Z2673 120),Z6434,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨(R u24 Z1149 24),Z5132,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2084 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6668,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z492,Z4361,Z492,Z492⟩,⟨(R Z1359 u92 92),Z5246,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z5974,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,(R (R Z6984 u92 92) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z776,(R Z4763 u8 8),Z776,Z776⟩,⟨(R u93 Z1530 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z6190 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R (R Z7539 u104 104) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7820 u108 108),(R u65 Z128 65)⟩,⟨Z1009,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1009,Z1009⟩,⟨Z1838,Z5554,Z1838,Z1838⟩,⟨(R Z2757 u56 56),(R Z6518 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R Z4006 u8 8),Z300,Z300⟩,⟨(R Z1198 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z5732,Z2158,Z2158⟩,⟨(R Z2970 u60 60),Z6796,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z529,(R (R Z4503 u60 60) u124 124),Z529,Z529⟩,⟨(R Z1407 u92 92),Z5278,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2357 109),Z6014,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R Z7087 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4784 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6244,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R (R Z7580 u92 92) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z7591,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4790 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5410,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6268 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3765,(R (R Z7831 u64 64) u108 108),(R Z164 u8 8)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5057,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5572,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2768,(R (R Z6532 u64 64) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4041 u8 8),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u24 Z1206 24),Z5177,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨Z2990,(R Z6807 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z539 76),Z4527,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1412,(R (R Z5295 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2362 109),(R Z6026 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3304 120),(R Z7148 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3585,(R Z7691 u92 92),(R u65 Z22 65)⟩,⟨Z931,(R Z4814 u8 8),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6371 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3818,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1083 93),Z5075,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨Z2805,(R Z6606 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z347,Z4211,Z347,Z347⟩,⟨(R u93 Z1299 93),Z5206,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u99 Z2230 99),Z5797,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3024 u60 60),Z6843,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4609 u60 60) u124 124),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),Z5317,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6078,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7742 u104 104),(R u1 Z43 1)⟩,⟨Z979,(R Z4838 u8 8),Z979,Z979⟩,⟨Z1755,Z5480,Z1755,Z1755⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6408 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z247,Z3857,Z247,Z247⟩,⟨Z1138,Z5101,Z1138,Z1138⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5653,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2830 103),(R Z6644 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z4311,Z459,Z459⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u109 Z2313 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),Z4730,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),Z5339,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6140 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3390,Z7497,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R (R Z7798 u104 104) u108 108),(R u1 Z90 1)⟩,⟨Z998,(R (R (R Z4865 u8 8) u60 60) u124 124),Z998,Z998⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5535,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2708 113),(R Z6448 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,(R Z3982 u8 8),Z289,Z289⟩,⟨(R u24 Z1158 24),Z5139,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2122 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6681,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4425,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1369,Z5256,Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z5988 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,(R Z6994 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4769 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1535 93),Z5375,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R Z6204 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7544 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R Z7608 u104 104),(R u1 Z8 1)⟩,⟨Z906,(R Z4798 u8 8),Z906,Z906⟩,⟨(R u93 Z1593 93),Z5417,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z6280,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3773,(R Z7841 u64 64),(R u76 Z172 76)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5061,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1894 u39 39),Z5580,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2772 120),(R Z6544 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z5184 u60 60) u124 124),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2186 u108 108),(R (R Z5744 u60 60) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2994 u124 124),Z6812,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4542 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨Z2381,Z6036,Z2381,Z2381⟩,⟨Z3317,(R Z7169 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7706 u92 92) u104 104),(R u65 Z28 65)⟩,⟨Z936,(R Z4819 u8 8),Z936,Z936⟩,⟨Z1729,(R (R Z5451 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2602 113),(R Z6376 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R u24 Z1096 24),Z5082,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,(R (R Z5614 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u120 Z2815 120),(R Z6614 u104 104),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4243 u60 60) u124 124),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1310,Z5211,Z1310,Z1310⟩,⟨(R Z2238 u108 108),(R (R Z5808 u60 60) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3042,(R Z6857 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4619,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5322,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z6086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R Z7354 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R (R Z7747 u64 64) u104 104),(R u65 Z63 65)⟩,⟨Z985,(R (R (R Z4846 u8 8) u60 60) u124 124),Z985,Z985⟩,⟨(R Z1760 u97 97),(R (R Z5500 u60 60) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6420 u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R Z1142 u88 88),Z5116,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5660 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2868 120),(R (R Z6651 u64 64) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z477,Z4322,Z477,Z477⟩,⟨Z1351,Z5237,Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z5868,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6949,Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),(R Z4753 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),Z6152,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3422,(R (R Z7515 u92 92) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3732,(R Z7805 u104 104),(R u1 Z102 1)⟩,⟨(R u24 Z1002 24),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,(R Z3989 u8 8),Z293,Z293⟩,⟨Z1187,(R (R Z5145 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2140,(R (R Z5714 u60 60) u124 124),Z2140,Z2140⟩,⟨(R u113 Z2939 113),(R Z6688 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z503,Z4462,Z503,Z503⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨(R u45 Z2334 45),(R Z6000 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z7011 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4773 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1554 29),Z5381,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z7549 u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3555,(R Z7616 u108 108),(R u1 Z13 1)⟩,⟨Z921,(R Z4802 u8 8),Z921,Z921⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3795,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1050 29),Z5066,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5592,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2776 120),Z6552,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4146,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1260 29),Z5193,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2193,(R (R Z5751 u60 60) u124 124),Z2193,Z2193⟩,⟨(R Z2998 u124 124),(R (R Z6831 u92 92) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4547,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1468 29),Z5306,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6052,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3321,(R Z7207 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R Z7713 u92 92) u108 108),Z35⟩,⟨Z959,(R Z4826 u8 8),Z959,Z959⟩,⟨Z1735,Z5462,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6383,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3843,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1107 24),Z5087,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,(R (R Z5635 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6626 u64 64) u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4255,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R (R Z2265 u12 12) u60 60),Z5816,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3046 u124 124),(R Z6863 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4682 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5328,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6098 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,Z7386,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R (R Z7753 u64 64) u108 108),(R u65 Z67 65)⟩,⟨(R u24 Z990 24),(R Z4850 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5507 u60 60) u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u120 Z2666 120),Z6428,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1146,Z5127,Z1146,Z1146⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5669 u60 60) u124 124),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6658,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4334,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1356 u92 92),Z5242,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z5958,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,(R Z6958 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z749 u16 16),(R Z4757 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1510 29),Z5354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2500 49),Z6178,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3430,(R Z7523 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7816 u64 64) u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1006 24),(R Z4887 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1835,Z5545,Z1835,Z1835⟩,⟨Z2751,(R Z6512 u92 92),Z2751,Z2751⟩⟩,⟨⟨Z297,(R Z4001 u8 8),Z297,Z297⟩,⟨(R Z1195 u88 88),Z5156,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,(R (R Z5722 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2953,(R Z6724 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z512,Z4469,Z512,Z512⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨(R u45 Z2338 45),Z6008,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,(R Z7035 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z830,(R (R (R Z4781 u8 8) u60 60) u124 124),Z830,Z830⟩,⟨(R u29 Z1564 29),Z5388,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R Z6230 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7625,(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z4810 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨(R u80 Z1642 80),Z5433,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z181 76),Z3811,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1070 93),Z5071,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1927,Z5601,Z1927,Z1927⟩,⟨Z2780,(R Z6566 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z343,Z4190,Z343,Z343⟩,⟨(R u93 Z1286 93),Z5201,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u35 35),(R (R Z5776 u60 60) u124 124),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3018,(R (R Z6838 u64 64) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z564,(R (R Z4579 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1476 29),Z5313,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),(R Z6070 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,Z7254,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7722 u64 64) u92 92),(R u1 Z39 1)⟩,⟨Z968,(R Z4831 u8 8),Z968,Z968⟩,⟨Z1750,(R (R Z5470 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3852,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1120,Z5093,Z1120,Z1120⟩,⟨(R Z1974 u104 104),(R (R Z5644 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6634 u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4302 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,Z5226,Z1328,Z1328⟩,⟨(R u45 Z2302 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z6869,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4722 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),Z5334,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),(R Z6128 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7761,(R u65 Z71 65)⟩,⟨(R u24 Z994 24),(R Z4857 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u99 Z1800 99),Z5523,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2678 u124 124),Z6436,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨(R u24 Z1151 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2110 109),Z5691,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6672 u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z495,Z4366,Z495,Z495⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5976,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R (R Z6985 u92 92) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1531 93),Z5366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6192 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,(R Z7540 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3759,(R Z7821 u108 108),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1018,(R Z4896 u8 8),Z1018,Z1018⟩,⟨(R u99 Z1847 99),(R (R Z5556 u60 60) u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2758 u56 56),(R Z6520 u92 92),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z314,(R Z4015 u8 8),Z314,Z314⟩,⟨(R Z1199 u88 88),Z5163,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5733,Z2170,Z2170⟩,⟨Z2978,(R Z6798 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z530,Z4507,Z530,Z530⟩,⟨(R Z1408 u92 92),Z5280,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3292 120),(R Z7099 u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4785 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5401,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),(R Z6252 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3501,(R (R Z7581 u92 92) u108 108),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z7594,(R u1 Z5 1)⟩,⟨Z883,(R Z4792 u8 8),Z883,Z883⟩,⟨(R u93 Z1590 93),Z5411,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3767,(R (R Z7832 u64 64) u108 108),(R Z165 u12 12)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5058,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1871,(R (R Z5574 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2769,(R Z6538 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4042 u8 8),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u24 Z1212 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2183 u108 108),(R (R Z5740 u60 60) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2991,Z6808,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4529,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1414,Z5296,Z1414,Z1414⟩,⟨(R u109 Z2363 109),(R Z6028 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3305 120),(R Z7155 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3586,(R Z7692 u92 92),(R u65 Z24 65)⟩,⟨Z932,(R Z4815 u8 8),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6372 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z186,Z3820,Z186,Z186⟩,⟨(R u93 Z1088 93),Z5076,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,Z5607,Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6608 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z380,Z4218,Z380,Z380⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨(R u99 Z2232 99),(R (R Z5799 u60 60) u124 124),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3037,Z6845,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4610 u60 60) u124 124),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1487 93),Z5318,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6080,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,(R Z7291 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7743 u104 104),(R u1 Z44 1)⟩,⟨Z980,(R Z4839 u8 8),Z980,Z980⟩,⟨Z1756,(R (R Z5491 u60 60) u124 124),Z1756,Z1756⟩,⟨(R (R Z2650 u56 56) u60 60),Z6410,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1139,Z5104,Z1139,Z1139⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5654,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2831,(R Z6646 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z465,Z4314,Z465,Z465⟩,⟨Z1342,Z5234,Z1342,Z1342⟩,⟨(R u109 Z2314 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6883 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z714,Z4731,Z714,Z714⟩,⟨(R u29 Z1503 29),Z5341,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),Z6146,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R (R Z7800 u104 104) u108 108),(R u1 Z91 1)⟩,⟨Z999,(R Z4866 u8 8),Z999,Z999⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6494 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,(R Z3985 u8 8),Z290,Z290⟩,⟨Z1164,Z5141,Z1164,Z1164⟩,⟨(R u109 Z2128 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4441,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z5990,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z6995,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4770 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1536 93),Z5376,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R Z6208 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R (R Z7545 u64 64) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R Z7610 u104 104),(R u1 Z9 1)⟩,⟨Z907,(R Z4799 u8 8),Z907,Z907⟩,⟨(R u93 Z1594 93),Z5418,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z6284,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z3774,Z7844,Z173⟩,⟨(R (R Z1041 u88 88) u92 92),Z5062,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5584 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2773 120),Z6546,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4126,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z5190 u60 60) u124 124),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2187,Z5745,Z2187,Z2187⟩,⟨(R Z2995 u124 124),Z6815,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4543 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1434 u12 12),Z5302,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2382,Z6046,Z2382,Z2382⟩,⟨Z3318,Z7178,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7707 u92 92) u104 104),(R u65 Z29 65)⟩,⟨Z942,(R (R (R Z4823 u8 8) u60 60) u124 124),Z942,Z942⟩,⟨Z1730,Z5457,Z1730,Z1730⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1098 24),Z5083,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6616 u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4246,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1311,Z5213,Z1311,Z1311⟩,⟨Z2243,Z5809,Z2243,Z2243⟩,⟨Z3043,(R Z6858 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4662 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3353,(R Z7375 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z7748 u108 108),(R u65 Z64 65)⟩,⟨Z986,(R Z4847 u8 8),Z986,Z986⟩,⟨(R Z1761 u97 97),Z5501,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6422 u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1143 u88 88),Z5120,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z5661,Z2041,Z2041⟩,⟨(R u120 Z2871 120),(R (R Z6652 u64 64) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨Z1353,Z5238,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),(R Z6951 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4754 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),Z6154,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3424,(R Z7516 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7810 u104 104),(R u65 Z115 65)⟩,⟨Z1003,(R Z4874 u8 8),Z1003,Z1003⟩,⟨Z1832,Z5541,Z1832,Z1832⟩,⟨Z2731,(R (R Z6506 u92 92) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z294,(R Z3990 u8 8),Z294,Z294⟩,⟨Z1191,Z5146,Z1191,Z1191⟩,⟨Z2146,Z5715,Z2146,Z2146⟩,⟨Z2942,(R Z6708 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z504,Z4463,Z504,Z504⟩,⟨Z1383,Z5262,Z1383,Z1383⟩,⟨(R u45 Z2335 45),(R Z6002 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,(R Z7013 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4774 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1555 29),Z5383,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z7550 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3559,Z7620,(R u1 Z14 1)⟩,⟨Z922,(R Z4803 u8 8),Z922,Z922⟩,⟨(R u24 Z1611 24),Z5426,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3797,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u29 Z1051 29),Z5067,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5595 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,Z6554,Z2777,Z2777⟩⟩,⟨⟨Z340,(R (R Z4178 u60 60) u124 124),Z340,Z340⟩,⟨(R u29 Z1261 29),Z5194,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,Z5752,Z2199,Z2199⟩,⟨Z2999,(R (R Z6832 u92 92) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R u29 Z1471 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2394 45),(R Z6058 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,Z7217,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R (R Z7714 u92 92) u108 108),(R u1 Z36 1)⟩,⟨Z960,(R Z4827 u8 8),Z960,Z960⟩,⟨Z1736,Z5463,Z1736,Z1736⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6384,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3845,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1108 24),Z5090,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1971 u104 104),Z5636,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2820 120),(R (R Z6628 u64 64) u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4258,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,(R (R Z5219 u60 60) u124 124),Z1322,Z1322⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5840 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3047 u124 124),(R Z6864 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4683 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1495 93),Z5329,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6108,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,Z7390,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7754,(R u65 Z68 65)⟩,⟨Z991,(R Z4852 u8 8),Z991,Z991⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5518 u60 60) u124 124),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u120 Z2667 120),Z6430,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R Z1147 u88 88),Z5129,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5675,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6660,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4357 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1357 u92 92),(R (R Z5244 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),Z5962,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R Z6963 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z755 80),(R Z4758 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z5357,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3451,Z7525,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z7817 u64 64) u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1007 24),(R Z4888 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1836,(R (R Z5548 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2752,(R Z6514 u92 92),Z2752,Z2752⟩⟩,⟨⟨Z298,(R Z4002 u8 8),Z298,Z298⟩,⟨(R Z1196 u88 88),Z5158,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z5723,Z2156,Z2156⟩,⟨Z2965,Z6726,Z2965,Z2965⟩⟩,⟨⟨Z524,Z4474,Z524,Z524⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z6010,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,Z7082,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4782 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5389,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R Z6232 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7565 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7629 u64 64),(R u65 Z19 65)⟩,⟨Z927,(R Z4811 u8 8),Z927,Z927⟩,⟨(R u80 Z1648 80),Z5434,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,Z6364,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z182 76),Z3813,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1076 93),Z5072,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1928,Z5602,Z1928,Z1928⟩,⟨Z2785,(R Z6568 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z344 103),Z4194,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z5202,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R (R Z5780 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z3021 u60 60),(R Z6840 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4583,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1483 29),Z5314,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6072 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,(R Z7267 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7725 u92 92),(R u1 Z40 1)⟩,⟨Z969,(R (R (R Z4835 u8 8) u60 60) u124 124),Z969,Z969⟩,⟨Z1751,Z5474,Z1751,Z1751⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6398 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z5095,Z1127,Z1127⟩,⟨Z1975,(R (R Z5650 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u103 Z2827 103),(R Z6636 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4303 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨(R u45 Z2303 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z6871,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4723 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z5335,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2477 80),Z6130,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3385,(R Z7493 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z7762 u64 64),Z87⟩,⟨(R u24 Z995 24),(R Z4858 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5527,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2681,Z6440,Z2681,Z2681⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨(R u24 Z1152 24),Z5136,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2115 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6674,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4409 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1363,Z5251,Z1363,Z1363⟩,⟨(R u109 Z2326 109),Z5978,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,(R Z6987 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4766 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1532 93),Z5368,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6194,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7541 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3762,(R Z7824 u108 108),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1019,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1019,Z1019⟩,⟨(R u99 Z1848 99),Z5557,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2762 120),(R Z6524 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z317,(R (R (R Z4037 u8 8) u60 60) u124 124),Z317,Z317⟩,⟨Z1200,Z5164,Z1200,Z1200⟩,⟨Z2171,(R (R Z5735 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2979,(R Z6799 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z531,Z4510,Z531,Z531⟩,⟨(R Z1409 u92 92),(R (R Z5282 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2359 109),Z6018,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3294,(R Z7106 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4787 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z5402,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,(R Z7582 u92 92),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R Z7606 u104 104),(R u1 Z6 1)⟩,⟨Z894,(R (R (R Z4796 u8 8) u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1591 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6274,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3769,Z7835,(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1038 u88 88),Z5059,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5578 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,(R Z6540 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z329,(R Z4046 u8 8),Z329,Z329⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5181,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2184 u108 108),Z5741,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2992,(R Z6810 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z542 76),Z4531,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1415,Z5297,Z1415,Z1415⟩,⟨(R u109 Z2364 109),Z6030,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3310 120),(R (R Z7157 u64 64) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7696 u64 64) u92 92),(R u65 Z25 65)⟩,⟨Z933,(R Z4816 u8 8),Z933,Z933⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6374 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3822,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1091,Z5079,Z1091,Z1091⟩,⟨Z1943,Z5608,Z1943,Z1943⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6610 u104 104),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4234,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨(R u99 Z2233 99),Z5800,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3038,(R Z6847 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z618,Z4615,Z618,Z618⟩,⟨(R u93 Z1488 93),Z5320,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6082,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3341,Z7310,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7745 u104 104),(R u1 Z45 1)⟩,⟨Z983,(R Z4840 u8 8),Z983,Z983⟩,⟨Z1758,(R (R Z5496 u60 60) u124 124),Z1758,Z1758⟩,⟨(R Z2651 u56 56),Z6412,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨Z1140,(R (R Z5112 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5656,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2833 103),(R Z6648 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z466,Z4318,Z466,Z466⟩,⟨Z1343,Z5235,Z1343,Z1343⟩,⟨(R u109 Z2315 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6909 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z722,(R Z4751 u8 8),Z722,Z722⟩,⟨(R u29 Z1504 29),Z5342,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),Z6148,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3413,(R Z7500 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1000 24),(R Z4867 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1829,Z5537,Z1829,Z1829⟩,⟨(R u113 Z2714 113),(R Z6496 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R Z3986 u8 8),Z291,Z291⟩,⟨Z1174,Z5142,Z1174,Z1174⟩,⟨(R Z2133 u97 97),Z5707,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2933 113),Z6683,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4458 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1376,Z5258,Z1376,Z1376⟩,⟨(R u45 Z2332 45),Z5992,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),(R (R Z7009 u104 104) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4771 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1552,(R (R Z5379 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u113 Z2514 113),Z6210,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R Z7546 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R Z7612 u108 108),(R u1 Z11 1)⟩,⟨Z908,(R Z4800 u8 8),Z908,Z908⟩,⟨(R u93 Z1595 93),Z5420,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),Z6288,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z174,Z3793,Z7846,Z174⟩,⟨Z1042,Z5063,Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R (R Z5585 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),Z6548,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨Z1254,(R (R Z5191 u60 60) u124 124),Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z5746,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2996 u124 124),(R Z6817 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4545,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5304 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),Z6048,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,(R Z7180 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z7710 u92 92) u104 104),(R u65 Z31 65)⟩,⟨Z957,(R Z4824 u8 8),Z957,Z957⟩,⟨Z1733,Z5459,Z1733,Z1733⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6380,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1099 24),(R (R Z5085 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1967,Z5618,Z1967,Z1967⟩,⟨(R u120 Z2817 120),(R Z6620 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z406,Z4250,Z406,Z406⟩,⟨Z1316,Z5215,Z1316,Z1316⟩,⟨Z2247,(R (R Z5814 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3044,(R Z6860 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4663 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5325,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6092,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3355,(R Z7380 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z7749 u108 108),(R u65 Z65 65)⟩,⟨Z988,(R Z4848 u8 8),Z988,Z988⟩,⟨(R Z1762 u97 97),Z5502,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u120 Z2660 120),(R Z6424 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z275,Z3875,Z275,Z275⟩,⟨(R Z1144 u88 88),(R (R Z5124 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5662,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2877 120),Z6654,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4330,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1354 u92 92),Z5240,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z5954,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R Z6952 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4755 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5351,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6156,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,(R Z7517 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R Z7811 u64 64) u104 104),(R u65 Z117 65)⟩,⟨Z1004,(R Z4875 u8 8),Z1004,Z1004⟩,⟨Z1833,Z5542,Z1833,Z1833⟩,⟨Z2734,(R (R Z6508 u92 92) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z295,(R Z3991 u8 8),Z295,Z295⟩,⟨Z1192,Z5147,Z1192,Z1192⟩,⟨Z2150,Z5716,Z2150,Z2150⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z505,Z4466,Z505,Z505⟩,⟨Z1400,Z5263,Z1400,Z1400⟩,⟨(R u45 Z2336 45),(R Z6004 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3244,(R Z7017 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4775 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1556 29),Z5385,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6218,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7621,(R u1 Z15 1)⟩,⟨Z923,(R Z4804 u8 8),Z923,Z923⟩,⟨(R u24 Z1617 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2557 113),(R Z6358 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,Z3799,Z179,Z179⟩,⟨(R u29 Z1057 29),Z5068,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1917 109),Z5598,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4179 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1278,Z5195,Z1278,Z1278⟩,⟨Z2205,(R (R Z5758 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3011,(R Z6833 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z555,Z4551,Z555,Z555⟩,⟨(R u29 Z1472 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),(R Z6060 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3324,(R Z7219 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7716 u92 92) u108 108),(R u1 Z37 1)⟩,⟨Z962,(R Z4828 u8 8),Z962,Z962⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),Z5091,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1972 u104 104),Z5637,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6630 u108 108),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5224,Z1323,Z1323⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5844 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),(R Z6866 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4687,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z5330,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6114,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,(R Z7396 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,Z7756,(R u65 Z69 65)⟩,⟨Z992,(R Z4853 u8 8),Z992,Z992⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5521,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2670,Z6432,Z2670,Z2670⟩⟩,⟨⟨Z282,Z3880,Z282,Z282⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨Z2083,(R (R Z5677 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6664,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z491,(R (R Z4358 u60 60) u124 124),Z491,Z491⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z5966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,(R Z6982 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z758 80),(R Z4761 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z5358,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2504 49),Z6182,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3452,Z7527,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3756,(R Z7818 u108 108),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1008 24),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,Z5549,Z1837,Z1837⟩,⟨Z2754,(R Z6516 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z299,(R Z4003 u8 8),Z299,Z299⟩,⟨(R Z1197 u88 88),Z5160,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,Z5724,Z2157,Z2157⟩,⟨(R Z2968 u60 60),(R Z6741 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z525,(R (R Z4502 u60 60) u124 124),Z525,Z525⟩,⟨Z1406,(R (R Z5274 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6012,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z7085,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4783 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5397,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7578 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R Z7689 u92 92) u104 104),(R u65 Z20 65)⟩,⟨Z929,(R Z4812 u8 8),Z929,Z929⟩,⟨(R (R Z1654 u88 88) u92 92),Z5436,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2576 49),(R Z6369 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,⟨(R u93 Z1077 93),Z5073,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨Z2787,(R (R Z6602 u104 104) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z345 103),Z4206,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2215 u35 35),(R (R Z5786 u60 60) u124 124),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z3022 u60 60),(R Z6841 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4587,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),Z5315,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6074 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,(R Z7270 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7731 u64 64) u92 92),(R u1 Z41 1)⟩,⟨Z970,(R Z4836 u8 8),Z970,Z970⟩,⟨Z1752,(R (R Z5478 u60 60) u124 124),Z1752,Z1752⟩,⟨Z2628,(R Z6400 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5099 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,(R Z6638 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨(R u45 Z2306 45),Z5852,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6873 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,(R (R Z4726 u60 60) u124 124),Z696,Z696⟩,⟨Z1500,(R (R Z5337 u60 60) u124 124),Z1500,Z1500⟩,⟨(R (R Z2482 u104 104) u108 108),Z6132,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3386,(R Z7494 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7767 u64 64),Z88⟩,⟨(R u24 Z996 24),(R Z4859 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5529 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2682 49),Z6444,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3886,Z286,Z286⟩,⟨(R u24 Z1154 24),Z5137,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2116 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6676,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4410 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1364,Z5253,Z1364,Z1364⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3207,(R (R Z6991 u64 64) u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4767 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6196,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7542 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7825 u108 108),Z141⟩,⟨Z1025,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1025,Z1025⟩,⟨(R u99 Z1854 99),Z5567,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 Z2763 120),(R Z6528 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1202 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2179,Z5736,Z2179,Z2179⟩,⟨Z2982,Z6801,Z2982,Z2982⟩⟩,⟨⟨(R Z536 u12 12),Z4511,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1410 u92 92),Z5283,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3298 120),(R (R Z7121 u92 92) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4788 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6262 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R (R Z7587 u64 64) u92 92),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38407 ok38407)
