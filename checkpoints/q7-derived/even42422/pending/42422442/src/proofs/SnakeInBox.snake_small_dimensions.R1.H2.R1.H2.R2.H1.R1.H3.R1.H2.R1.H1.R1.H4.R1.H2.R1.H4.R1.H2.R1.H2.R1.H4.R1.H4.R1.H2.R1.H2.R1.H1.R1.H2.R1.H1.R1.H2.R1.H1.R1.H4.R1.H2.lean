import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s30850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 7305793448880598712356) (lf 57349)) (node (lf 57728185999399) (lf 85767141687320) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 900818886755680308) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 108860778528776) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 4899020807) (lf 3309929) (lf 1153049061244076102) (lf 4899020807)) (node (lf 16040452263) (lf 7084261378811794538524) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906183) (lf 1130504670667014152) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 17181016076) (lf 16040927463) (lf 16040927463))) (node (node (lf 149538950201356) (lf 774708756708950046) (lf 149538950201356) (lf 149538950201356)) (node (lf 93696104703966975552176150) (lf 7084333437505344225310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510223439) (lf 16845684774) (lf 6510223439) (lf 6510223439)) (node (lf 2105577) (lf 8560036929110215540756) (lf 2105577) (lf 2105577))) (node (node (lf 10478020865789331144716) (lf 98966985883700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 1130537660042870852) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 108863999754296) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3522881) (lf 8560118003799113007142) (lf 1335443)) (node (lf 12416524453) (lf 900812289282998296) (lf 12416524453) (lf 12416524453)) (node (lf 15369609413) (lf 8265060179407863906358) (lf 15369609413) (lf 15369609413)) (node (lf 106994141370981130044981282) (lf 7305658325498614562824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 8560262138234951729288) (lf 16845471756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 108861181181966) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 10603487262) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 864777995108745246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443400389) (lf 16846225512) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 108861718052886) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 963875879145463872) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 1130537660848177232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 8781587028970692018232) (lf 11074084997)) (node (lf 15772016811) (lf 1008901980485435416) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 100066497314840) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 900805692616146972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939107644646129676) (lf 1130511268139532302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944845393964) (lf 9002749776382260445198) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 118208171532435) (lf 1134999476013858856) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 123155906297886) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269451923604) (lf 891802896575283236) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1112522164304265398) (lf 8560036930209727168534) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88255274414891845003001860) (lf 112155421147171) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 140754334613612) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 129756868477016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 8707800059272789360708) (lf 2617434119)) (node (lf 15906218149) (lf 963880277192015896) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745221) (lf 14362001486) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 5301985295) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 123155772080156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117504253868195217548) (lf 1130522263658627092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 9076770939857856561166) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48932092846103) (lf 11543273516) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992488) (lf 100066832859176) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 1130511270958104632) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 127554355527716) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88859811120682653817520134) (lf 1135024764781297750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 918829986730311726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 7305550239107557474312) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 17181884534) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 7969885242734605287460) (lf 1106053)) (node (lf 57727112224777) (lf 10469212184) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 129751499767816) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 4899282953) (lf 3309933) (lf 8707908152260916215888) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 1130517864806744072) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 8560226075896518934540) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7895990176750040891422) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510223433) (lf 13153894427) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 8560172037099036901396) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 7084333445201925619756) (lf 1564851) (lf 1564851)) (node (lf 15101272279) (lf 1130522267014070342) (lf 15101272279) (lf 15101272279)) (node (lf 17248821441) (lf 129754720993336) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8560226090190170095654) (lf 872488965)) (node (lf 128105521160357) (lf 918828887084204056) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 9298167919530025418806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 5302231115) (lf 1130512367516958732) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 129751902421006) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537312389) (lf 783718705078321192) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 900806792127774750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482329) (lf 16375832692) (lf 16443482329) (lf 16443482329)) (node (lf 1135041812513980596) (lf 130851950936086) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999903581552459918) (lf 12886237248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 130855172161606) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 9076770962947600744504) (lf 13221601413)) (node (lf 59926403964965) (lf 864790088797028376) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 1135017065582280776) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 112161125400600) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 109961632350236) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724082829) (lf 1130533258372415502) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 7674674275065304383502) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 13087604776) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 8264916056523206393896) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 1130537657895387172) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 9076626829067826954262) (lf 7986913369) (lf 7986913369))) (node (node (lf 99517145063557) (lf 1008918479804039244) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1130538762775740532) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 17181638744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 8781623064364780814404) (lf 10134560903)) (node (lf 130303739076749) (lf 1135019264605519896) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 123159664394326) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 900827138327379996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 756691604051656734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898083468) (lf 10403102742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 1153003977911222292) (lf 1958125) (lf 1958125))) (node (node (lf 48932092846089) (lf 864786796906020910) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532881064) (lf 900812289685913640) (lf 105565532881064) (lf 105565532881064)) (node (lf 8191327264458147414166) (lf 1130531062167699512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 15033172003) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223011896) (lf 1008901980485697582) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 8560262117887677497380) (lf 1597573)) (node (lf 11342766245) (lf 918821190502694936) (lf 11342766245) (lf 11342766245)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 17180983304) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110512261111941) (lf 3482023) (lf 1153049062452035672) (lf 110512261111941)) (node (lf 12953444521) (lf 7527028272577902870556) (lf 12953444521) (lf 12953444521)) (node (lf 128106595131529) (lf 1130531058946473992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 8559955861018387841038) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 8560226080294565445652) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873428) (lf 100066497511478) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 7527082324569524437036) (lf 2056371) (lf 2056371)) (node (lf 123159866687688) (lf 1130537660177088582) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 17181376568) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1153029269094957112) (lf 1409392645)) (node (lf 15637749897) (lf 1135001672419213336) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 9076626821371245559816) (lf 1892547) (lf 1892547))) (node (node (lf 1946263563) (lf 112163272884259) (lf 1946263563) (lf 1946263563)) (node (lf 8929043885775664726162) (lf 9297969746852769595420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 1130533258238197772) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 17181032462) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 8265060166213724373022) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449493) (lf 16509788278) (lf 16443449493) (lf 16443449493)) (node (lf 7986798679) (lf 6789140491931134230550) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351843) (lf 109964249645128) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 9298077842039919706156) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 1130538760896692312) (lf 1826971) (lf 1826971)) (node (lf 3490065) (lf 118761215164496) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1153056756886061112) (lf 1105927)) (node (lf 11068532865973856059428) (lf 12080021528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 8560262102494514708488) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 123158389325848) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 9298077833243826683932) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510062301381) (lf 140754333843470) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 9076626824669780443150) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543145) (lf 95668786282536) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151174) (lf 1130512369261789222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 1153035863883120662) (lf 7986683961) (lf 7986683961))) (node (node (lf 8412526037914533249156) (lf 117653516173379) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 6789032397843495747592) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 17181769832) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 7969930297422576746566) (lf 11208351879)) (node (lf 61026049777679) (lf 639000) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 1130480481410842632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 108861046964236) (lf 7047274567) (lf 7047274567))) (node (node (lf 95668115988614) (lf 963856087935901724) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 61028197523471) (lf 1130511268676403222) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958097) (lf 108861583835156) (lf 1958097) (lf 1958097))) (node (node (lf 10330573028832560971784) (lf 1008901984982138926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516147) (lf 918826688195428392) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1130538758749208632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 114360350015526) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486285992611741450374) (lf 16912769148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 9298167915131978907694) (lf 141300197728441) (lf 141300197728441)) (node (lf 14967038111) (lf 6789077433839769534472) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1153049058962374692) (lf 1597575)) (node (lf 11342766217) (lf 774711497837576216) (lf 11342766217) (lf 11342766217)) (node (lf 125907840344261) (lf 7896107283534492270646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 8560027915313891016712) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812293645844612) (lf 3449251) (lf 1153056760107286632) (lf 900812293645844612)) (node (lf 1417385) (lf 7895981168451274506268) (lf 1417385) (lf 1417385)) (node (lf 128107668906121) (lf 1130538755527983112) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258185) (lf 90169483231246) (lf 7047258185) (lf 7047258185))) (node (node (lf 29139004497941) (lf 107212987547678) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 7527091324072197799966) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 14496235547) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 1153049057888632852) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551816850382935736334) (lf 13087719478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 1130522267685158992) (lf 1007709) (lf 1007709)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 8781541992974418231352) (lf 4630683653)) (node (lf 3154485291) (lf 900815587817930776) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520135) (lf 12885540928) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925283) (lf 7969876220142187741192) (lf 1925283) (lf 1925283))) (node (node (lf 3020136461) (lf 94568939094040) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 7527136358968959959068) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928551661581) (lf 140754333827084) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930162339885) (lf 7305649321597894688782) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47832447000599) (lf 918841537642201128) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 1134993975838097438) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854691524) (lf 2097275) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805189939383) (lf 8560027923010472411158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 1135001672419491884) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 1130537662458789992) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 134154378182736) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 9002902928456405270596) (lf 4764803079)) (node (lf 15906218155) (lf 12214255640) (lf 15906218155) (lf 15906218155)) (node (lf 57729259986953) (lf 13690847308) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1153049057083326472) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239499) (lf 1335320) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 10469621788) (lf 134702591025301) (lf 134702591025301)) (node (lf 121509793800333) (lf 1130494775867523092) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 7969930266636251168782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 94568939372588) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 98967321215016) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748119) (lf 1130534359494672422) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 107763145932836) (lf 7047159865) (lf 7047159865))) (node (node (lf 30239724199943) (lf 138546787237955) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 9298023799943902789678) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 78074452492296) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 135255903092846) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 1153035867104346182) (lf 13356032135)) (node (lf 11745452175) (lf 15033171992) (lf 11745452175) (lf 11745452175)) (node (lf 110514274869385) (lf 10402988040) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 10469531676) (lf 5435940873) (lf 5435940873)) (node (lf 65424633258023) (lf 7895981169550786134046) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750412365) (lf 1130537656955863062) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919761) (lf 135249863294996) (lf 17248919761) (lf 17248919761))) (node (node (lf 1302683) (lf 878307492533633076) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 963862685006020648) (lf 417835) (lf 417835)) (node (lf 53332287348761) (lf 1130522266879852612) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 134151559610406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174565) (lf 774704900767711256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 8264961099116549947444) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 90169080578056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 8781478931584518651940) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 7969876235535350530084) (lf 155653)) (node (lf 57727112241161) (lf 963856087935844376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 8265042163909842763828) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 114358336749576) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1677795333) (lf 3342697) (lf 1153056757825585222) (lf 1677795333)) (node (lf 12819226767) (lf 7526983236581629083676) (lf 12819226767) (lf 12819226767)) (node (lf 119310502125705) (lf 1130511267736879112) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 7674593209172499939340) (lf 16577798375) (lf 16577798375))) (node (node (lf 149538950201352) (lf 783715955963707422) (lf 149538950201352) (lf 149538950201352)) (node (lf 93696104730989123407757334) (lf 7379481342685233922078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750395977) (lf 12348489755) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 8560117993903508357140) (lf 1908945) (lf 1908945))) (node (node (lf 10478164980977407000588) (lf 963869287243235380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 9298167911833444024360) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 1130538759554515012) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050849) (lf 114361557975096) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153022670817132582) (lf 1597587)) (node (lf 11342749833) (lf 1008898681950502936) (lf 11342749833) (lf 11342749833)) (node (lf 13758931077) (lf 112162400469046) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 7895990175650529263644) (lf 3691421747) (lf 3691421747)) (node (lf 8560262142083443769480) (lf 1130494775330652172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 114358739402766) (lf 15638012073) (lf 15638012073))) (node (node (lf 10537312403) (lf 10940039198) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8265006123018195828766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161584277) (lf 15838961772) (lf 14161584277) (lf 14161584277)) (node (lf 139104664461493) (lf 114359276273686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 855771350710796430) (lf 1008911880586788928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130538760359821392) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 9076734934150581715000) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1135002771930857496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 918844280381472840) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 105564055535640) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 7896107269240841109532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939109294114897932) (lf 1130512367651176462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944442740780) (lf 9076536752677232869390) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 118209782145171) (lf 1135014319756378152) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 138549069316126) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269854576788) (lf 1130512369127571492) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 135805122822326) (lf 7305739397988488773654) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88255274414894044026257412) (lf 112163272900684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1130537662861443182) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 130856380121176) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 9076734940747651481668) (lf 4764917767)) (node (lf 12684992653) (lf 13422362648) (lf 12684992653) (lf 12684992653)) (node (lf 48933166948361) (lf 15033172046) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 6789041407241773760524) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 774708756574732316) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 138548935098396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707800064226900869260) (lf 1130531059751780372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 9076842997451894620174) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 13087637548) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897460) (lf 8265006128515753967656) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415255) (lf 1130512370469748792) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 14362632278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 7969633025762309292040) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 6789149506826970382372) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 8560181053094384680996) (lf 1138821)) (node (lf 57728185999369) (lf 756691601501437976) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 12080234548) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 130851011411976) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 40134926082057) (lf 3162479) (lf 1153049061915164752) (lf 40134926082057)) (node (lf 11745468585) (lf 9297870667660967264284) (lf 11745468585) (lf 11745468585)) (node (lf 114912455598217) (lf 972862740790706184) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 8707800028486463782924) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 819741998096760862) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8264925058224903012382) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 13154607172) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 9002893894868871446548) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 7895990184446622285868) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 1130531063107223622) (lf 14564384969) (lf 14564384969)) (node (lf 141304157438144) (lf 130854232637496) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1153035864956862502) (lf 1409359877)) (node (lf 128104447385737) (lf 94563234840600) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435608825863) (lf 123157516910646) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 7305739390291907379208) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 7527082315773431414812) (lf 16308936883) (lf 16308936883)) (node (lf 15772262603) (lf 972862741059141644) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147990677) (lf 810740302842593320) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832836757) (lf 16846323828) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 918828887218683948) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 1130533263338471512) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 134153707094086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 1153040264211398712) (lf 11074183301)) (node (lf 59927477723173) (lf 900818886352863256) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 13422411848) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 112163272884248) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 918820091125661724) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871749) (lf 1130534357884059662) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 7969822180245194080270) (lf 15906676941) (lf 15906676941))) (node (node (lf 819742003734659206) (lf 783720904101576748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 94569274638376) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 1130538757407031332) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 1153022669743390742) (lf 7986913337) (lf 7986913337))) (node (node (lf 6641602578041397330052) (lf 13690830915) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 819750794927980590) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 140754334679156) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 129757942218856) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1153040265016705092) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 13690830872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 138552827412566) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 918823944650850332) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 8264898036627138740254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 61028331806791) (lf 16845553686) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958121) (lf 90169885884436) (lf 1958121) (lf 1958121))) (node (node (lf 10330428896601853558792) (lf 918829992434565166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516157) (lf 8265042157312772997160) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 1130533261190987832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 15033720928) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575609) (lf 1135002771931119662) (lf 12953575609) (lf 12953575609)) (node (lf 6375989279) (lf 1153002877594271752) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8707836070477622345764) (lf 1138823)) (node (lf 101716168335525) (lf 86866653331480) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9445746397716005191888) (lf 6125057697579801018376) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92368171745412) (lf 3252619) (lf 1153055659521900632) (lf 92368171745412)) (node (lf 1433769) (lf 8264898035527627112476) (lf 1433769) (lf 1433769)) (node (lf 128107668971721) (lf 1130533257969762312) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 82472901722126) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 918823944785068062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7896017198347805163550) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734856) (lf 16845946950) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 1153035863748902932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873420) (lf 1008906383028650038) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 7896017206044386557996) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 1130538759688732742) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7674737348549831868472) (lf 2483134469)) (node (lf 128105521160329) (lf 11543085080) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821735768159698950) (lf 109964048269376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 1153022668803866632) (lf 1892515) (lf 1892515))) (node (node (lf 5167489035) (lf 89620666875928) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 59928820162629) (lf 1130534357749841932) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 6125057700878335901710) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650343447) (lf 900812295390167080) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443482309) (lf 16846340214) (lf 16443482309) (lf 16443482309)) (node (lf 7986798647) (lf 7231862349700968775702) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368227) (lf 963880282359513160) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 112161729380396) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 140754334449752) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 127557308317776) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 7674737355146901635140) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 864791188308672536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 138551887888456) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9076770936559321677832) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 138549404860440) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859493557) (lf 112160655638556) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306155323589) (lf 9932333076) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 7969876223440722624526) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386419851398) (lf 900827139401121836) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543129) (lf 6715425583125804515368) (lf 4362543129) (lf 4362543129)) (node (lf 103366625961301253300994070) (lf 1130522264866586662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 1153049058022850582) (lf 7852597337) (lf 7852597337))) (node (node (lf 8412526040113556504708) (lf 117660831105102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 7527136368864564609070) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 7969624018563054534664) (lf 1810637) (lf 1810637)) (node (lf 3359007) (lf 130857722298476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1135024762163740696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 1130481580922486792) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 114358605185036) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 963856087936163868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 100948774286038799349235726) (lf 1130512368188047382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248919785) (lf 114359142055956) (lf 17248919785) (lf 17248919785))) (node (node (lf 237595) (lf 11678277678) (lf 237595) (lf 237595)) (node (lf 516139) (lf 8265060171711282511912) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 140754334187576) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 118758396592166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322021408760414342) (lf 16912449603) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559293) (lf 123156980039726) (lf 17248559293) (lf 17248559293)) (node (lf 123160269340830) (lf 7305586267904576503816) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457321) (lf 7969822192339821985828) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 7305739406784581795878) (lf 1204363)) (node (lf 15637749927) (lf 810740295393411096) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 8265042165009354391606) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909264) (lf 9002749773083725561864) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 109962438189190) (lf 3539321) (lf 1153056760912593012) (lf 109962438189190)) (node (lf 1581229) (lf 8264916049926136627228) (lf 1581229) (lf 1581229)) (node (lf 8560262142083443769540) (lf 140754333794312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 91268994875406) (lf 7047028777) (lf 7047028777))) (node (node (lf 83417800140907063963435012) (lf 963859941058854942) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 8264961087021922041886) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 90170020102166) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960965571011592206) (lf 918839888039215168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 100067101294636) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 1044949473161969744) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 134153572876356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 9076689898154307928120) (lf 4630814725)) (node (lf 7181017131) (lf 918829986595848216) (lf 7181017131) (lf 7181017131)) (node (lf 1035945575462789314) (lf 117660629778496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 98966985670680) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344237589254090412032012) (lf 10403037198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 7969732108252646506510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 92369916117032) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 10603839518) (lf 4362543159) (lf 4362543159)) (node (lf 990910679371776148) (lf 2097403) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 135805928259798) (lf 9076536757075279380502) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29140078370853) (lf 13423108168) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 11543363628) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 1130538761970434152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 135253889826896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1153030369411907652) (lf 1543626759)) (node (lf 95119232770189) (lf 918839882200645656) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 117661435084876) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 1153052355618258952) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239495) (lf 548888) (lf 3154239495) (lf 3154239495)) (node (lf 134702859460773) (lf 8265105201110486532124) (lf 134702859460773) (lf 134702859460773)) (node (lf 130305886822541) (lf 1130504671472320532) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 1008900885470511148) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719529) (lf 7084369471799921393704) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881991) (lf 1130537658029604902) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825560) (lf 108862657576996) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 88858040197222780681601030) (lf 1335374) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864796144030826654) (lf 105564793733166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 6051171642093026263048) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 17181818990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3342691) (lf 8560262136579375169606) (lf 1122313)) (node (lf 16040452267) (lf 16912449560) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013063) (lf 16845438984) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 130851279847436) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435924489) (lf 13087506460) (lf 5435924489) (lf 5435924489)) (node (lf 65425170161703) (lf 8264916051025648255006) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436465229) (lf 1130538756467507222) (lf 5436465229) (lf 5436465229)) (node (lf 2105581) (lf 17181081620) (lf 2105581) (lf 2105581))) (node (node (lf 1269907) (lf 900818892459933748) (lf 1269907) (lf 1269907)) (node (lf 1007667) (lf 1008898681950814248) (lf 1007667) (lf 1007667)) (node (lf 5973401673) (lf 1130531062973005892) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131196) (lf 135251071254566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 783712100156669976) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 100067638165556) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 9002839860469435924516) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286739) (lf 3506479) (lf 8560172045895129923620) (lf 286739)) (node (lf 31338833158153) (lf 1008892084880637976) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 109963242962996) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 118756383326216) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2751668233) (lf 3195245) (lf 8560262142076933308496) (lf 2751668233)) (node (lf 16040583343) (lf 711654508266242076) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7674674273965792755724) (lf 15638257863) (lf 15638257863))) (node (node (lf 149538950184968) (lf 810737553727979550) (lf 149538950184968) (lf 149538950184968)) (node (lf 101717107957927) (lf 7527055295275178770462) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448841) (lf 12349038648) (lf 5436448841) (lf 5436448841)) (node (lf 2105553) (lf 1153022669609173012) (lf 2105553) (lf 2105553))) (node (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 123156577386536) (lf 1548443) (lf 1548443)) (node (lf 6510288921) (lf 140754334285892) (lf 6510288921) (lf 6510288921)) (node (lf 17249050817) (lf 118759604551736) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7969876236634862157862) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 11274616856) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 1008906378532208694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 7969741112153366380552) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 8264925057125391384604) (lf 7717953587) (lf 7717953587)) (node (lf 8560262142083443753096) (lf 1130504670935449612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 118756785979406) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 9298023791147809767454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443400341) (lf 16846258284) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 118757322850326) (lf 16980549813) (lf 16980549813))) (node (node (lf 999886538786652302) (lf 1135014321366990912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 7896107278036934131756) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 140754334384208) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 1153035866164822072) (lf 10000375941)) (node (lf 1417261) (lf 11677319192) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 112163608428616) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1153030365385375752) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 107215269134360) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 8265042150715703230492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724082885) (lf 1130517865209397262) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484331) (lf 8560036925811680657422) (lf 16980484331) (lf 16980484331))) (node (node (lf 100615985488007) (lf 11275624488) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 7379472340983537303592) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 1130533259848810532) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 7969822184643240591382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413531813) (lf 963882483530252364) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 138550008840236) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1130538762373087342) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 134154915053656) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 1153035866970128452) (lf 4765048839)) (node (lf 15906218125) (lf 112155421147160) (lf 15906218125) (lf 15906218125)) (node (lf 57729259970569) (lf 16912449614) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 6420223629252828135454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898132620) (lf 1130537656821645332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 82473304375316) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 810743601377476654) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857256) (lf 105564391079976) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804116066455) (lf 1130517868027969592) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 130852890460196) (lf 1024123) (lf 1024123))) (node (node (lf 100617059377319) (lf 14362001475) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 112161863598126) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 8559928836122088685576) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 7231871364596804927524) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 9002902910864219226148) (lf 1204357)) (node (lf 10920940896786378440712) (lf 774706000279355416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940561512800755778) (lf 117659824472116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345474265) (lf 134149546344456) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 1153055658985029712) (lf 79791760605869319544422404)) (node (lf 12953444525) (lf 86871887822876) (lf 12953444525) (lf 12953444525)) (node (lf 128107668906181) (lf 1130522262853320712) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 81373390077966) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9297942726354516951070) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 13154345028) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515))) (node (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 8264925065921484406828) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 1130533262130511942) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 134152767569976) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8560262118987189125158) (lf 2483101701)) (node (lf 12416524425) (lf 963864884028997656) (lf 12416524425) (lf 12416524425)) (node (lf 98530627489893313900199942) (lf 138550679928886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 7674674271766769500168) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 810733700068573212) (lf 12282388627) (lf 12282388627)) (node (lf 13758980235) (lf 1130522263121756172) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 134149948997646) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925125) (lf 878300894658461736) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 918821190637289502) (lf 1515577) (lf 1515577)) (node (lf 16443449541) (lf 16509747227) (lf 16443449541) (lf 16443449541)) (node (lf 7986896983) (lf 17181098006) (lf 7986896983) (lf 7986896983))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 7896125292435443646508) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1130534362850115672) (lf 1827019) (lf 1827019)) (node (lf 3440913) (lf 135253218738246) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 1153049060304551992) (lf 13221666949)) (node (lf 59926403915789) (lf 98961281417240) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 9076734907762302648328) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 10939383832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 7896125283639350624284) (lf 134702322573477) (lf 134702322573477)) (node (lf 112713566560397) (lf 1130537656418992142) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8560117990604973473806) (lf 15906676909) (lf 15906676909))) (node (node (lf 963857191810515078) (lf 810742501865848876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639449) (lf 783718699374067752) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 1130504672680280102) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815065) (lf 9002893895968383074326) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526040113757855906) (lf 13691805772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 134155988795496) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1153049061109858372) (lf 13355786375)) (node (lf 1433647) (lf 117653516173336) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 138553498501216) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 101164465455116) (lf 7449944167) (lf 7449944167))) (node (node (lf 95667109314694) (lf 918820090991370268) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 44535523106831) (lf 1130494776001740822) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936145) (lf 101165002326036) (lf 17248936145) (lf 17248936145))) (node (node (lf 10330573028832560988180) (lf 95668451000366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 9298059825442386935848) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 1130534360702631992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 15033172035) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559295) (lf 11677581358) (lf 17248559295) (lf 17248559295)) (node (lf 15101321431) (lf 82472499068936) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 1153012775078117412) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9076770951952484466724) (lf 1204359)) (node (lf 92919941079177) (lf 1134993975837704216) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 8265006136212335362102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 6789140484234552836104) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 109960357789828) (lf 3309943) (lf 1153056759033544792) (lf 109960357789828)) (node (lf 1581231) (lf 92369446043676) (lf 1581231) (lf 1581231)) (node (lf 119311039013001) (lf 1130534357481406472) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 6051207674188580175886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 918821190502998046) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8264952079822667284510) (lf 135802102669463) (lf 135802102669463)) (node (lf 12470512451469747699730) (lf 13959913552) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 8560262109091584475156) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 12215148598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 140754334302278) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 114362363281476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 7969885253729721565240) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 819750793317302296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 112163071557696) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 107212852920344) (lf 24740957888523) (lf 24740957888523)) (node (lf 29140480991253) (lf 8264961085922410414108) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 6789140487533087719438) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47830836387863) (lf 900827139132686376) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 963857187447881758) (lf 3825655861) (lf 3825655861)) (node (lf 14832672917) (lf 2097179) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 7305649325995941199894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 963864884029276204) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130533264412213352) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 129756331606096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 7969885260326791331908) (lf 1543577607)) (node (lf 11611234469) (lf 1008906378532012056) (lf 11611234469) (lf 11611234469)) (node (lf 57730333745223) (lf 963882476215320652) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1153040260990173192) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707908) (lf 138551552344088) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 963856087936253980) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724033677) (lf 16845537300) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1153029266276384782) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825541145) (lf 7084360464600666636328) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 1130531060959739942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 91270471270436) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368103) (lf 123156241842254) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 864786791201767470) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 8559919828922833928200) (lf 2072797) (lf 2072797)) (node (lf 3408159) (lf 135255768875116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8707800060372300988486) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 14362001432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125765) (lf 1130484879457419272) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 118756651761676) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739465) (lf 1008895937198424092) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508503) (lf 7527046288075924013086) (lf 65424767508503) (lf 65424767508503)) (node (lf 100949364644900102929465358) (lf 1130531059885998102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906709713) (lf 118757188632596) (lf 15906709713) (lf 15906709713))) (node (node (lf 253979) (lf 819754099167117364) (lf 253979) (lf 253979)) (node (lf 516123) (lf 9298077839840896450600) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 127554489745446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559289) (lf 138550143057966) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 7969669054559328321544) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8560118002699601379364) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 7674674288259443916838) (lf 1335435)) (node (lf 101716168335497) (lf 819747494782369816) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369576645) (lf 109963377180726) (lf 15369576645) (lf 15369576645)) (node (lf 1153045214430691536) (lf 1153011673687425032) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 109962438189188) (lf 3187075) (lf 109962438189188) (lf 109962438189188)) (node (lf 1581225) (lf 9297933718055750565916) (lf 1581225) (lf 1581225)) (node (lf 7969930299079227113608) (lf 1130484879725854732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 101164599672846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836929063844724740) (lf 1008895937332641822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322663) (lf 100066161770526) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564352197) (lf 14496522328) (lf 14564352197) (lf 14564352197)) (node (lf 139104664576181) (lf 91269531746326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1130531063778312272) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 135253084520516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1153030368606601272) (lf 9463472261)) (node (lf 11745468587) (lf 95662746484760) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 9298167925027583557696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 98960543219736) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827885064449117683724) (lf 16845488142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590604) (lf 8560027918612425900046) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84023517546404981246148614) (lf 1008898686447255592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 117658348077086) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269854691476) (lf 1130494776941264932) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805928259766) (lf 6789149499130388987926) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 55528894341157) (lf 13422362691) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 8265105209906579554348) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 140754334580840) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 17181573200) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 7969930296323065118788) (lf 2617368583)) (node (lf 12684992677) (lf 1008911876090232856) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 123158993305676) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1153055654153191432) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154370575) (lf 1597464) (lf 3154370575) (lf 3154370575)) (node (lf 134702859460757) (lf 117658213859356) (lf 134702859460757) (lf 134702859460757)) (node (lf 130306960629901) (lf 1130511268542185492) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318350) (lf 8560262105793049591822) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 31337759301641) (lf 11543085091) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703145) (lf 7379517376979811090472) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881943) (lf 1130538757541249062) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 114360215797796) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88859811120685952419553314) (lf 639043) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 900815588220796974) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 6124958618387998687240) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 135256305746036) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677795335) (lf 3178857) (lf 8781623065464292442182) (lf 1677795335)) (node (lf 12819226791) (lf 6346391615862070296604) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035271) (lf 1130493675550572552) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 134149814779916) (lf 7986798631) (lf 7986798631))) (node (node (lf 149534520999944) (lf 756694358199435294) (lf 149534520999944) (lf 149534520999944)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750412361) (lf 11007123492) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941713) (lf 7305649324896429572116) (lf 1941713) (lf 1941713))) (node (node (lf 1269899) (lf 918833290969448500) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 11274928168) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106505241) (lf 1130533261996294212) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 17181229094) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 819740897712504856) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 101164197019656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506477) (lf 9076626836764408348708) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 9076680879959936892964) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1134992876326060056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 127552476479496) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 4899151881) (lf 3244397) (lf 1153040265822011472) (lf 4899151881)) (node (lf 16040452239) (lf 7895918118056491204636) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013061) (lf 936833943771676680) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 9002893890470824935436) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 810734798842003486) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 783713201815928862) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 16845832248) (lf 6510223437) (lf 6510223437)) (node (lf 1153052362330144976) (lf 7305793440084505690132) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056381) (lf 138549740404776) (lf 2056381) (lf 2056381)) (node (lf 5973286937) (lf 1130517868967493702) (lf 5973286937) (lf 5973286937)) (node (lf 141304224555201) (lf 127555697705016) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8560181054193896308774) (lf 1089541)) (node (lf 101716168319113) (lf 783720896249823256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 12214452278) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 774711505823563816) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836805) (lf 16846274670) (lf 14832836805) (lf 14832836805)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 12885426211) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 8265042159511796252716) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1044953871208480856) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 8560262128882793775160) (lf 11074117765)) (node (lf 24741897609229) (lf 819754091852234776) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 963880277192065096) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 7969930263337716285448) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 109964249595928) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593222676) (lf 9298059818845317169180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323595) (lf 1130531059349127182) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 7305739393590442262542) (lf 15906726093) (lf 15906726093))) (node (node (lf 118208171532423) (lf 11274838056) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 7527046293573482151976) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 1130534359360454692) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 8560117995003019984918) (lf 7986913385) (lf 7986913385))) (node (node (lf 95119098552453) (lf 1008918477656555596) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 140754334629998) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 135254426697816) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 8560262135479863541828) (lf 9597689991)) (node (lf 103915460010125) (lf 963882476215304216) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 9298167937122211463254) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 7231790286609372577804) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 819744752848519196) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7084306415907579953182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854107422429315212) (lf 1130538756333289492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 8559964871516177481748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48932092846101) (lf 819750800632234030) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897448) (lf 7527172394363048755240) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002144061571270) (lf 1130522266074546232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 134151425392676) (lf 2072827) (lf 2072827))) (node (node (lf 100616656707719) (lf 14362894422) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028280) (lf 963865983540903982) (lf 175926223028280) (lf 175926223028280)) (node (lf 6376054863) (lf 1152999579059339272) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 7305658340891777351716) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9076689887159191650340) (lf 1335429)) (node (lf 10920940896786378424328) (lf 783713199668314136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 11953832472922519257092) (lf 9298167918430513791028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345474257) (lf 135249057988616) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110512261111943) (lf 3342703) (lf 1153056758496673872) (lf 110512261111943)) (node (lf 1433773) (lf 6346436651858344083484) (lf 1433773) (lf 1433773)) (node (lf 119310502109321) (lf 1044920334828765192) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 6051198666989325418510) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 864777994370547742) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 95668115193886) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 16845930564) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1153030366190682132) (lf 16577880275) (lf 16577880275))) (node (node (lf 990878240020267148) (lf 864791194952532022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 15101272265) (lf 1130534361642156102) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 135252279214136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 1153049059096592422) (lf 4630585349)) (node (lf 15637881001) (lf 1008900880973791256) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 900825483825446976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 1053954476615417994) (lf 1130531059214909452) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 135249460641806) (lf 16040943787) (lf 16040943787))) (node (node (lf 810733704834072708) (lf 819747502097350696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 7896125284738862252062) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564237461) (lf 16510050422) (lf 14564237461) (lf 14564237461)) (node (lf 7986896951) (lf 6125057705276382412822) (lf 7986896951) (lf 7986896951))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1130537661385048152) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 17181491270) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1153055657374416952) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 1008905279020367896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852103) (lf 117661166649416) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 13086867480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 8265060165114212745244) (lf 134702322573461) (lf 134702322573461)) (node (lf 130305886871693) (lf 1130538755930636302) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 8781478919489890746382) (lf 16980484301) (lf 16980484301))) (node (node (lf 963870386419851410) (lf 819749701120606252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953443865) (lf 8264925063722461151272) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 7969930271034297679894) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412490009117514285188) (lf 117653516173347) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 76974940848136) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 135255500439656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 1153052359644790852) (lf 10134610055)) (node (lf 25841409253391) (lf 138546787237912) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 137997836312584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079))) (node (node (lf 95668115988618) (lf 89620667285532) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796967) (lf 92369580261406) (lf 31339772796967) (lf 31339772796967)) (node (lf 61028331806735) (lf 1130504671606538262) (lf 61028331806735) (lf 61028331806735)) (node (lf 2105583) (lf 107762072190996) (lf 2105583) (lf 2105583))) (node (node (lf 10330573028832560988168) (lf 107214061289518) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1007677) (lf 109962437656616) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 1130537659237564472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 108862791794726) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8486322024707362447522) (lf 15033983072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 117659421818926) (lf 12953559225) (lf 12953559225)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 9076843009546522525732) (lf 1335431)) (node (lf 12416524455) (lf 10603446296) (lf 12416524455) (lf 12416524455)) (node (lf 13758963909) (lf 105565330604086) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214564942040) (lf 7969732104954111623176) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900812293645844612) (lf 3424633) (lf 1153055660595642472) (lf 900812293645844612)) (node (lf 12953428137) (lf 7084324429206577840156) (lf 12953428137) (lf 12953428137)) (node (lf 128107132035209) (lf 1130537656016338952) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7969669057857863204878) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496403) (lf 89620801503262) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 98966650126366) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761491) (lf 16846028880) (lf 1761491) (lf 1761491)) (node (lf 8389566579) (lf 9003056024455457079316) (lf 8389566579) (lf 8389566579))) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 98967589650476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 972891879123910736) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 118760409858116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 8560181064089500958776) (lf 2483200005)) (node (lf 1400875) (lf 864786790262095896) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 1008911876090347584) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315))) (node (node (lf 1946263557) (lf 89620801110040) (lf 1946263557) (lf 1946263557)) (node (lf 64324987412517) (lf 100066027552796) (lf 64324987412517) (lf 64324987412517)) (node (lf 59928820162573) (lf 1130538755796418572) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 7231862345302922264590) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830433718279) (lf 918826693899681832) (lf 47830433718279) (lf 47830433718279)) (node (lf 35737953558569) (lf 1008893184392675358) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443285653) (lf 2097307) (lf 16443285653) (lf 16443285653)) (node (lf 13798700558169410289718) (lf 7969732112650693017622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 1135017068199903304) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 1008900880974069804) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1130534363923857512) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 130855843250256) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 8560181070686570725444) (lf 2617319431)) (node (lf 11611234445) (lf 1135007169977434136) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964745) (lf 1008918473160114252) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 8781695088973470040072) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 286744) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1134992876326469660) (lf 134702591025317) (lf 134702591025317)) (node (lf 130306960629957) (lf 1130493676355878932) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 7969885230639977381902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 8264952085320225423400) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 1130533259983028262) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 101166076067876) (lf 7852466233) (lf 7852466233))) (node (node (lf 30239724216359) (lf 138549404860494) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 8265006131814288850990) (lf 12819292319) (lf 12819292319)) (node (lf 1810589) (lf 1152998479547695112) (lf 1810589) (lf 1810589)) (node (lf 3440927) (lf 17181802604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 9076734941847163109446) (lf 13355901063)) (node (lf 11745452199) (lf 1135030259721961496) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147973) (lf 1130485978969063432) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 127552744914956) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435940877) (lf 10940022812) (lf 5435940877) (lf 5435940877)) (node (lf 30239992635415) (lf 774706002561171486) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 1941737) (lf 134150351650836) (lf 1941737) (lf 1941737))) (node (node (lf 1286299) (lf 864790095440904244) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 112161460944936) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1130517868833275972) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 129753513033766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1384489) (lf 711654505045000216) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 7084369478396991160372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555800657) (lf 1153003977105915912) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391789) (lf 8707691955289546227748) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 7969822193439333613606) (lf 1597579)) (node (lf 128105521160359) (lf 864783491727163416) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490495621) (lf 7896125297933001785398) (lf 13490495621) (lf 13490495621)) (node (lf 876645) (lf 6789149491433807593480) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 105564794618024) (lf 94568469331996) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560226109437932765320) (lf 10403020812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 107761669537806) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182836931262867980292) (lf 1134993975838007326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 7379562407478526738462) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564352149) (lf 16846094424) (lf 14564352149) (lf 14564352149)) (node (lf 16443662517) (lf 101165136543766) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777399822) (lf 105564055650368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 1130534362313244752) (lf 1007711) (lf 1007711)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539273) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 11745452171) (lf 963865983540641816) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 123158187999296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 100059182293016) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947084) (lf 1130494775464869902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 8781388847497343172622) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 1008913530189774888) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 9298167906335885885470) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070428668052) (lf 1130504672546062372) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 135805928128694) (lf 7305658333195195957270) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 117659287601196) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 1130537662727225452) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 127557845188696) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 11611185293) (lf 12885426200) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 138552156323916) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1153056753664835592) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301854223) (lf 734173611149213724) (lf 5301854223) (lf 5301854223)) (node (lf 134702322458773) (lf 9298167905236374257692) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898132676) (lf 1130512368053829652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318318) (lf 8781623034677966864398) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 48929945346057) (lf 11544059948) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992488) (lf 8264961092519480180776) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415303) (lf 140754334040102) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 118758262374436) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88859811084653856798556166) (lf 1597518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 6789041405042750504968) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 17181868148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751537159) (lf 3211625) (lf 1153040265150922822) (lf 2751537159)) (node (lf 11745419407) (lf 6641539521041959993372) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614601) (lf 1130494775062216712) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 135249326424076) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080049508360) (lf 756691603313459230) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465225) (lf 16845668388) (lf 5436465225) (lf 5436465225)) (node (lf 17248886993) (lf 8560027921910960783380) (lf 17248886993) (lf 17248886993))) (node (node (lf 1286173) (lf 918841538447507508) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 8265105207707556298792) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 1130534361507938372) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 107764488110136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174537) (lf 918820090991050776) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 107761266884616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 1153022670682914852) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p30850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f43f687bb911a1eea119c2330932026a175c073087d07260e4812d05cf0bac1c082e6a357172c8d4c5ed0c29441e03c9106a34f157c21d51a58a16465a0a9c03d0126004c068414f82a600540a751a3a34646947b082051f0d4696104820b1ead468e7038dfd040e37e28d0c1b1008e072a8cfc3c70bca1e4a8cec34906620d0c529519b86aa0d445245199821604ba8cbc5cb0b1e18528cac5cf0a221e0c30c51938a16173427451918eca171405e8ce90d76094c45487fb91221fea8c7c23904e9463633481d2a317148c2dd5189814603328c3c70b0e510e1638586650e5106a61c2837f0bde06a28c2c30f06120e5a745c0bd1d15460e334812b03a546061ea8320a2ff042c0a6517d817a2b3a441c815110506fe0d68033049a06fa8bdc12b05c945e605180eca2ef028c0745175814603423a1c7670f151cfe39f862f0e8543460bc90d10b751876091916e8c3718742d1861aa2e71cd452c51718bae14dc0c8516f8bae06420c9c177032545b62f78614a2d7028c0755169859604ba8b3c2f303c1459600b863ea2c719fc217c3fd085d45861fe80650861457e15383968fc31f8444f87a2a2bb1fa443e4831906222743d0515b802a006c075515988d611446424ce59ade0ae4672470f8c7e1da438785baa2af0df440b88af101d45560d690fd0385225e1e283e08f331e6444b515387421dba8a8c3fb0821399e019803b1ccd453e44e8830a29b06b40df476f8eca1dba8a5c069012945261fd864708ba10428a3c2b90c9200dc0e040d58e4a1df2069c0d3001603523c9c7930bf944be2e9841709c144560ba83cb026606727b7c175079a038c0cf4edd878a3b7278ec7210e3618fa674c3ab0d761dca3e0c5ff0f270f94261c86d10de207a0d3c179034d12f625e859709851e462aa877f90a61f5a113c5d90efd02760d880410cce0b5c11381d081370274004809a888701a404d443d803600542f880ea863f001c3c98790843f029c26480d083eb01dc0fa421b91321f020fac4050aca1a3c22140f183660c4410f81f280ff015402b805900a6014403f8ea11e423dbc13f81b322863e9407886911f5a1d3c7c08217062207b2078d1431f4a06cc89781f51f020c7c3a78fac810319240df407f80aa015c0298051080a01fc6748e931e3a09fc34980f1088644542f883d7034d01fe07d805700a6014403f8ea31ee209fc3499143222a44bc7d9831f1f061d3c7dd407f80fe01f4040805700a6014421e869308fa44bc10d9147228645168a28ea684371a4c897847d04fe086c8a2cea50eb23a72897c1b3228911f6202912e843709fc753847d043628828a3d1150d26101407881490885451610b831103e514ce2af84408a43148429985baa28706cc343821b03e144ce18f87409dc7174c2724ee1854e0c8a76ec3a107c93b3608581509d973b2c7718ee10eb23b42765cecd1dba1d3c7654ecd8ea21d34766443d80a210f48998f72887b101421e513380a244cc7ba8405228a110c3479142a28b01448998f750aca450e3a68f7aa283100c0d8804f004944fe28b85baa27b11dc89847b5913e1ed2445c89d111544ee334804f084920b6431882ca273227c3f047418e161d0289bc2b306c544d61978a1a887b158423d843ca26711f4898c685225144be2b0847b088109f62af8740815b05f4056427784fa09dc1cb512d815603aa895c405087944a6202843ea24f1014893479f8fba17fc3cf8870a24317242e18bc08fa744843e9479b89e61e6c3ec51278d2610fa892c1b303e9448e2858614a15717448555121915e219288fc1290246009288ec5d30a75446e3479119880a110a88bc4050d26110a880c177220144560d9869303e9444e2e6850b09c1444636b8ba8a1ff145c2a0489382ee43fa423c8af108d1ede44687b6910f224c443510f8b9a1382886c3b922171d9c3bf5109913e209a883c69303e5441644388931051213e457884e90971f24433479b8f36212a3fbc8a50fed440e451886690a71e6442950f982ee43e2880c5db21ff0ec40c950fd905a218c3f350ad8bb642b287cc5dd21f143ee413889f10fd43e61df8192a1ef1c641d38770a1eb04ac0c850f383763d5a878d0a5115543be45190db874a436a876c32b21d70e3c14450e9818e064a873c1b5036e0e5a872c4ad0b75438e3b383bd0dae1e0285ec765217943863a487471f7d437e0fe8f68a1bb01bc07550db8eca172438c8770a17f0f0c85f50d98f361ebc08050d790321f2645287c8a1ab43041f047b1903e04043cec79d0f61434e07381a8a1a304440d350cf858a433640c8807914a201a865c407081216ea864c2a30589431e08a87150a794316153823d076a0e5a861c1730b920612860c8a3103142fe15182fea17b17243b848738fbe1fa644e87e881df03bc00980f090431e7c410478f8f1e21cc31048039122200a3ffc8af0ffd42ee0858024a17305e40d450b78a2e14f2451c8a5114542d60ba83c707ca067c859c817216322bc3e947db90de1f6a857c62110fa227443950ad82ee032c855c3bb032542a61e290a7873e05cc1f280b9103e061c852c79d0f9d428e0b980b9030e04041f4c7c9114a1eaa1f3c5e30bfd06460bb819086d70fa41b583e6a14305cc2e1839f0309427e0ba85e5078e0672301c4ab09bd180630185930c01427619c83c307cd) (ReplayFast.packedGroup 6 0x43b2932c4b522a1498e92f8f5ca4c33d748a5803d24bf3a6407b8e68a4bb43ec92a525ba4aa191c01c887f22124872530c5770b0a298292cd0b10339495e338842ea4ab191c34e5253a2c6492e8df91d0a47b12d48a450178ea2405a8facf5f0eb23d828e5cf6108a23d6a80bc759202d46ce1eb91918bde42e28c1c759201145a62e8818e9d7f13b42758ebea1ef0a0434681f0a1d31edc00350d38d26110285fc685088107ce10b81f2a14706c48c14ce98752428a208c3fb082119de33b91ca8e6f018c39b48af87564642452c403249522760389242913300f491e489180ce48f243dc065236521e603291f490ef04348b44081835a0202437c76519d103563b380d4830b05cc0c2419982ea06620cfc175033d21b62ed90e88eeb1d943ba41c3835a070a0e0c1ad0381061e0b98186831305cc0c4418182e606020c1c173030510361fd840c881f0fec207441587f61052431c32f217d06760ba819c833705d40cd41e3835e078a0edc1af03b510c61fe843083bf06bc0ef41dd835e0772430c3d921a5217e3b290f68ee31d943b8442d87fa10b2219c3fd08651dce3b287729047118491247dd90461f723e8c8230fa11f1641187c48f67208c3d9481190de2042422c86f10d9205643788448f8721bc3e14797902a1e5a3d3c8150f4d20de431883690872244421483d912220f23f9c8910fe51ebe44887ae901322644044795914a1e521bec8a506f921064528840909b22bc426480b915e202a3c6c89d0f19188643d862090bb21e4310485b90ee18822d0c8610b41216642e85a0909b21642d0481190be16823cac85b0b411456426851486fb20441be40078f2a001a3c6c78d000d1e5e3cb8006a4a319fc03284ed085d47b60bb91eca49f1a2c21d51f780be47da926c5d122d946ae2c491aaa3a301948e8431d88ae0c72175c40505d546360d8918c837f193c0df516380ca458a733c0371ccd089e3b382269edf17ac7b75147840e451a23ec07708f942ae0bb90aa822705ec08947138ed21c4a121c1b5048507c60d981f083df06cc0f744af880e12ba0c6c1770319063e0bb818e832b05dc0ca41d38362074a0e8c1b103a107360d881cc839f06c40e741ed836607b23bec7670ef91dee3b3877a8ef31d9c3bc4441880a1102158c1b70561072e0d881ca834b05e40d241ab82f206aa0d1c17903451e063b38780a17b0eb485e4425880610922b2c68f0ac903c603a80f0815306d405451e580e2479289dc4032275438e2ec90e2a49713542125249804a18c40f85247801609fc07652458a2e159a921c219012d49062419128a47f11e4894523d845a024a91dc06d2231489601c9224a47304bc00d80cca46f1a2c8945127890601b48934329890610142af8328a18b01ac10c8092912b198444a481387aa43123e7c7cf06fa21bc40951db80d608748ed47f1902a1fc28f5c20123d50c161828396882300d405e8410a46b11148e352338c7a18cc39d522b80ce48aa918c6890e7548be17691c4904f01a4413515da2ba1a72916c043091e46c244fc151003603b2413c151001a024a209c03907fa21fc44f8827082548ae0499229801603b28dcd1b90d39489e18f883283e706cc0f981f1060a09da8edc1b323b5469e34791a6a44b0fec3238412a447085c8835221a1ae0f7a90ac3fd2429487e13f9178a31701e488b45358a6a462a90ec3fb082507860d781e0a3d706bc33991ea81531ab4054521b842e0c441b351cb835e47dc13891caa43309b48bc51078366441a90bc02b02ca023290ac5490861441e1889106a427029c2dd521180e64462907c2ed0e7d476e34891daa41b1c2c905c6910e75220e3d388830d3904f6084815b0279482628f85baa40f01cc8b54565880a01dc2b28440911b018444652058ba614f2901c685087f1014036843e910b227c4425201807e0262447c7f1102a223a407c8af101e0df28ffc3b505d147f60d782ed23860d5c0f191fb84da0a7a8fcc231013547de33b84f1085d47d617891d0a3e700fc04a51f1880a1a14242843ea3df06cc8834543807e024a29fc53f0b4a150a8f6c5d7031d47ae17881e0912b100c02488948cfb06bc33e51e98d4e1afa8e1c309061e470a8f3c1090279479613f9142a3c70c1c1cb51c984da03b28d9c3fd05fa46cc8e891bfa37e20da44ac4db084914ce26c84cd0b7509662028683090214ca054c27904b202a4121431d80b2472218cc319063a0e5a43ac89f10ea188239bc67b07fa46cc2a788370e6e218c44a51e1836607ca8efc68508ee477632d86a4a2cf06bc02b867d8cfa459a8edc31303e547661fd802f0825475e1208396a3ab00bc2b751d38e161cea8e8c1af0cfe0782078c68701e1473e1fe91c5086147362b1873ea39720dc8df81dea3930ff433d85470861471e116809aa38b151439f51c384c6095c1cb51c1a21220ca8dfc8630fdd46f62d684dea377099426d80d08abb1a243a286350dcd15662ae85590b7546e68a7887c8ca3098c0c591888adf0fec32884128adb15b42d5856ea36f01e489351b58a2e15aa001c055027a000c04651ad85fa46b28d9c67b0a9e10c23d2c8630f4946c6034809886531a3c0368440864f0c9c1c483288cb319643525147835a451a8d6c1af235946be004814ca35b19cc03081e08877101421d488d835e04240ac82f103c2)) (q (ReplayFast.packedGroup 6 0x441a907c22105ae07422abc55b0aae16ea79bcf3703814836138880ca147428c066520982ae02323a0c66d09d61d028fec65b0912229602488a490b312fc4218858a267196c8994229845219748f8c2d503a144f603c913ca3c30aec8f051eb8caa45428f0c6530381476e32a9264a3970a9c1924f379e6e04728e4c07903e546e634284810d49460e8a481f30c4607440e782c904aa09dc1cb830b03d9452612e82d1039544ce23b8424a22f1a4c0f8501784aa0e5a133c2d104cd40560358098a027454487d869ca01f019c0518f2ea01b00e415c81c0a013018417881e0a00f199c0e850058c4644a2801c65d039d40062d5861484cf099c0e54ffda3c207c40e88813039d3fee33481d09ff319a40e74ff784be073a7f7c06901253f961fe92271d8512160368485012d3cee03691f09e6f1edc3f24f358086124404b4f3380764872406c6730406077a15ac7a30f4244e43f481c1229a077c0f083a3056a08e41e4837d101a0bfa274c0570406485a271c4e30b4e13a2798c7e91e5e474400d92949e5f19fc03287e92392077a78dc025027e03a277ed25d24793bae29592089d87018c90a4ec18d2244ca047c08f1d313ade2a48f308d5b1ab475d4eb58bfa1e54433488f854e0b8233dc69103e10906120863e885f044c012408f811e472c7ae8eb71d82223c276805f088a476c7b4867b085e20cc884821d00d63d8475a8f5f091e3d6491e84131cd13b06047888f1eae3d843a787551ed248347b343f1a38247da169c2d307e20da275dc0a504853ade75b8f5a9d6b3ad47b04eb7811e01ac88b4eb59d721d348ed8f68811f023c74c4e958a923cba047c08f111f1c047b540d9911e078a047c08f01b23aec75b8f551ebe3d848e5848f088a3d7492888390fe220cc33f805f07fa03dc7ac8f1b1d6a47ac7ab853119fa33fc7348f670e8e3da47b583f51d293ad6884926d1dd600e48a484b109663ad275fc4b322913ade8e58eb709063d6a75bcf5f01b33afc75b91cb0ae6102c24d8f610ea61d347b480d91ecd3afe75d8f55239615cc213849b088a3d843a98f670a6e3d7492888350f76109c02f85731ec21d3478d926b1dd63da4907813c9d77023c7ae80690826497a75ccf610eb23d5a75bc57323963adc24d900500da1d3488d90069d6f472c23c8f5a9d6b3d8c13281529d2b0d9c8fe83689d1f1f24850487b860e0542385c06123d519f61dd8194882700f4049431f909a1f1a083c68b2231023e118808e81b31a3c8e9408fa396023c0fb84451eba08b406c81071d7a3fac7fa831f2016120c3859010863f13b4941410781b208b40fb91cb088a3d7418f8eb31d6a0bc433e81071d710c7e06c91cb011e3d7418f84130cd619c488c8fe6882708b47f184131fca191c02d81f7088a1d647f484831fce13b43a0d1b9085d104e2479012863f08b40fb8445063e104c3a08ff109da21ec929920f1ff91d0604784831fe61c2e88d9016882719cc02d81f7088a47ac17887ef0fd220dc43e92510eb2104c24192552001104e94b9002863f016c11681f7088a11e4247831f1fe23fcc276887b0cee494c7fe8ff905da1a243a987411ff50c7e02d91eb0fde20dc928918281b308b48e5808f03ee11147ae80d91d2a3acc75e8eb50ce6041c75c831f1d6e191c33e82ed02a2042c74784131d7519f63a78ec324a63afc3aa870b1d810c7e1168eb5091e4a1a083c483250d036611681f7239611147ae80d91e723cbc7988673020e3cd4928914f10fa0c7c92a8f32863f123c3ac8f36820f08b4047911b1e75036611691cb011e07dc2228f5d202a3fdc24d867d20163fac80283fd09da017c92881af251e494c419883905da1fc40a881df020e042c77f803901b20c7a33ec1f71eba19f47f38fe509da017c3389299085d19f60fb8f5d251e19f47f8929b1fdd19f602e81f71eba19f40a882ed03c21fbc77e883724a21d54298900c8cfb01740fb8f5d02163bf40f0867d05da3d748049251229e21f492a873f200d402639f900e9dfb1fac3f79109106e494480092251df93fde80a926323963d84116808f012207dc2228f5d20123fc47f184ed0ce24944929914f05da21f40a8801b23764a7c7fb5009891e4024809c7591fd14026247808f012207dc2228f5d251e1d6480484ed24a2494c8a782ed10fa054400d91bb20264a7e321869ca02b08b48e58483202a3fcc0fa9016a02b40547b0529d8b9a137a80ac7590e9e07d480a52978ce607843f49296a537494494cd14f252f21f492a529585da054275dc69d24aa19143ac8eb71d8214b475d51cb813608648e55261824a044a91ec03524791c2e3859230a3973a6404d9269239649847ae822d03ee3c6c7ad84ed1eaa4a0c7ab529386fe0caa8e5d1cb01354a4632d8424a39708c48e5528f8ce619fc805528d8d061a92921c06b24854a2e1d88190a5130f4c0d152878eb23aea942c3d703454a0e1789252a503029c067527f8552044a5e5cbe702762f2a93ec68323a549ee2ed818ea4f3174c93bc53b24eb16cc27052738b5a1852938c21900d643da79dcf391e621d3c79d526f8bde0692935d26b1eb549b602e81af1dd639a478d81090062028418f526b9ebe152478d526980da44aa80bd0171ffa1d347fa51cb9eba49a403691caa4d33d7489591caa4cf12b40564d419a82350c2dd50ed87aa) (ReplayFast.packedGroup 6 0x27ac37192e0a6e702bc07e5371876e0642970c707051e13dc2868bc318ba318c05e86bb09524b828c1c4fb0dcb02f485746e38dc61b9431f42138426460a851c04f21454d5e2289370a69719cc9ab533b82ee4cea98ec5e326394d2602b934aa67f115c9a451c98d2647223a0c4510e813bf622e8efca64f194c9b9472389f21c8a95fc5e9267d4abe2ec9326a4db0ef495f520d874a4aba8edc02924d913a623684e890f7015c90640338066476a087c10f10f546ee02491ba94c31604530451588021452365c3a90d954e061d69380a43f01c490f51eb807647aa941c06525054cf6333933ca3ab118c8ea456f807215ba87ac5d721e93b062b18ec084cf011c1335149844245228d3c405234d19460228650a6130f4c8c8486d82ee21b2430c17910c10ac616782b09ff3013c7fc52eb87664baa943c5dd261108ae1159286a1a701e4869518d809e46321bcc379049d1b2e2e386caa733171c1f190d70d954e5e2e183a50b0a17f44259338a72b064c99b80d0a72706440c980a3223d4e460948194a5770eb42e487c91146061495d90bca71f07948c0538d89be138c2d980af0a8204540c0538b873a0f7a26bc5c709ad4e262f085c30bf932b61a9836a995732b465585ba8f231e440ce50e9833e37cc08140a1814200c487453878bd204d40ce53858af218029c1c5ef0f1218629c0c5c9030d4dfe27b8100a6fb176c0c9537b8dae089a26bc0bb030d132e020822325d90c0e26584d70b750c06181837106010ac608682b0901b015c4065379a2123cca901c49124054dde0348ecc989b161c2c2857f18994dae0bd817d26d54dd62af873ea6e70afc0e0537180ca1d029b7c22105c94db620b84a4a2bb45740ef4d1b9a16346c2248d108cef019433b514d807619548a6516580324592330c4890cc1403632a900ca6d706c40238024a6d3191c8a8536788e619829b2c47309a7134c89d4269808e09a29b1c04f25d94d86025853e84d3198c13481cea6bf11e404b4bcb84e213c45e58b06a5db0984976520f8cce483a79bc653057e3cda4a5c8e50172252a9aec87322994d6e33c845d03fa3bf29acd20f03a20b5429e53578c86080c34e53558b920eb43b95353a1660f8a88bc079222d4d463fd881ca5971724965522f8fd2453c8e8922f086143a6874811c9063057c2a48830a607012c981534d80b210c2330c66126994d3e189873ca69b134c212534980b208149a4534b83fe4d260b4808c97c309c45f0523788f648da9a3c5e52625479e2a282ed00aa055c8f353458d0e07c29a1c55f06494d061e383e2a67f04d40cd40d58baa0ee406a4ffd8d2601e47fe533d85ae0732365c0bf030d1b1e36386cb0c7d4cee2eb80ab014616ec1c38192a673170c9575337a1f2011497f41478282051c01253358a1a1b3c2ec85170b16105c98b85390c063c72999c5170b1614ea981c2df26051c8e2df92d88e3b1c74391863ea15f021408246b98d721ad4857533187ae17c40a481a6a65f178461d532d894a12743429118a657170c987532987ae05140d153278d9e139a992c5c3261e4c8e42585fca64314042f1931f8b864c3c42585fea63b037c280819f0fa6180298dc60102021ece3d98870a633022408253178d3e10d424d5315818e0652989c19f26231f4c2fe530f875202e40c3530d8bca2c9a985d05f1c92113483941e783ce0c9a857d0af0d394c261df877ca5c3171494b92e0a5bf177496f52ff8bba4bfa983c39d25c54bbe40492eea60b01cc2b853038cce074a980c6cf09bd4bfe1df8190a5d7173c97552fd8b82217a97dc239115d4be628d8112a5ef0ecc88552f580e207b2979c56521a60c8a978c5eb18954bbe1d181bb06960b1a976c663039d4aee08a92baa5d71e1c88552e980ea07b2402c66303991f6e3ed880483134b848788188a543172c950437986f20b0a973c7fd214a0622972c6670cc61e02971c23904a54b8635d85c50ee94b7e1df910a90df171443752dd84a60b1440487f8a5b70f841b882c4a5b312a425f52d78bda186296ad2ad10311b360f491808d931b34364863ea5830ef496052d3838a0b82968c2a705c94b3e2d684e4a59b43543b852cb87c24b268608772a58f14f42d984e4914f0e9c45352c18b9e4b02962c66508494b0e34681ee9137208444d52c18f064ad2453c2c51012229c3b852bfa1f21774132910aa57b145c2b452bb8e2a0b9295cc11503214ade93984e4a56b1b4488552b38aee1802958c68f08754abe08c8184a55b228c42f52ab8a2e14e2954c0af03114a9e124837ca54b04e417f52a38546203a950c5ed25414a6e94d84baa543162430b529f8f32229a94dc8430f99205640a88aaa533199c0e652979152210c25f52958096072a947c5d111253cfe2e881929c4301dc8954df38f5e1f626f7cf3f1be601940318dee9be73cfc71080611be53cfe02a805700b23cfa418c05708ae19fc046883108614a1e32e8041039d42ee03790baa50719fc0ef526d80fe0232400c67300ae20340f082a307920df44008274a4d701cc91b52658cd2121c4525263901e1fd412944d980921364212525f808e073a8e0d1c122c51f863f081c08453012c1144f338caa3cca386c5f121710ac638682b09ffb19a40278ffca4a3012c33382df03a1489e12183968d5f09543578242a44b00bc04652158426))) (q (q (ReplayFast.packedGroup 6 0xeb4a5280b904724e8c3e387cd0ff6093c0dc82e305420a9ca55880ea98f0d54a62c08502e1530e11c824ea983528c0c04bbd822a2ef2a5fc067012550069e280d3173e2ebc05d9400a97b435c6565465a1820f9252ed46514b952ee86090bca9730ebca5bc78507ed529e39294a6a3d712cc8f554b587a642e2a59c5d309bd30a61538c28a9630d540b754af8be205240d554ad8d1e1cf2a55c3c9185552a65a0859f8b3e30aaa53c715294a2b846369417a82e4e8aa52d3c51785528ea09824ea8ff1f44a3f54a1879a2d02713cbc101722b7a70fcae101722f0a709ce1f1c26081c713549f8b6a16a429d4ddf81f6377aa4ed4711bfa3db41018f86a93713eca4cc0e10201525616c92fea78b4f1436894948f2317a43c85495a78a0ed4a4a94978baa1e02a4ac72527895176209803d28b9524e2ee92ff05b21e02a48c05703c1522e06b8100a89b5134a458b62a91f07f47b653fda7fa2d8c1aa8a5ca91b0f4c1fb548b867e0d5452a41838176060aa44c3ad09ad521e0708c36a1870eb486153cb81ba4f2aa42c44b1c7d520e1538320a903021c2c3816ea84f0eb42e49426a8d302bca34547f915a1dd2a3ec1a700de42e2a3dc093082600fc0c65479a2f2068aa3bc03d0129387670e8e28a8df51b47f7806900160034a378150a8eb019c8bc5473a8e608140ff8f54a8e737ec0fc8df8a8e351c410081ff1c0d51c67ba820b1bf54f1614d93c4a8df17c49e0546da456068aa35c2071ea951a68529380a8cf01c403a8e92a8cb021c618546380d205429e2d3c5187d51860068150a8bf0cfc7b6545d8026033a9e2c3dd27894e962ed93a4a8b704c40d554598262069aa2bc0870b0e05c29dac5d7276951562e284b70ee5387670e81fd1cb1514e27f8102a8a30f0c19c83e2a58f174c963544f81be17ac874544da89a0d3c19c8b5ea89b295419b8a22a78b0a3c9e24bf197e230a2a25c22d1c22511e53c8275010e31429e2c29927894fd61d08770a78b4fd440b90b10566511c9e28a7904ea1e2c042944981363842a23c2b3288a0d9c9988a7904ea2e1404d8c510b2231340458e04a88b4ff4a21c78b1f214fd61b593f51dba0d4c53b46c38e8634ea360d2210301187e361861f0d8116f611c80b9073e0f9485488190b7a1fdc3c086b104a551069dc943f81be43629f4d351260d167e85880dd27d2167c0cf543d873e0f14a1dd40909ad50e639290e2844f1b3c11346dd91161b72a1bc39f09ad50d61dc94338d9e1764392878097e32e0c0eb8bf0a6ff035c9bf5431809214eaa17c3c727712ef60dc82e695b72ef456d542d86a20daaa15c1b727d950a619b8992a84f1dcc8789380a59f168c96753e982ea42c43ff93e9101d50969f08102a847019c04b53e781964f9a86cd0d90fb11ff6080879d8f3a1ff25ded3a31779508622c903ea83f13fc21484f2a83b0f340cf541b8b920eb4a0b8184a7e3039c9f8481590de20549d95315824e4c529c6c0dd079a4e3297ace9d25ea3db2a0cc1d71ed9505e87890bca82b4c1ca09c7fb0f9950468bb800922e9503e85c80a327811afe88286bea81b04840938024a8170d4c19d8a54a813435c1f25407a1660f92a02c3c706a64d4c9c35403882e138aa00ca2f06a639b28bdc3b722f54ffe859819ea7fb0d441a98a22a767171435d93b2a7f719b492d53f9878a0f1c58553f7828e069a9fac35314814fce25693c0a7e3039401250d1834e43440a853ef85c60b9402581ce8f871f0c40f53ed855200929f5c5d3082e4e9c29c53e984e60bdc0cc53e78bb606529f2c26905d14f8e91d80090086446425153e18f3a207a9efc4ab095a090a9eec23f05114f6e7d98f5d03fa3dc29ecce9b1d3207f475353d583224f540c94241a1ce09041cb53d7878e0f0c58d5003808e400a5e7c3c5179d4f5602280d0a7a7064c0c8804522e94f469d193cfa1ae0daa9e6c0e11d614f2e0eb8e9a979f0f0c5e742ab85560e5a9e4cea71d5e1d34752539fa73e0ba29e3c8870fc54f165a78b7b1ede2baa9e1d35322294f060d390b900de03b280bc3b50592405a9dfc01b02a148ee252923b09354ef603581eca777105c26f53b981be17ac0cf53b785920e5a9dac12b03294e4e2eb9392a76702f496cc4fb25b14e7635d939ca1ab0f0c86a53b190420f8a9d7d0bd022a1c5429f53ad838221cc0f0538d8bd2067a970c0df216909d661f8c6d18220e8413a938d25c122be1d0886f115e22b41b9882107c94e363e485d318ba135c2eb8ae0a0970f5c1cb427598da30fc3c5827520964b8640c92e0a0971ac461f83a111461dcc2e493ac84eb30fc1d093af25c220643e488a3271a2b841db812b032a09d435086a30d3e1c0c82582e71fef011c7fb504b93de27ac38a871f0ee218fc2e293b118b909d61d092e11032228c3e4938d15c204ac1db827505ca0a9c615833b209a413c3a3875320a2412c2c5873ea5c30dac1a98a7884eb1c541d087710b8a1c9c38f8c5d25c214349d28bf30e0e2f0c1e282391dba1b6c40b8c630ffe038413a53b1882e180a9d7cc3f07420cb41b588190f92228c9c693ad95c243d61db90f4a71b42f426b871518ba143420b938ca75704ec2f4819ca753208465653a78b66137a9d2c3b50256032c0ca53a38b924c3a9d0c34f06d54e7e1c7826aa73b02f4129539b84ea1ffc40b52e193de) (ReplayFast.packedGroup 6 0x43be877881929a70d1c1b554c1803a005c07442ff86660bfa951c3c9254552be022812e85870a8c16154a988fe0252a49c01b001a033a3bac6b10e2a1dd2a1dc39f2875523e1a2922124190b3e2e482cea90f1b3c3bc547f878630aa3d8c7b106d551c6201840729824abaa01c0df257d4ff6342863ea78b0f5ca5747cf8f9e06024e4c9c90f954eae1a383e2a473011491c51d78a1a105c35884e29ff71434a0142cf859e436a713c03f025d387e1e593aa97e31c64a0b493f8c461ca22cfc04f1ff50b6601f8015025d0b3e45590a5241909ee0068015012509d62e483ad28fe4e0206cc01d001e033a014d3c5005209d43b383b9059e0a9c1ea80d902ee177497f8397047e4e5413d82d9187909ee0148293278a09d41dc80d90bba00a416783d5054e1d9c0bb8397047e4e5487c92ff1c4e4c0c2cf93fd1eae534c380827704f61b86a478f868b3f4bfc15385dd1c4e4c0c1dc83d50ece05dc1cb823f272a04848eb90e7266e43e416582772906167c13d8f571eda07eca548dfc8b3f520c1538323127e1c74012868300d251c45c242798812100c29c40d980520b3c1ea82a705da09d41dc8767278a167c5f88e1f04da327c1cb86fb0e021bbc382827704f239e473b8e7b1ce639ac73086730d4e13bc02e80d90dc1167e9e282750772089c2cf944d81a63a02165c3b905960fda442cc2b0eef1cd463442cfa9aa521ca058275289a43e401493c52956524a13dc4b107721d9c3b6826d059e4c0c3bb8277072e3d5c7c48f6d04f209ec3278e9d1f160174353867903be1fac44286bca89b51341498028a9ab50d413a544da90e09d41dc876700524f14a268bf102ee177497f836729a61c047c38b850df61e04167930304ee523c7ab54d3a66e4b7c11386fd02a645d47c18dfd01f23a725f8d3c517e209d2a68ce851c5a03d4764536fa6de0ba2a30d4cd28c20342a67c39d04a5389e1dc8e270f0124fe4688355127d5336009800901a1532e39f9050a983007c00880cca92f0ee43929496a88b00f49214275a90e511413a94c0a23b108c096911ca983521ca609444a893174c27385b30a8151160148293290e5112a23d3f900820b8213ac35905661e2c13a944728915116a228c3ea993021c70254c1805252ae1498366a92b435c9c5549381a6167c736540ba926502c60a5493987e0ce453c5487852a00a29eec6310d124f740125267847e030c933546f87860f7aa36c0d10329512e124876ea867086c3eb54018b16145c20b911ca7f70edc9da812b290d4fe61709401039d475e3b591d6a2fb145c2c585d3082e14e289fc145027e0092155c3cb2771093e3b482aa80534f14127802906ae0d6414f4c678ba644fa54dce071bf607f46fc4a55801203b2014c24f278a0acc0148a5503ee085c117822d04422a6c87c8c670e0a1bec70f8e6b1cee373c7348e731cf200b432481c108d644e443f934a98cf43e41dc93c5044e167c7404a9ba78a00a41dc824f15361beca4993c500522fc61dc943301a52a6e1dc82cb044e034a52aca55049e0fd454d4adb98562e140eb8bf295370354014459fa2fa2a6c05d8bae86bb002c04942cba92a4a1a014c24f056600a41d78ada80534f1412782b305960d742cf81f70f163a0410b822f045a08847be8fd11c223dac339864901f600a40e08fbd22721bf443f8fd70d3a09340438a2e8b3f093c1b3835d85964f14127835d0b3e0f4c5f893f90b4651f40f68c6727f603ec05c80bd07ea3df47de944b0e06176c7e8820316e5319e165859f07a6093c1ae8c66a7f32fc40c993f927f602e4a25ca05010a2a4a9fcc3d318cf0fd4a378e1097e30fd4740459fa78a167c5e180bd18ba440470f42cb849e0acc1658adb94aa1e2ca254a5586ce093a26dc413007a004c06642cba1ea02bc9fc824f06ba0f4ca3683f51c2229549e280af27f2093c1ae83d328da0fd470893fb02f22fcc0698bf105960b2477d8f6b15b61ba437b84db0dfa3f6c7e88f9f18ce3ef256dc24f05923dac1508bf3047234e469a93c529563f5ca07824b0be2203c39f87c715b63f825f8cd3b278a0e5c05280cd0012011402381ed05d22fc47be53fb945e02145a44a5594aa02145af4c6788be08249fd4adb8e6a2b6c6334bf18e2a2fc2a36d46d295301a420953f9a78a167c61f93f91785167e9e2824f06ba2fcc5e18a79047231b41d5859f16814fa69f494a6a2fb02e48be545b81ae516a98ac5db076e4c525f8cbf103ae505c54952a58e6a4a92a53c39d07c95296392917aa9431f5c4e4c21b02d9271e4e389c90049521ea00925f05c14fe69fc839d07ca205c5f9823929515006170866705c94fbe1eb8322a0970a9c825424fa1ea093a9efc11525fd389e171866327dd37ce057910098534f7c1cb459f81ba52842cf8b850f52021407e46ad8d5a0e5a2decdf301f9093e570824f294e30a45f983b9187a500405c823929820a9ca5585bd187d30f62ec86cf0f0130a61278bbd8f0a035252ed41304a5093e5708c6d0b92093c5f990a92949093e9e282b3049e30f45eb8b9f01724e8ca4387cd0f5e03f413a8a5c829701bc0a5424f97e60ebc0b994a7278a53245e08e2714ee0ea411c94c10542093c6148bc104720f241a08d05101d093e1d487c70fea06045de824ea9830ea417182e503720454a6054c997e60ebc0b994a70eca)) (q (ReplayFast.packedGroup 6 0xc67842f18ed21cf467d400385e2057400188790e16362a001c7690fda1fbc3dd87a5000602342a2802f0e8a360a678c7692b6515a61118def044a0e441c6832103ee19ac2b48d5518fe33b46a88d5d08b233c43d0914f239d33c60ae845923b60234651802b04be336498195a48ad3088c6f7822503ee15a43448dbb193233ec6c984590e1605743f787a5111b476c0468755196e00ac6e4825f2606339a2b4c2231bde08941c8838d06421a5444682f118ee33d439f8cf308b219ac2d785b50a8a15a4218883322121d5467c852d19e2191c8ec488d8cd6089411181f70b5e16d40f087ed0fde1eec3d288370e7e15142b495cd1b1633cc642888d02ba337c00184650a5e35d2ae6c22303ee10c4ae5845919ea5674446852f19c5572e11181f7192231dc225888d190614bc63a55c99b0a113464d55c79932364c2268d82ab8b31fc6a8844d1a9d570eae18c8d1b1211346bc55c3ab86320c22b8d74ab8711242318c84ab3f567c6b895c18eaa3722acfc74f2b3d56fe6d195bd8e9e3592addc74f1ac156e66b9874f1b9956de2b08e20ab6b56d4228845d1ae956d66c3844b1aed56ce39e8d5cab63358c0328d4cab5f18543a155ad8e9e1d346b355ab8c461ceaad4c76b0ed206c420186690c7d569e3a78dc4ab4b1d546ad55a38ce219cc6a855a18eb21d346b8559f8e8e35baacecd8b1af61134648559b8c8e19146c05571876655c210ec06b043a025a10ac06b0082085404b55998c16155aacbc665216d49d62e992750a81565616a91a0a2bb19cc8ae5593953608241018f54ab230f1c2f287c0ab1f037c280950ca8df0ceca37558d8bde0f4c0d35579805e193490e51558caa4552835d06b1c8a416c231907ea0d755e472a844d20d555e622484571c7950a6abc8888934724f4a1489a2ab170bb43f491d0ab13019c04a558784be3fe2801c25f2005458633f9160ab0b3d5c7b681fb1bf9560e1268e08ab035024850557f8b9614e2abec3b129ed55ee2d985a70a7155e64168414aaef174c29c5155a2aa105287ed0fd08291dee1d9877aaaeb161430053f787a64fdaab9c13307963f8aab8c7870ef942de2e58589216d55be1da81c5273d55b61f184c30c0155ae1d98785044d55a619783e0aacf1a1421d4721aa7e4aca36ac6d50e421e02ab2c5e10aee17f2ab1c3a50309558670b89348307171c0c1533f805a4cfaa46c3b129194c9e01b9326a6730e9499c42b5806e0ad2400c20310013cc60378f3086f30e8c1bc4fe580c63f9278dc06f1e354bce03b92f2a4430e7c910555f878a0f0c5e8552b880a06cca95555d9c721174728555b87561dc2924c1b3249148869108186aab317942f08b3caaaf14b4172550981ba5422878d0f110dd55561e39386aaa701d48bf541d81ba5072aa8c01300120332aa7c6930c7d5536a668192aa9716142c08a62a05308240fd9028aa930e843e05547aa5e54c671c95311ca149869308540aa8b16cc2d3853caa870e241bf82e2aa831804a9fc4c306d554f600d800d01a154ee2ee8780958f17042e18ac6a76b0edc9da42a98a320aa2a9cc08702dd54de232905ca09705e482555358da2525aa99c39f030d54bea979067089a41eaa98c44b1c8154be22c846520a954b633186d8aa571a4c36355298bba43e40519394a7330ea49cc542b876e50ac17282e303625032a93c5db09bd54960d881b30469498689d82e694fb02ec53e42a985524982568c5c10b8616fc56846e18dc23d5aa91c12d012554867fc853b05be14e2a8fd071210a1164723551d9eae09347c453b787120dfc1745311873e0e741d08a9ca0433a747c180f71cd93fae7f590211ce603d4701502181ee03e46e74ff580da010404b4feb9d46398407d8dd89fc71794988819c950702f405c8a829c4b0f1c9ff4e1985a24eda70aca1d0676287a709ce191c4a38540fe82091c25389670c820b0402384a70ace1504063f8a70cce191c4a07e41028e129c4b40840fd8e2e9c333fd47f581ff1c31385ea8e8e1703fa08247124e179c2e080c7f4551da02239440fd902caa3716142c08a20aa3339d47d880fb1c09545e1e29464aa2b0e3c1c182e8952f02ec54b551381ba25a2a88c3b702ee4fb687393ed072d543e38a9465874251949fa550d8bca0f1ca85c5ff0fa6067aa84c3cd268d541e33c888caa0b02f498d53138bca0f1c98955038b0a1d7aa80c583010e14242375425a84a0daa2a8c5e10aa14efe00993bea9ff3fe440291a109c553f62bf813529424e1a158c715056153ee8d09295031942d61d090b4a9f3199c39454f78bae064aa77d4c129de18faa78c06f029951b600d800d28d9052ea78814a86bb019c1ae80ea94ab002c52a54f58016002407554f38082024aa78c01b002a03a2a77d165003e03a2a19c5d50a714fde2f893f6a7cf0eec9f3416b82d650cc0cc53918bae0eec0629390a9db07f472454eb81ba43a2a74c331283146d62f891b4a9cf4a6440291a1231a539694a9448a9c70e6c16254e187360e745ca54df87360f92a6ed4cd28ed1c3e347870ea7e716b49f946ad8a0a04121bec23907460df2158c11505890a5e96f9287077e1d9c0bb83d3291a43e497f835b05620a4414b86ac856f0f3c1ad83f684a31fdc1be82b704a1536e2cd8772a6f70ef49bd54d9868a4f3c90654d7877a0e5aa6ac3e92935) (q (ReplayFast.packedGroup 6 0x1bfc6ca5003a44a000c8018ff904be1bd2801d2252496000c2db85a90dfa400c273524b800616dc2d484e104d2137a37ac0030b6e16a49258ff909c21bd4273524b8b6e16a4369870309c948969128d20a45f1d1c64c52258d3235e4689845918f545668ac8c8908b2361a802cdcd227535e62228003013533b63818d20911b362c6bd84471b391a662228003111a3fd434c488d99da0b7c2228d791af644ec4468dcd800616dc2d493632b0e1392446cd7905be22326bccced08d611b443cc9471af21d3c3a388790aba36843828dca9af316bc20281b10b521dac2db83950cd21c3c6d18ce18e0a37324a3c7691af2216c6708d8290b71d3c3a38d610aba360234cc2df19221a6442d800305be324434d894690b706c46768c830cd2428c63f81af2b521a2c64a85af080a16a43b585b7072a1c3c64c866b088a013c16f8c91244a32249b290051926221c353885b0e12325c907874f190148962338c8d0a5a1d1c64b5005ab521a2c64a913b0962000c7fc824526ca47a46494ced99da1194222845d200a3224905c705193540160018ff48c43199c33186230c8e0fec175900500a201dc03c806d18ee31fc6468c93192e31cc33986f1192a1a9c138862119f63262310c1af0e120bf431092098fe2078a676c00305be33b464884451fe90b7e0d8865d05bd09f63b4868f04f947668f7934321a547563768d94a39f01540ae87eca39b34ac3aa8d06a38b35bc3a98d66a35b00bc75f50a38ed61da4202954e9bdf14bcaab40038422000a6e2c5631b271da490540038442000a679ccf31aa615746ad8cfb0e8e357267dc76919c133ce202876b0b6e0e542d785a903621d346ae870f0cce1d4c6ad4cf18ed252b2673c55d192d3386347855f0e75337e323846523b132962328d76905f1d1c6e2455d8ed21d9c2ae47a78f42453c8e291608abb0b5ca7c42258ed21cec39e854505da1572001c003044a34822aed24b22c10b7e3b58769080a4ff2001cd070006088c65282df18fe1574641470b896219de023825f22e91576111855d190a1d64646856119be1da4385455d8ce6088c0fb844b24aa191c22580650e9e3264339887f10fa44243f4914f03be0784218826d05da15142ae8c950cee31cc037917918e200d490e42df994a341c00181f70ed21d9c0d887590e9e1d54670866729f20b7ca4f8cf319e233e423291d9104a20bc3f487a719ce158c39f873b05da19ac34794911aa1339e6ae8ce700ae058c3f64cf98ed616dc1ca85af0b52360c6ba84050e1d33ce32386431b0a1bec6be4cf1994a116433881f70d3a21fc88491d91a1d33863b4959b1b5e37246e58d5b0ac648c402b873b1b861a3c6c887410e0a3682652cd07194a33c46798ce10eb233d63aa8dae99c314dc67087591aa5338667a845900b256a433581f70eb21d3c6708db10056023491787a099eb05a40b18ce099e714b41c383910a5e4dbc14c918c99e3341c678852d04461d5464b4cf184461d646464ca58cd2100c1118d070ed616dc1ca85af0b5206c46528c850e1e337e3a78c98994b329466f8d8d0df6365266fcca51a0e19a4201876b0b6e0e542d785a903621c3c66f86fb2b71337e3a78fd4994b341c0018cdf00ee32942d786690362100c2d4876b0b6e0e54387874f2b4236c266fc1f71a0e56a433580031aa2015c3a78d930d12363c678887d11021fa43d281e110f60bb466191cd1b1211b40b484e923b6337c654825f0146428a678d34b08da1d546c4852d1b2132962b08475225521e63a395ad0a5a35ba385c68f0e75000e11181f70ed20e341c88321044a000c6408d4d1ad233bc02b86730e1635c443c8ca51ac249544408cf10f4a358c3f6868f02be1d142af8d6699e319cc02b887d11021fa48a787a523a210c409c87ec994b088c64082251ad221e4339805703ee1dac2db83950b5e16a40d884030cd256a438786891ac635b4678887d11021fa48a787a523a210c476192570272359c27591db1aca49946524cf1844632041128d6910f207dc3b4876719e635bc67881c529f133ce33986450d3933c62d781b1080616a43b585b7072a19a43878d632606336c01588310a5a359a43cc46508b235846b1868f2b511c2e11180031902353402b8cef044a35a40fb8387072246b43f787a505321c2c23684651ace3584297955723191c2e3a38d6f2606336c01592088ad312e48a84003844a07dc00185690e16355467a805722ce05743f787a510f235ec017808d19db117c6ce888d8e0a36f243cc2250e961d446dc852d1b511c2e3a780028ad30894111874f1921000e1128391071a0c8411181f70ed2000c2b494ad193115a6202876b0b6e1da41ca85af0b5206c43858d5519da357402a815d0d1e1c3cad487450cce353c2af8d5b0fda354c2b487a28e17015c178868f1b7633ec385815d0fde1e943f68d83111a11b46d8852d2b811fb6232922485e3015c202876b0ed206c4ad4863f0cce0bc4ae087450abe1da42d785b50e7a15aa178c2f10ed233d46dd8d7b1b7205743a2802f011a157c3d18da90ad344248ea42f18ed20bc46dd8d7b0e8a118c2af8da885e31da423684651b0609f46bc4003844a0e441c68321044607dc3b485692b52000cae395c52b3a570c3a295a30a8a0bc422c84651ae90bc611195cb1909000e6f7876900061cf464c400385e2) (ReplayFast.packedGroup 6 0x36d210ac2f5042a15aa2b7c06d0add085669381b10ed21dac202868b042a18fa2b7c483013115ae17a84050ed61da40d88c91192a1a2c31f866708fb325c3a38753193233ec64642f580a6000c35382f51922320c321866d096611f46388efd247a209441488870d7a03dc639856b18fe09fc88b456b99060fec0d782010f1e320438b8ce688fb014c64184b30db613dc925800307260e347fb86770c46199c6398c9709de1d4c646847d223201e463f828917c111f62af922e85eb0bd4311843f05ea199c2da85a9090614e217ac2f50082000c0e7825f09ce06c442d80410006073c12285af080a06c42d4876b0b6e0e54387864300da014c25991e9111220b491e8ebf196e00e43a69167193a120c90042f58082014c3538699000635ec32684b3042a073c7fb82451b2632ba10ac06d0c46199c9208cdc80a7014c8d884e7042a362c2739264842b014c16f8d2080a746c402982151afe1bb46c2421580a646c410a8b03242a32543768c9a842b014c8d8821509ce47546c7421580a646c46e08699000608542ae86f11b860bd46ac934b10fe4424abc42f5a3de0c4c41742f18406015c8ae421580a646c42b586f108f61a5c34c8003071a0e446b6820b042a11f48ec832119ee35645ae82f505e115ae02991b10de236b43ac8d6c842b1a3cad34053a36215ac58182150cda3704321869900061d9c2b7862122121c2c029857308f6341c1058b6d0e0a21e4017856926d21aec5a2825f1971014e6e0864309ce1a640d8875b04161a7443e88810fd21e940298d810cce428c67c8d791a9d014e3218699005e15a49b480531b5e199c65540538d3200bc9b484b1041605a441193490fda014c63a8cb50cee333263ac0030362199c928929e8eb7000c6b08d671ade208c9288cda8e1746c42b5875a8c4319b43218699036221fc34e934b0416353485186671ade1d4c8db847b1acd15be6e086430d3232042b7887f0d3a1d543a78759192e5244646456f990637043218699000644242b48c711fee1d64310456b960608546e086430d32000c670887f10fa44243f4855d0ad61c2c6418c970ad215bc6388cbf18e91c2e2ae91091b82190c34c80030e1621ec6a78d5b0ad215bc6518cd9197f097caca470b9b821b6c884870b0cda190c34c8cbf0406015c0f082ed1aa132fe6a78cbf0ad201cc8bc8ca28e17190c34c8393071a09b4144880d1a9e15a40178ca30e164da26a8d1091b821a646a88cf12af2360a670c55d080a370434c876b0b6e0e542d785a9036235446c4875319c21c3c67d934f1aa64d2c31089469b13325c6e4934b269e356a6a8c55d0d2e1c146e54b0389ce344a10ac4e7242a085424a8d8916061d646b14b0389ce02743a98d90842b010436d869900060e4c2d7838d042a508c04b8d5119860a24034827117ba06ac06f8b02a42b000c23f456b800616bc2da869323de01e490a83132252446423d856a8c43323423d8620a53f428c66c52259b7e1d1c67d8fd49b831bf43828dc088ff11fc7fa485b90b633e28d8c4e71b0e0b7c6ce900309ce361c16f8d9d080a1dac2db83950b5e16a40d886670e1e1574adf50fb8ed61d9ca9650039b421d1c3a98da319f636626c9c6bf0ad1139e6c984e71a2d364e6c986ef1a751b9e140868d0dcd3b069258d549b27349c273924b1aaa13ac68784e7249634942598c5899c7310c4e18ce29aab1dac3b3866304c21b62677c6e71afd017e02f84ed24ad33b675f90fb0ce24952671c69f0c7d15a601a856889cf139c2b98d7709ce15cc66ec5b50b5214e25bac7530eb235ba273cced09ce4d0c3adc7050eaa35ca273d343244a1c0c34c8003071a0e4466e8d7b1b5235a46dc8dbb24a2338c01c8cef1b6a193490e8825229e139c3ad8d5503fe4584648854523611d6e33387690d321dac0d886911b264c0c31f858b02c6231a273ccdd0e0636e43b38667244a33bc6da800324a235ec2db83870b523fdc65784e7032a12e45ba8a910eb64a7c85e4cef8df236f266eccdd0c8e190c6be86f91b093376760887f110244243d290031a564d0c34c800324a233bc9b28d6119ba2dbc24a8c8300b200ac0b1808ca6cb000c9288699243a337c01c93fd18e932ae00185b70b5e16a42da86fd19553b06801867126861a649b2869d19df000c92886712686489434c94911ae2358466d8039243a20948a7949f1d82364c677854500c610c2a4fc671084e1a64001838d072256c46a684310406151464091b18e7e46c419054918416080468093038006494433386990ed61da40d89303193231d476086911b2631dc31f858b02b2231a9b2c6991ade1a741058201192e4c0c6ad5343a44a33849b29342a69f1da4348934ea6cb1c142ae85a90b6a1504381869900061da48f882d5252a1904311866306ca1cec189854527fa4d946bd8c911b6a355401791611066442412f9151097232ba9fec49501354d9664d8d5f040608929a1c5a90b6a157429c4cab9b563fdc655522599da1c0c3829224a607125410a51b1808212548d852258e56372c2ae95b8a3e3012c8f851678e8e400e6bb8dae9b9736f43a38dca9af307fc8b34d7780064944a4f4cab897232aa34cc4451af24894801913b0d3235dc37f95c89aef4c0c229844d1aed4c0e644844719051a666bc8445200644ec34c9225190a35d422f8d8724cb))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0485e93550072134c38a86b10d9220942b9858b10be232c4e2897f2186045c9c080af022a22c41fc93a30162255c3c6956f00fe04dca5889388ceb02ec94d452984ea100c7ca852904ea1bd434585c927021f24433852b8bfe178caba88ce8a5302bc33a86f9017602e413a86f50d161c242e982750dea1a2c38489bf0806255c38588670d9212542c5852b119627142f0870f0a524e5c49c956f12fd1c3e0428dfe8e1718042c288ca8e131c2408a90c30f921f4443388ad0c0242f42b9871504f11c2620184090e1222ac42286010ae614ea384c403081242f438a85408deb1bd433a84030c12183c6878d0b21951a2e34585c90eda18a431d84030e1e00a442f8729115614fc852811521851a2e13a876d0c5218ec345870f00521c64394817f0046004420188d1023204bc78546f588063e52345c4030d163e5213ac275137d12d63068607219509d613a84b50b1e27ba25ac2750ae6172437a870910ce12d237ac2750b921c2c43386f48e1713dc20187c9270202bc45193550d62138c4e646f58ae612d62c5870b0bf909d634a84f708061bd40bf876d0c52008c00c80110c76007c13a89c7096a1c3c06780bb00521c643948e868e1f00a44c3470b8bc617844e94709875a1f24451945527011bd627b82750dcf140428389c28d931f2445193af218512d625a84b3284d1a5620184090b961a5429d86998e2a0454a0d469588061024abf460b8c2234dc30886050c1634ec865468b8c2219d233bc0af284d19d62018f9e84eb101c20184090ba614e4a5984e10e2a1ac405782748cd71014201846908ae414a333c4eb03fd19068b280ec861709c44b7430586160c122b4c6490d39159e1d8939289a719342b442f385e63efc7d884511f4512de25b8f210a963eb225bc5490a8e3caa18ec53b258a14f217aceb91ebd0bce1798fb308aa3e82179c467089e3e9216fc5cb0c2908564ea891d01c625c20ffc447238247aa029c5cf2ae1000e17a821503fe366402995a90006167c1798d6505ae36843a9874905bd0bce3a8875905bf368c3418d9c83ff000c029859f0cd207fc16b82df05e644ec45287050dea0c72179c05303fe0b7c001859f05ae4944ad486990916122423984b700a6122416f870505e512de66d8d691902358cad086911a9a13a410184b6863b35cc179c7591b790b7e17a87051b6507fe17a800300a619a42d485b503fe47c429e41ff85ea014c0ff848905be47146b442df80a607fc24482f505e60bd416f42f38eaa2dd46d742df8c8236e20ffc2f503fe199c16f800301360bd434c920b041628840b48cf485bf1c146b941ff8006014c269809b05ea56a4335869905be1a04341868703fe32046b18d6b1ace35b46b88d4d07fa1a9c18e81af106635bc325870910e907fe1c8838d0d061a1c19182f303fe2dba179c5af0b6a159c63f8c99190a32341798547183107fe343868303fe354c3a88d5c8ccf36e46b486418eae36a217ac2f50c431c1469d42f58006014c7fc90050b1e0bd22b5c3ad2595157e23c9268842b000c0299363042a349225bc7a12b161e9a1cac4ed09d6332a10ac21509ee014cad486690d32000c3b5876903624014ac38dcd072a124416f8681190a31c464a84b709d6338a1cac05309ee401410a8395091e31ea1cac00300a63fe414d84f70d621dac2d785a9072a1b9c2af439589ee014c0018ff905361ac4ad483950d121c1c273c5af0b5256ba1cac05309ce0e54ad486950dde56e46de439580a613dc80282150cd2100c3b585b7072a16bc2d481b10e1e11d423c8c8d09ce568464842158d6213dc02995a900063fe42d785a900f60854802829b0d3e128c345855fab5e1c1a2aed1f12409139e0298669009e000c2d485b526b1085610a858f00a6000c7fc82f585361b0a115cdc709d6365210ac4f7200a014e34c80030362014c27b924b042a01ec58182df04560bd488b869300f2428c320866721ee09fc8db9119094a157c2b984e7128e12cc2ae856b1b8613bc666456b8ad613bc417456b8e8e333a2aecb71010a2992273cd7b1b7236dc6638dbb07f600bc25991510d4e19d42778709105a270442e42f585ea2c0c16f821500a613dc92580f901f6331c33b8cae85eb08ac10a805309ee492c34c80030ed6190c17a8d4f04064d2c178887d04da1fa427384b7194e3fdc33b8623198221ec67744e796060b7c10a807b00a613dc925869900062d9c2528573128d0bd6029822b1606085434c91ad221221fc9a582f5041633cc6a642f58d3208541158053235a442443f934b24aa19b46af86ef1ab108ae2b58053045635f425a8cb1042a13dc92580f90cee3322115cb0305be014c27b924b05ea085403d8b0305be014c27b822b094a492c0018b771606085402984f72496082c6aa8d6b0aba4892115cb0305be085402984f724961a640018b671aaa36d410191b71aad085610a84e705be321411582451aea197402984f724961a640018d551fee3634654864d096615a4414888723d21bac6c7421589ce0854689456f89de330a2b5c05309ee3b0210ac05309ee492c10a856b0ade3554649456f8ade101402984f724961da40d88d770c421d4c3a68dbf1b9243ec34786c88c4310143b585b7072a16bc2d481b11b5636bc33187470e1e36c22b7c041000615ba2b5c21500a613dc92582f59aaa) (ReplayFast.packedGroup 6 0x49247ae8c97126a21e44d846e78c1e12d4202840320ea4184844844b0d1726bc4a98011003e0344745460f826e1ac4345860f0f0a1c1a307c68b096a0064008860f053a025c64b468b896a18c4314829d0d4919662ea92f6896b12d43148405003200442018659093e1a8c0e78f5d12920a5438091431c9e07ec81546598022006414e8092896b03cc37389ee87a312d41e8460f935e254c35d89b887a310141e8860f0e0a3652307c3d10c1e1c14668460f93be13c409b8d2687a304dc20283d11b3e361c25a8cc509e2277a25ac6370c5218c431d801f09690f4631b86290c6218ec00f89df07a212d614a864087a304dc1ca896e81e703cc3c384b481e7172c079415588a211ac71a40f38d9233042f685b10c1e12d402983b30f4e1d9c31886290046006400880f302aa0d5c1ad814d03a207cc2c7865901321a2c49a88c7122226d4ac981351e4d0556318863b0e7626647f040f3998217b425a83b30f4e18c431d83f707a20f3c3a28999004600640aa8631224a007c0798137080a3cac7d68fd91d5e2f2c7bd4cc18c1e186265fc29d012d32e62778fa8996f13c4662496f826e10146c7856f1b0d2466278891901ba25ba658c3d7034d1bb63c1822727a904de376813693633a0c0fe8e88826f32c44f786c9136204da4e1c9cd017623ea4d8c9cd09f6277a281ccb71386140c4d84cb789f213f44d74cb5a0ca41e42268e4e99631bbc37689cd196213e44ef4cb18de23ef263ac5e313bd21ee43d93388ddb101c20186ed0de21ba4a9346ed99521fb43768c74995f4a1c29892fe93cf0f141f2499993321cd44f34caba41220e2654c9f500fe23ea653c3cd033f43640cf4ca387421e4a64ed55511ab42cc9a0468b8d1610142018f951f42112c7d948b591aa01fc45a4c9b8b860e7cac84c97880a100c64b930b0896116471b4c97880a100c829866b20e53236421886a99034bfc2988fc88987130c1f14c75a6f651c260cc4f90bfd2f86956886696eb170c6744b6d851e4f025b3c6cf25bd0c2e31884050032004420186f7053a0a5404981f1093e1644185956096bb0d5c1fb4b45823205b2581c3cd29d5274e858941c92ff1e1496f86d12ad617741df897e938f43d439449c5a50e1bec3c049878bba0efc96f8227130d27061de92b48fdb17643f649878da24e524bfc01f2729229e1a387190742217c45388ad06e24ec24abc5d5128f1e1449cc6d125ed2476860934091d30efc0ca42e5875e0b92204c40308121c942ea854091a30e8496648cf88061024465c5d50a7522c63b381770bba432a444d0d703090b96153835705c922061538357079e0c8243dc84b0c0121e647489af017e254a42dce1103f63df2417cfc51f0a0aec7af4823a8e6561207fc13102ae06ac06b80fe8fdb101c20193008d931b24288861b0f0612d23d3c5cf0ece101c20487a6896b12d44fa47a782f21e9a387c0e11cc11c3625b8f248d930c2c4df452987a61c32185c52906161c3c3f687010d911fb638285288e1f0c2c22d8461089214a420287010e0a41ca294c70f061614a420182310fda112422a906c8fdb1014201905b08c242023adc5ef0ba2185a364c40508061b2482b846720a51b2622a844f20bd0c2e29484030e1e1d6c18582310d911dae2e785ed0c250c2e387852904621c14848875b0896100c294870f0ed63b4c222801124861bc4149902520d213c418547a78bde16ea3b5c0190e1e007c14980ec8eb7101420190550e1e14a4118907b08ba41c4382907e8e1f004400c8445012e14a2364c6c920ba112c84246c988a2111c83345298806101436485290df21bfc83546f9aa5e115c236846320ad1b2629486c90dfe1c3c20284030df21a5622484551c7514a629486948ea300ec8aa470f880a100ca98470b88061024a194709a37e10ca37cce350deb118472146c9880a100c8354695880a100c34a8e391c82111c7234695880a100c34a845308be415234ac4050806417422690708c1b0f6485c44b58c1e12d430d860b8c16163c4df44b580fe182c306860f0d2a12d430586c88d7f1a9c35f46c9937e1014201870109351a56307860b080a16bc69d8d131a2e1bbc69384eb232e26c2307c5110c1626fa306c17711d214442d891968c17101420186950c1a182c68d8d11088e04da306c4051a26112c22386f91a41182e3058695080e102430786c90c0e18342dd46c9880a1b2437c82f28c1f101c20486090c1e16ea305c695080a3ebc3058449026e3f2234ac6f5080a100c6878f9f1f26342c22784b51f2d01fe03f8445080a100c34a86f90e123e4c7cc84590e1637fa384c07f0e12112c34a86f9088a1134703870b8032004404a470980fe1a5437c8445080a00640088fa508ca025470046f98e021c0c7de46c988b6111c7d1469580fe1a2c380860a8d171014201868b1f2611447cc468b888e11747d2460b880a100c7cf84471f5d14a629484050806182a335c4652909182e3058e35089e38da305c45b089238fa294c4630cd50fe615383b525a509d687886ca826f182c68a8d17096a3ef203fc9bf00fe163c34a407f93de09d42e4852b026e01fc20188670f92228c8619381217a4d5408a80af0e2a1ac4a2441378a5204dc43387c911464e0425c9354826f09d42e4852a80ff09d43858529137e1724201886710d21f24451821b2186)) (q (ReplayFast.packedGroup 6 0x9f4acf41dd8722456434b87ed0a5a010c1c6914b0642567c0ee8225013507768d5873e83b302b410e84e70d2e000469d800303b208d40ee8225853a1d0a0eec1dd0006184468b8d0119fe341c324874f1a660ca46899357044a1a2469341d98002139c11d80ad815a00041c68391064a000421783931a76139c10e844303b216a46e2959e8b53000c1c8838705c233ac5258c7b02ae3352221c00307220e1c17091b70d2e1da43b387050e5214b432f91a30006344c67f8c7b1a1e345c692802d19d910be00084e7043a14c48e64393815a34ec00084e7236e0e4c382915887270e341c8832580d608642218324815b34ec00084e7043a46dc0d98697072616dc1c885b5050209fc382867b00d60864a2292010b5202b421787ec8cf7456434b80031a26349c65e91a309e20a4c5b445a980060e1c1c8806b0432480417085a91a0e33fc15c8cd4885f00449168043085d16a66008d131a4e13c465e43258cf60c940f6447d800633fa17dc6430add0af6324856e84772dbc0eec0030476077469f423b8006081c1008d3c843b139c0008d1f0eb2341a0eec20703fa35320ecc00303b234fc6a482bd19ad076667282bb057e336a000cd3b0e0a34ec00184e70002192432186a88003000469d821d08fa139c0ee81d91a020bb4001823b05f621fc43e9139229e0fd436f85a91a951b7e0018cf10e7e15148b08d430b5300b489b81c085f719cc34e423b89ce087423e800103ba3404339823b05f321fc34e423b85f60be4273821d1a0219cc0d7823b10e90bee23e89bc85f30874273800103ba1cbc0ec423b9a76087423e84e7000207740ec8d0105f20bec19687630ece314c5b783f518660e841f088171032228c11d8299175108ee11d86b329b6203a0eec0030406082469e41d98002139c23e8d3b043a1bbc00181dd1a8e3564339805703b1077600084e708fa34ec001866d0b52015c0f081dd0fd221f49a586a98df635122d4c21d1a01077633681d983c21fa443e8568800300442d484e708fa34ec10e86ef00061d8c6448c7f192a31f463786730c9207f42b4935710fe21f4642910922721fa4445856f18e601cc3d380af0146216c00080610382020463b8565193207640ee8c1d04da45dc0a486fb0882324c31991eb1e36012464141d98746076417d82a30dbe1aa4353926290b7000c63e81fd0ce615a443f91390f4e01cc324921922b91e9e0018c7d18e206fc37d8c928b53139c23e821d000608b46808cff03fa2dba2b7c27100ba4572273c7a71a4111f63d38d211a7611f41fa84e688fb471c23e852d0ade11ac22e8c828adf3294644447da2b211f42359002872b0df440c421d9a761bbc3d3821d236e0e546ce8db710b6362a1cac7a7236e085c10e8003072a3d746c38d9f16de08246448879196e312a1cac7a7236e085c10e856f0b52223490f83951895223662584eb192a03ec65945a9800616dc2d785a90b6a32146a0820916dd15be6258879072a15bc6c7487980d6491c44e485b89d6312a10ec21d236e1fb6ada888c843b46dc3f6804304391fb68ac8d9d1922114c6c547a78e0234ea3a2c03f22951c2e1bf819087cf14041f346e7878e0e7c2e19409030d1b261a28c9c8d17145c2c4853883130eb405f81888c1f3c7c6fe81571dd9182e7158e2f08a238b2204c409143e0d1c50d4409869a0d4c5aa4407801a46ba201c54f1f45060e1a384c280330e7ca374011802227bc30586c88023183c00c89ad002223ec0c188dd13ea0d4c2e0953f0d15060e45885df030621c44108cad11b9060e2fe86010b7e13dc3f689cc80ff3edc3738fa080471704651401182fe004403f8744802315cc0088585116900460118011119e1c2c392812e80ff006403f85c310ce1f24987840312a223144d2933912f21024a4b81150dae060c4ce44038b86219c3e4839f030e02bc0bf8407080632a495789c28e8b170c34547239d1e219a31dc39b068a0f8a314c3a1233d14ae0428102880b525c3588722803f0f3c00f430b86ae3b8213ccf7b1fb209c4757401985360062079c7b30bf5006600c80f313de170c13c88670f924c3c4b1427981e627bc18584f70a5504de3e488672ae9006600c88fa803f0d5c8e540198032175c1d8801f27a900662eb83b1061613dc07989ef0c520064008863b1126064487a80af022a074c14e8093026e25fc28686ff0e5209e42b984050c0221ac43487af04361d148d1832d298a4c644634745925a1c644a146379c3a07ec104902e87a3216c7b541378bae224c0bb83d1219618dc00c801f052a090c09b83b102ee0f4c2f8948d28f218c608783968c1f161446e44b59ce23d6c1268fa6880b1c147ef41378c6218dc31d862929de04dc2028fdb1f5e2464758430b8c1e12d4203912f0c1e1d142b980f3096a101c2018011003e0334a9386290b1643d40e9830a8e8b101400c84030936127435184128dcf13c4751468b98ea17f2307c68b137e12d40088403003e033427180f313de00640088509197e183a345c4b5137e101c20195270762176c07989ef003206448f985090c1f10142018c970de632d2281c5850bf912d607989ef096a140c25a86310c521b9c35286e70462100c307874520c2101483a84b51c96113434547458dee1b9e25a86370c52008c00c8011003e1b9c36c829d052a25fc97680d1012e) (ReplayFast.packedGroup 6 0xec414f4c0181ba266e07089168733005c00e80ec857b23241cc819729820af44cd8e9d16d303744b9499b91920e644af8197298202bc0d8822d1fd61bf4382899b0db125f62f285eb18c50e66464895f017202f40578017003a25f4076892302f24f048c885a30b5e177c873839911ee02bc87c8893135227c44ed897313d60f1428085c10f81266e07a8e1092fb0dfc1eb88df26fa244a464c293092e2512374c1351d251b6674c824d1d5112d6712836a88230f5c9198322857b0af44af42fb82c2381215ec32d092e02bc0d981b5036e06c405e80b905f60c8c19082bd0db212d4374824d19fe1042374c0af036a06dc6928411872e3fec20844b5836202bc0078017012a159425a86e9049a382407d8fb50e062322374c1b11bf203ec7ae87032a4a1ba47b048c9aa4a3f2c374c45912651b6667e824d1a45104647588c9076e0ec44be834513350af624b82bd16d2003c00b8093012a02e405e80af0c7218cc315863d0362007435182930dd21bec5e586d90822190474c46d9802e00740768ea6882311143248c0110fe442420886d898031a743368fda97971b3c87c88ea8db318e431586d9002e007420b80ed1d3d2da65b480fb0df638425b4c6fd0df63ef215ec0af001e005c0d880d701ee03d45b486b11796025404982bd0dfa3d725e5c6fd1fd52da6007801703622da404995831bf12da6007801703622da41268df91eba0254118849523e92da600780171c123ed404a8231092a3f2c3ac8fc085f702f424b837f179603dc07a89370366003c00b81b116d23d546fc8f5d0462025437e86f11ec211147b182fb1ec92da61268b68926f02bc50d937d126d2da60d9800f002e06c415e809516d208d215ec1b3088a1a8c15e8f771f963ed4324856f0de23f4a15ec6fd0dd23dc47d982bd1f6d2f2e1eb83d529820f3c0d9800f002e06c474c8e9b049a3aa414f8bcb0dfa1ba4a928ea71d463aac04a864926b64d5c74f84791d412f2e1ea94c10dee3aa25b4c6f71c11125e5b4849693df0f3c1d890e6892f125c4f78a4b83ee06cc0078017036230024f7c0bd03ee003c00b8093149631bc1e783ef13de021463d8c7921cd27be05789ef2202232224bc1f7001e005c5e58497012622e40428c7b18f231cc5258c6e98e70f3c638c3ef21cd31be0fb83689803024cac24bcba66207dc31981b3001e005c0d880931172021454d87030dd644644ac8e031c1613ac7004b6983ee06cc00780170362024ca39449783ee02bc0d9800f002e06c400e86e12b0a025c24b80eb2041292e5b481f7001e005c0498a4b1c212da6057808513de22e41db8193017a176c4644a4b836606c43808a9a9437249c05c88e093eb007400b800f036a16d406681b3036239b47348e6b193e0d6487380930772373c0fd8941124e4f4447049ef916602e445c42ff85460bfa4efc1e51dc1273605e80bb153d272634a8e349387004c00480ce8c63272486140a987a617bca3e958d261205e43b383b325d61e1c1fb80a90c6126fe9a9819c9373172c20b91130b1e16cc29d49b58b8e02ec91049b1878e501ca0e49af87b24642453c115114d26b69dc8501287d26962ba899d8a1218024ccc5bf0a0e56424bfc1350af23f8a4bcc6bb11f525be1ec88b092c704c40cc4953a1663dba4a8c0951bf925263d98102928715e42fe49118762174479f8911032124d685c947d08fd24b62bc9388923310a42374911ab1a1e9c98448fb87424b241f248dd822a1f2486148cf82e21f0c1f148c7a7c20412462d0b1213d22d61cd85c9291d22c62f791910022069a44ec3c7111b52840ce488b86a60e8464e48798f92228c86190c70ee1216e18893bc8fdb00b40fd805726ba07820eec64703ba3d623d3c0a3008a00423b4d0b906fe064a3b1d3cf261d1d3e2e785ef077e064479f93372322069c05180108e8704641a293cf03011cbe039912a8e3b3eec75780f91c1d1b8e07e83e9030d028686180a127011b7e20d80c709c11b1e2f692448d1b1a34140830503dd1aae323866d0972404a354c6ab014e12ba008c0112175159e00885668cf700449fb465f802250aa31fc01127d916d600895108b530044a06455d802244fa273c01127e10906008824088ff00449c9444380224daa217c0110dc5051e00881468727004499a439180221b1a194c0110e390c96008911e85af004478e427d802218fa012c011004908ee1329174844b44a431684ae824b049476f84ed20f9049627584ef1dad026689d84ad098a13342cf827d024a477c04c8e012276133473884c501f63e82092c099227612b426284cd0b3e08940929141064a44ec26284cd0651089604c85ad2276131416f84cd0b7216cc2cf8003240a0b5c1928ffd293a5464a8d8b6b0b0e288a04cd13b0b66013c334823b013208940368fa30eb23e9211dd13b098a133402792031f4239c404b8067047509f61c8922d055209f48a04391a27612b426284cd0b3e0c94adb82a922820ca60398fea864b3e8473880fb1c0109f603680671f4239c411dc0f71d4108960368f81013a157210ed1c71f050776036923e83b3088c23f40ad815a38042248dfe815b118c22b8f92800334ec00084e7043a02b40ec870503ba56dc0ee838d07220c8413e82250a5a08ec6d1845d1b0508ee11d845d2b7908ee29695ba844b07741c683910642))) (q (q (ReplayFast.packedGroup 6 0x6c400e81dd04b2033406885db03b6162c20b92aa83b7020c010801703b60b740a642f382ee1d9c1df90e685bb06dc0d9841083b7020c02e81b1036606dc190918107ae076a12cce69057639b211acc01046a240a0eec5f30159076ea6081db16d2077211ac0df12d907760d8808300ba06cc0db91812982076c4cd890283b73a7415d8e98815b017438a8083048206cc0db81b1015a0c848c083d72a8653042da88c9131502b60d882410366020c11a805d03ee0af400b82ed015a39a47358e6d1b9e194c15d802d03821f7c3f387e90f4a47446bc8e711cfe09642b28e75088a4d22056c241010601740d881b3046a1c540078017003a0334068865f0bb61a8c0d881b3046a1c540db870305261bdc3808779015a0c8c1eb94c10e3a1d2c7c840ad83b618e4319862b0c7a00742b286411f5e159431580ad03ba25949e6898083bb1c540d8882f0e32158c4f0842913ad076e4bd8719136d02b60568457089e2294701405d8106090415e82ed05e60b741eb83d529820dfc0fb800f003a0e6429885370fca11142b682310a72451402e8e7701a214340ed849a80bb111429c805d03ba126c378852505e914e60d9853883b714dc0d8914500ba07747b08f9926f21fac60081da83bb18cc0d8867303c21fa443e869d0ad207722b6c1b3036215b23f2c62b0366003c31e81b1003a17cc11a85b50e061ca47f590f5019917ce0078017012916d60d9800f0362007411a87030dee1c047f592df019915b635182348a733db47b987591ee91496324856f1f161d647e142f583620bd21ccd4c10c56003c31e81b703620074170872925fe03347348e6d1cc2399415c852485bb0bcc041824103ee0af40d9800f036e06c400e82ed06460c841cc80cd1cd239ac73682dd0a6214b47328e6f1cce195480687df0fce1fa441691d1243a39c4222856485bb0af4007801d05e60e640668c9f036a328404181b703660c841cb8e6d036239a473a82dd1cca0ae40b388bb116622e4392941711a50b7616e9198873306cc04181b7064618ac31e83990ece271a1ccc1770c56003c0da8017036e00742da8397077e461a179c00f003a0af473e80cd01a21f9400e800f0106005c15e8e7d019a197c695892b1f1a0bcc1cc83d529823ab429283472a262432292c90501ba25921ccc2f3003a003c00b865f1a5624ac0d88f671f1a34a40d981b5036e0c841cb813103163bdc15c894d12ee262448283c7294e519440b859324b10bce00e800f002e197c695892b03623d9c7c68d29036a06dc1eb839703163bdc15c897706a622ea041c24103ee0af431581b3001e18f400e82ed06b2020c068853905e61ca47bc822f045a3f34706867300ae07843f5910907321494756439985260e62292c0f91f7208bc26a8fcd19be3e6a179c00f003a0bb415e824106b2020c06680d10bb605dc0da876725fe0efc873918507ae0c3447089270ada24dc29286cf22160bcc10f85bb0c1217ca179c0170c66110411782f3137524de007801d019a1f94068456d8c66005c894856c924f4bfc29887e491c3003c00e80cd25fe034420b87e50a6208bc28680171132129229cc00f003a0bb415e824106b2020c06680d10e2a14e43f2c3bf187914fe0bb8115031605c410d90e710360f041ef453984820d644938715001e007417682bd06b6020c06680d10bb605dc0bf832d03ee06d4464897713120dac40d881f0436211429f81150316515c4bd84170a721f942c7858b130a23844c147e59a3e08bc8c290e11f8d14e62b9857f0a72145c4c1453f8e2a003c00b81b10a7e25ec04385872a7202546fc8de9006e4c9c08487e5023f1edc08f453f882e4ccc29f89830b1e2614470c5c12ac9232638c89f08107238487c862b0c7a1ca473e8927126e2324041822d1b9d24de0d98e6b036239a40fb82bf1cca08bc1168e771b9e19cc3a98057010e078473a87eb0a5e4de4737492791761c6446948e1836639ac0d88e6903ee003c010812f1cca00dc46482bf1cfa08bc1168e771b9e19cc02b81e10fd61fbc88487a519be13a4737852d1ce923260d98e6b036239a40fb822f045a39dc6e786490ce6015c9d64497929a22e408c88e284830af40d9800f002e06c400e8241124e23240668e69092e39aa464c2bd04822384493800f036a005c00e88c9053e0f5445c8093010a31bc63d85b491c3249c3338a4b124e06cc00b81b111c124ae0bb89ee8483251412082bd0cce06cc00b81b11496238620994728ccf06cc0d88e691cd607e47364241857a06cc0078017036224dc7348e6b0482125e0fe81fb1cee373c2428f350e061bdc3758e711cde39cc73c86671cf5090615e8937193e328424b832d0c6618ac31e81b712520f54120892b076624c487c88e11d021d8c3c185c3127924ae24b892907aa0af449b8ca1065a24ac1ab89f5126124ae15e893712562504315863d0e521c6473e4937801e007406688c9126e0edc1b44937801e007406688c902ee18cc31581b3002e18f40db81b1128a0a7c1ea824119fe34040fd889918f523260bb862b0366003c0da80170c7a06dc0d888c8892f0af431581b3001e06d400b863d036e06c400e826d092e03340bb91fb11930f3c1d88357072e024c3b38cff1a0231ec39481fb1a5624ac38c8940892f328464f8c73053d0af624b895f017a232415e8a1b126e) (ReplayFast.packedGroup 6 0x1042658fd5130a123c24a8f9d1f7612cc3aa8fdd24a2401c16d82cd1df2511c01c82451d7e441449849858eb23f1a169cfc703ee34bc69987590ea63f847c78fdd013a3da40fe8f7b130a0b4c8e449858d2e1c1424d49838e0a3f824c0c22d12f71d647c749778f4e3be24b9c16502be3be43d38f2a92e3142ca59496d877e54ea268c4d1098a14742dd400d801a00240a8496b96b22a545c28b81144a25a699c884b1259257e1cf879292b70d1c0ee494f873e205c40c90b10f92427c0ad8184926f140449b46418ba6190236fc5db0dbd1b261cd86c88313171c0c4493d8072105234ac4570d2924e610591ce9263190c8f4466b88ba19aa493c5cb25ad1d3e01f8fee8d8f162436342f385e61d3a185c3cf06151a2e2e5868a80bf114402f46d58bb21b52354c4cf0d5109461d18250922f51f486846918d224f72489d3bf28c123f61e293e891eb0d0495248ef8bce507a473c3ab2739239600190168427000c109471380063862157c2af0e251b661a387208be717045c344c38b0a4c720eec4c30bf9033e3b394d68107020c06789a88107020c0ee40d9865e0a8ca71408381b20bcc1e090f9015e020c4d689da810717cc041850113b5187e86f8f7a810703641df85dd036606c400e808327aa49b4380870505324f6c4a2408381b243e405782f30782020c856895f294e20743d7896a8be7036417983d9124508561cf83c70bca326c1f280f727fd077604189ea81b30364147808311ce003c00e80cd036223d4014898512b602e47348293037624f206cc0cf01061d9c0d9800f036a06dc00e80d902f2077405780cd042a0ef41cb83c107ae25cc4b88029132624f44d183612831077606780830be601740ee861f0db2178c070896911ca259c1e189268db3267c4ac88ef13220f0c2e190a68c3f25c407089d483bb17cc00b801d0c3e07740768e608c3f17cc00b81b1003a1b3c0768ea91d323984126895e81b31db40d894c101b207dc10a85f311fa077425886cf046a3a6475486d9037e4f1c30f48fd81b20854a6082351cc10856007801d0532033206cc0cf0106244c05780d90e021c1447b8215126223f41e3894e842b53040d981b127b24f6c10a8501133e1b9c48b4913819e0a7c2f9c1b503620ef4368826a819f020c3b3800f036a06dc00e83b30be655ac14a94c112720a6c06781dd053a327c730839712260fac333893d125225b447e49398f0a55ac1d985dd12724f524b9c9a911ee23a42e1922092db141c48e496b93d6276c4b989558a0252624a7c93d11fa26b449d493781c22dd2493c5c3073e1f04853850112b1239e4af88f72642276a3a1c8e70172253a376c3bf0bba271226bc3a509ad020e00e85cf01060efc96086ec83bb249c0ee449787aa0caa1edc39f0e85020e4aa92c1126e003c01081b100ba0f6c4b5812f01060d8c7368eed092e02e4a8e80bd17950f6e960805d0f06173c0078017003a0dfc88586fd0c3217bc07583db1fd60a4c049496b8f06173c3b3800f036a005c00e83b90c7e442c2d886fd0c31255649b800f002e007497582950be61bf4074829d01263faa4a0c3eb1d3917ce0bc87670be524de007801d25820332495cf950cd63eca48ec74b01ba4362475c39912891ca61cf85c7030909661d685c12b020afca324019803223dc49589f1123a1ca412c93d112bd096647481b3036223ac1bf948304b22372394c0190c56003c010863d0e51247600c862b001e008431e872913e224ac48e88f684b30f0c12c81491329226e40c8715113520be38a882e8e531ca409790b692570cb447b839f12561c544f888bb078a4f444b9828f12bd24ae196801911ee42dc08a89f1279e430a44dc7c9113523762e4839f07ca2374a324927817202ec4aa491392d60374489491d876a23aa486c1b7036247fa482c35913bd237638a881911ba0b9a475c1b70362238e171869905c123661e194952745006647b80190c7a18cc39d89f113c6238c1a988d891c717240da81b127a2257c47587c911464e049aa885f015e1ac4471898a91d70e7c0d981b70f7e20641f183c106460cac46c8131059e15fc0b7898b010a0d644a240198c7a18cc39d88f7073e06dc0d889f113c6265447485c907861cd400c92210ad622ec40c87150e321f244c590c3022a0ba41da895f049a3da2474c33b1329238e1da826a91c317041d08347123a217a469d1032ac923262bb8fe29187163430d48c18b824fd245dd4bb07c522e62bf87350eb922ce45192fc91530f1c1e18908913b17942c285c10bf9226e861882f822a42da120c57f04811f9e05c81808fcb1d7444d836a8f4b17744744083810625d44c7834511811d2e2f2941c8cbf147429946418a1a4eea2f9c3d30766439a2dac6fd0c3515b60d98017004206dc0a693ef02a1159645488ad0ff62084a67837307c1158e1c381908a7317bc00b801d24de069c1ec80ec8a4b0eec06841db83b6248a208c5cd256d0e66ac98a9b1eea07ec7b042f5836606c47b58f7d03fa1c0c7e842dd8a8e3eba15ec715058909661e38922848317a409a889c83bb238c05e88ea81b3003c00e80cd26f603620edd3b913b502b61d2948e8107020c199832f1185020e45d833912ed01760078017003a0af4120808300ba1c5405681db0cbe033473682310eaa39da0edc98b00ba1c5404182bd001e)) (q (ReplayFast.packedGroup 6 0x2d60158f9d04923f3c0fe867326f221fc92a408187e23f6202cd2711fb100ae0408fcf0056383c248809b01023f3c01582311c1d00ae01580811f9e14bc02c8f6904523f1c7c785370eae3f7202cc0811f9e01647d68477227a3dec05a811d226102d675780811f9e03e40d7405981023f3c03d805903f63dec8f282b880b300ac0408fcf0a5e3f1c22b8059084e00b40858f7b016a3cac25b815f011a1e848a7842d23ca3abc276843d1f7502d60858f7b005602047e7852f1f8e03c47c7811b0169042e01580811f9e14bc7e381ad005a01346978d33106219fc795810b1f7647f433084c51cfe3f5429a864f037e09343ef87ed0fd20bb407a92831d5e09b40d0814a821700b4015852f02163f1a0d6c02d005602047e7852f1f8e196c0269133084a3eb42448fbb035a3dec0fd810b90623cac07c8eaf00de042a0d6c0811f9e4794166411b8ca600b499f82bb040a1f8205ac5371fb902660fb90f6810300ac29b8fdd01021d4c7e340818a5e00aa01bd5b71e5500ae01580371f1e092416d8fce806f09247e78037009f19c409e8fac806f00ac69780371ef6085c08d8e0f01023da4027866904263fdc03880b51cfd020601b8f7b035a09247e7802b042e046c70782091df2026404087b8835b00dc7bd82170056046c70782491f9e082477c856910fe020689c80808237010c24790148133111410b84591f5a488c8f790d323ce3caa01bc0991ed209247e781fd006e192477c811b1fba4c9c89c82f8823714b4015403781323da401b809fa46a383a01bc44504923f3c0fe81d50056015c22c846b1f5a3eec01b800b001248dc04f87df0fd2077c13680ed04f1027e125802a81034c9c2968fdc806f00ac6978d3326ce3f5401b8245049a39fc45284d50c46533410f85270aae110201bd3671faa09247e781fd1df200dc0ea80810fbe1f8c3f4888703be1bc47ec827912621234258809d8c46109204cc02b04923f3c6978d330cd208847fb8e7f013a1114293809f1c1e11647d680990aae1cbc05ac0f51d5d027e222809a813b00ac1248fcf013a080c04f409d809e19a411081cf1a5e074447283eb1fee39fc9078fdd005609247e78ef9013a027e707848f238d0276322809d1106476a04ec15706ce0c34795402b84923f3c7e3811b1f1e02d41248fcf013e3eb408d8f8f027a3f1c04e8e0f1df200ac3248209035a3dec02b84e90f461e8489c87e90382078415982ed06c60fd47f041ad84923f3c04e8e0f0412027c7d6811b1f1e3be47e3816508da085c510911708e609fc38e413d8ce619b47bd8fd900f2085c87b411b849226147e7409f9f8e09247e7897b04923f3c77c8fc7013a383c04f80b59ed2013c90784cc813f0cb402c8671084e0594236802b1a5a34c43248209011a1e8c3d08fe12272453c1fa81c1269a3b0c15984b7056a3dec10b831106c102767e382491f9e3be4021809d1ed2192428c84d91f5a19c43ac8f8f1fc208b43a083f5106620d441c87b522721eec3f8809f1e56486c1b38f7b05da07f48e8409f806e06b4084806302b6152409e8fe505da027c1b082b30386046c12280b502fe033473f474184923f3c33880431d863fbc79544d989b23f1a328d1b71ef513661248fcf008611e426c4519808609247e7844508aa3eb426cc06d1302025a04ec2491f9e3f1c4bd809d099b1d4c7ee448d88e60baa21ed1fd01ea39fa166c07b05731c0c38e42498e023f820d7c7031f7504760d78e0f03f600b403780731e563eb44188fc70a5e14b477c8fdd02ae042479b410b823a3f3c0d78e0f03f6042c1178f8f0492111422984691f5a3f1c85f926b0a5e15842a28fd91df2541c7954249823a3f3c0d78e0f021608bc7c7824903f600b402b808d0f4644e48f08fdd057214dc77c42b9823a3f3c085822f1f1e06bc707802d00ae07ec124808d0f4644e415c81c10c9e1bdc7ea424982d2058c7e3852f1df1042e08e8fcf035e383c0fd8249059a11dc7d6810b0a8a458441c87f1250603ec13691791cfd042e08e8fcf035e383c0fd802d059a11dc7d6848d1f8e20c47958249087a3be408580571a5e34cc26687a101f6023473f89730ca245fc0a883d721cd133608e8fcf035e383c0fd802d059a11dc7d6848d1f8e20c47988f2a887b04747e781af1c1e07ec7e38057242e1e848a7916309d61bac7ec42cd823a3f3c0d78e0f03f6092401680570cb634bc699893301f639fc02480a309b2109401284cd0a3216ec21e90bf1f5a3cbc3d087df011a25cc7e3852f049714b477c93271fb9092632d845308d23eb48dc8fc6835f019c1188f34823b06bc73f80490492383c033811d088a119c04b8fc7045a14b41668f8e823b019c02481fd0ce6192434e887d201e04747d64249835e39fc05191bb1faa07f432480d71a5a34c4016846b26960bc443f887d04da44e43f480810382092c124880126ae3eb40399178835f06bc07d8e0e835f06bc0fe8fad00ca19243a08fd90dde3f8216dc52d059b1d547ee41af8086019c08ec479012900160fb898f1df200147ee933d25320b6c1668f8f288e00e61058e0e800b00e4336864707f61c5c3a987190eaa21747e38f8f035e00147bd811d220e3cac0ab91271c1d263e92892951fba0b543aa8f8e8dbb12cc336845d0c8e103427586a70dba20924c4d2711fb23e3c10c82071ed2) (q (ReplayFast.packedGroup 6 0xa540d9800f003a008406680550e86252c0eb8d0121ce0fbca2f402187a605e40d9800f0762439c2d7847d1a02069c0fd8fef18f5006605c81d71cd5005e4d4804f0032170401081b107423dac0168299051e016447b801712520f14a3282592b021c544c581151219005e0168299004206c400c8f6b03663df4007801707a20bd40fe8fbd1fa2140437b84851e6a3f5c7d781ff1f3d01660d881b31a7634dc1d085c1001e005c1dd90e707820f9440f884507ce020c49d402d8032013c1d085c100420174016808d07860f9447d8819103e21141f38058811b06c40d9800f002e020c49740598d6206cc7be83a1001e06c44ac805905ee3cb47f783d11275020e04983d0805b017401081b10032013c7b581b31efa003c00e808311ee03347408743078609644c5802d065a2372041c29300ba00840d88019009e3dac0d98f7d1a7634d469b83a10b821d94041808d005a0cb404c896512ea0f1411c8edd05de455a04cc00f036a005c0db81b1003a0edc31f82e30782543a016c1f706d63e4440f822d045e21147088fd1005a19cc32481c1227221fc2b485090b021802046d0f51299020e149805d004206c400c804f1ed61704040832f0576545c4b34081a5aa0daa00cc01913d5008600c80830f15006604189f1010626a41d080190042018c040805d115223a41ef8817216222a40ed40818106006403186390c6618ac00780170c7a0a64147809329de020411a8eb0810306cc0d8870111d5018e2e8806280431624010405f8436206c1b5402180be17bc00b8021003a14e40a8805d07ae2db202fc9a90742017c45b83c707ca205c85893b91199017e007801700be163c04a405f8ae6020c4d48019074202040468099078e17441d08353119e37f408a937100be4f9c02e83628133162448d408d98f6005c0108545029a37b409c8135121201741a990ad215614fc02f4081810e248c1d094050b1e16244d94063a2da1c143ad405f8ba2003c00e81910a4a45a202ccd351ed634e49538fd680ab32846388666809f020c4f84041997632f48734039868e234201bc3d9019d00ce7fc9360805f16348d4402b86360c5c1cb400580563e741248fcf000a1114225845d08ca3eb47dd8e0f005e46dc0ec861e805f09247e7802b1f3a00142328e0f08ba3eec2258fad005e07647b4402f805e3e3c002844500563e741248fcf08963eb40d084651c1e01b42308fc7236e3dec8f98ef9228e1f7c3f49009006d00be1248fcf00563e740028465013d00160158f9d04923f3c0198e0f00823eec00287a3221246b40a54005849200ac01980990082129424f8fbb1c1e03e47578073000a015c7bd8693007100161248099005600cc020849f094a383c0278f8f1f3a3f3c49c8f2b0ac200bc0028fbb01f23abc04680fb02c639fc2b68976809f0924015803300823eec7ce8e0f005e00147e7804f00aa21fc8849369235a48f42588fd51cfe02d438e4055849200ac0278f9d000a49547e7404180563e7400282491f9e01047d6867124ba09247e780331c1e00ac66f8f9c808302641248fcf08f63f1c020813d12f501061248fcf00563e740198e0f19be00141248fcf005649747ce403980aa44642b08f2a806700140158f9d04923f3c323811d1faa260c7dd84b300661a7443f9109081900ce1248fcf0ce619b402c8f7a800b00147ea80390066383a01cc0411ef607dc1248fcf1a5e34cc10582091f1e06b47b44033800a3f540208f7b013200e47ec81f704923f3c0158f9d00d6017c7b482071f1e0b4c24184951f5a3eec44c84eb1cfe00cc07b88251d5e453c13f925710b6018c795405f800a042a020c24900823f3a01cc2491f9e00e47bd8041840607f470784cb1ed100e60fb82491f9e34bc6998039035a49c47b482091c1d00160fb809900563e741248fcf0c8e00147bd820303fa08047078f691f1e0b4c0208483092a22447d68fbb1d5e12cc02f80f7106639fc884825f234224f416a8ef8800b02640158f9d04923f3c0028f690412383c1699271090612547ec8fad0dba3eea002c099007207dc0158f9d04923f3c3238d2f010243dc7ec86a70426011c73f84d309722094414882b105a453c44387b723d21af41228005035e3eb201cc2491f9e3e3c4c48038810307dc1248fcf00563e746978d3300260024038806b00f23abc7078fad04163e3c8a481cd04be095473f868d0102134a0e6d1490396073c16486230c4a09dc0f78243060906b6331826125da0734005800905a20b240f982770c5a090c18281ec816b00ac7ce82491f9e08ec022925b1df1026605a8e0f00563e741248fcf0132442466f41a184923f3c3398650813302d470782491f9e34bc69987eb106606840fb820b040608247c78f7b1ed246dc7d681af1fb202640d6801300124b0c8a486af060906be69791f71d5e09fc0389229042506860d08fe0835b09247e7826d050220347bd404f8492013c7e741a190fe00ac7ce82491f9e191c34e866d0dde3f6205ac11b04923f3c05a8f7b00563e7493894451fb239fc01a86ab02973f5408ec6fb1fc1046e0fb809a81e30ab497c40b584923f3c05a8201238e3e3a05ac0b51ed203c4085c4cb1fa903c605a8f6901e23eb41118ff481e300ac7ce82491f9e19cc323869d10fe44242698e7f10fa453c3f480652506495c80780e11d5d) (ReplayFast.packedGroup 6 0x1f144d592ff022a05b41968785291911be48a956b121d0f4628089d887830be42f083fd0802154c9d48856833b0ff420085e10aa6215c3ee8175033a0ddc24285bf0b820f444e5956b13e50cd60a891ec86370ec41e981da862f07049bb410b87a6042c94542f993da0bde1e089ab05ee23e41fd82f9062e236c18d89f30f0e014c06a85310a5a263408c8eee8637172c17c88db0aae27943b285c9066a4e0c49243178f12186a17cc8db062e0be426c89bc862f0be42ab84f70c0a0c5c41d884709120bb429389dd0636249218bc2f9137a155c4f2857d09ee11ba17bc53f0f1217440bf82f90ace185c30d831711b626f42ef84f70afa0bdc42a883d08dd159e87a85d1251605fc2ab82f907f60ff42988caf0a5e0c5c46d898d13e604d438c8f4d1c42416229fc55713c90c6e2f5831a897b1e24950431fa186172418f447f815e12ea1f7c5cf0f0e185a1e0c557091227941e085ef124a0fbc46d43c1897a27942bd847f11f205cc29f850f0b9a18643c189f30eca17241e0892507ae069c09884850bce2772242c40107fa1212244c48913c9155e25e82f90b12136446d447f88fe0d4c1a390f5117911fe46d84bd0aae11fc2c389cb0a1e43d48d5898d13ca1c641f789250bde1f9402f8735026232c44cb45578a7e155c3c189f28abb021c467455796ce27ca29fc47f1395017e02f95388a73173428786148967228c3e490c3105e42f21e0c8db096627944938783078227ca293c8db13ba265c4de933107ae27942f3840107fa0ffc2be846f1076211c42784f328b6154a292c43b2256188c00484248a33109434544d98b0e136223fc47f05f226f42c388da89d31a3c175447f85f226f423f82f909b2236a273c3bb215603040c880c503d913562e784d489b30fec1fe80871c0a3e5c2608fa289ab1e0c30b447f88fe23e42e8858913ca0be44de857311b612cc1a989250bde1414237883f0f8a5204a2b8131022a1c2c0d3447f85f226f4282847e88df0fec1fe808708dd134e38c83470b8a2342266c73f00091306021806d012912f617c89bc896717a417b877f2aa912361a98cad0f86520217cc51105f112264cb80b58e7e02d212cc41704b21c549f5957b0d6219dc897448584fa21442a9447d9086130221ec7150ee61ac49f542f985f210be2f7919685f30be44924317862e2492206c5ef0ba2186218bc1d911f10be6217850b09ee0be423e85cf02ea0fec21e89ab13960c5c4ee837725d60c6c3588849081a210447c84bd015e224a23fc3fb07fe50dc2e38674887b0ff41ff84f7062e10f44ee447d878e0ff41ff831713ba10bc27b843d81be1e6c9dc442f85f2163c3c1861a885b180c09e440d88020ffc2e380bb10b10be628882f90b1e186a17cc2f913e50fc6288802e87df17a4aaa857f0fae214c17b43eb81be12d217cc31705f10f061d6878913560f1c1a988bb11360faa1c8c12b216d0be63c488db078226ac17c83ef0b8a0e4447643ef8eca05d420083ff109a205c1f843918742142c2e5802f280a23ca17cc1970b1e05d43b289ab072209f42e282f9078e0e841f7813502c20fac40b90b12772272c20689d087230f1c2c787d5103206741f5816102ba0fec1fe8390881b142c2e8802e87e30d4c1f543ef878e0d4c4df43919f460e447cb43eb87424d021e0c76502ea10041ff85c9075a21343ca87c7102e22843ea90c3241a1dc488a81150e2a0f041e8813502b24d0485b89a087a306741e389aa878304544c6839385ca265a1c8c4791c090cd60ba840107fe17a42bf879510a20bda194c5d10c290c962e6912286370ff41ff80df09e50c5e2f589dc86231c548be42f987f60ff47d18f9708e611e47d88e0501f603e473a92071d490bde20083fd026a154a17ac5f125790bbe042834902e10b8e1d7915e84b7096c38942db8e2a556a16bc1b503550b4e2c2954085a318043d990ae859b525c39293e485730a9c96882e906b2497a0cdc0df03361f4c95942b59096135a13ec3ff08021e5213cc69f094909662e9941b217a0454455946924ed092e19d8341066a2922124c3a121aa4fd211dc5ef0382069a11ac0bd04721ff44734229877e54a210fc54b0a8e3d0a109c0291805082e012812f018253da102c3bb032507fe1c490ea83e70194655916283df3d0c7a485471e89003e00787a683db003c4b741df801e22c20edc00f1269076600789108023003c00841d7801e159a0eac00f0cf5073600785a88383003c2ae41b7801e1a420dac00f09cd06ce007847e8363003c2174147801e051a0d7c00f072506b600783908343003c1944151801e0c920a5c00f05ad04f6007827c804b003c012411d895223ba085c5a3034d033e2ec9486816b1cd4002409f8b0a1e4a04cc7010dee4b7a046c1bb058d020e4a98edc80bb02fca0a86ca80b307e48174055a09a408c0fe8ffe809f18dc70e8fed04064062020c5010f8100b61a9938a8043172c288858f0c2500762f289b0803317041f3401781be42d2007c01705360a5431c86330c5606cc007863d003a0084a77802d00ba01040668019009e1d0c9e5894a809f327c02a83eb0ccd006602e81b31202240c46f80191211010600b80210c7a18ac31c82950c6653bc01683b1046a06cc0d88e9b1d3201040fc8940805b0a744a24021802e0a744a28017053601741e98179053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b742e480ad2a66430c85e9355016202dc08b864b0c7a018407080db8166313a030c245139e311c14c8353091a021c5bc869b041e08340e180610c661f7a059c08728a50286623835328ad001e21e8401000e028424487cd0f92210c40c80b31dba2f8a059d43d17ce4ecc5c540a1880210f400380b301b6047c4578af901062ed2040c0810141194e04086b88ca302043cb463381021e322f3c08110e9049e040878e8167001c62d85c5115e2a645c583c50072049c5c94007800e316ca5e9436800f001c06d80b3023f2cbc0418c5481b718cc1d08b0917ce4ee41a988d481673b7440b881d21621ebc06d86530165036e543808315a902ce2e286330ca200e405793b51625001e2f38bef18b6001c018c511085d001e0408edd1036086c40e87af0b8a199c4788ac306a600e4043848d0a0a515c31f8103021200c405980db023e001a333d0ab015e18fc6274661854e4dba319c3c7078a2c222f3c3c507862a8c5e683bb063d10f62f38c3b052a10f42008add0c7a143c13e8789053603bc59e86330ca63b6c3ea87c927462e9427f8bb48ca72fbc7b78c60887b2b7462d827508791946584949b1669191e11c88e68c7f021c356463d8a16163c12c45e78802179c61d829501de1e2431ccb3d0c663ac231bc15f1e5918ce06e80df17cd18ae3088f968bcf179c200461f876e0c7a2f3c1d91875177e2e4920c8803100463440cb8da6032c7fd440194ea1004242c48503cd17661a28c0c8803100461d42ff87920bfa2d4c0af2769168605e88fc8adb0f1411c939b2715159e28081e688031004634451b8eee001226cc5e314d912269d19489175911f620b85912a89093e127873a880331ac53a84010b0a11f4242c50118c111f62e0860121ea219c9568c0c88df3f243828fb088032b7420088670f924e8c21ec29b177d100600c8c6087ff0ce49e143fb887a1dc2102c5d7040900761d0801c842b0854373439381ba0f3404290e886f716142e0837480731c6401c436f8bde13543c18cae863f174479f8191008a08ea093c3b71e7e17449b8812704764f4c489926e84770f5c11d80a323210be62ee894685a70ed40e282a711c509f62e6850f2705079e1a982d283970da4193403383964a64019408185f2136404089e50a2e09f42f883fb063e0dbc46d408187f602041bd89ab05f2170c2bb851b03cd0c7e040837b13560e7c17c85c302e610041ff89f30eca0c7c4e5839307f711bc17c431f93e60be4237876501020be42e1817308020ffc75a8573063d0e4e42687c710ca22849c094550bfd0c7e04083ad0eca0be42e1817308020ffc426831f0f8e21944508115270217fc85e8773015e13dc38a86b1258d09f613e892486f70be426c82f90102170c20083ff06f627cc3b2817308de3ad21bdc48511b609f449282f906f617c428b846f06df175413e892502f21d9c04082f90b8605cc20083ff0bfa3ad49cb886706de26343e48185292e1c9408a83fb0a820c0c4e5437b81020be42e1817308020ffc23e89e50bfa3ad49cb886510ce0ddc1b7837b131a202c3e481850e4a23d408a839284fb159c17c85e50102170c0b9840107fe27cc3b283ad063e1684408827d091204543e888ab10ce15cc0c390bd0ee617fc05794550e2a1ac427b92c71395159e17c85e50102170c24284890bfa0ddc1b7886510ce3f8c85887c9030a045446d920d222a05644c6899703ce1c9417289aa890b136417c447d890a0be21fdc08105f2170c1fd83ff0d621b444b080bf0d9611f43e6431f810205cc20083ff063d0bde08c834d2191020617b808113d914f61e985f10a7a14a20c5c18b02520f0400781b300e60bd20d5c5f1028e06aa2abd0cd01b115461cd946e8a4f030c06380248103020426cc58511b512162f08484878317c428b85d702ee069485c8769028e0e34909437597c217f21b6c5310781067628b85d70a4e1c94a4b812b276a22542a0408185ee27b447c819d01020db44f985bf09b226ac46d835306e91366ab589ca86db067447c808113e60db447c840107fe136429f892502ea179475a83fb25fe34742978d0c8a7f17c429483d321f24bfc29ec00f034d136626c89aa8a4f177428b87250256162c29e44d989b2146e1a988da89b311bc0f3436d833a2792040c9e505f20db449285f101020c6c4d54081810243d44c640818b820d1c040448988020ffc0ba85e51d6912162f189d088df178c4ee41218a360504090927e87a3156c2b081a686db17940ba83ff08021d942e08eb485df0f640da81a2833b236c0ce88f883cf10041ff85fd05de21941b7836d109906760ce813505f217840f389ab08de249409c813113e6265c1e8928488df0fec20083ff0eca17041d08eb505de342468c81590a5e334a1e8c3bf25fe0f440d943fd8b82234c42f437585a614044ee42ef88020ffc0ee837506ee3ad20f3c3b122de04a408a8131026a0ec41ee81390bc21214944890b0bae43d430e8893120e02bc2448915018600940f385fd0b8211bc48f41e788020ff44328869109e086c2a882ef0e5623fc1ad81e689130fec1ff85bf0a0e17f464684ba890b075c1e8c07307f60ff47c9852f1f450f0629b8f96833b0be447c819d07fa10042f0855310a621a42fe86010b820f041e883fd080217842a9885310d217f42df846f0bc20ff4200855310ae) (ReplayFast.packedGroup 6 0x1d662c28a5e8ea31de47e847279096522235fc0ef0c863ac232cc5011871190e32187771641190e06f80e11601132624d8043094513162d293a6882b4ea443840c5818a54d432c41db8d1e1a0c251401d851e031400e81db006a54d420a850d098a1604563877e898b13dc3008871104250b414c81e71449105601a80c50bea03bc2589535056609143c58fbd1d62140428480f701f23a0412f8f6b0ea23e7c20b8bdd090a2ca20a3c7270c8500d62fa80c50d861b4c2e984b12a6a145c12281790be216ec256878b1fae051c26284c91f3e3a0432680350de2105435f8fda828f17c43ac8fbd028e0aa40d2802500e60bd42c586ae803b0a3c00e46598bea1e2a00ec65903b60314a9a801c8cb30a3c062953503b617d43c5820b0b1654d456885f52a6a1e2c7e493312abe161432c420b8bea144c1058fbc8f371d447b5478d8b0a29aa38ec3c3163917661e28bec89f3178c25484f909e50316062871d0bb21e6c3c685c307ce219c3e484d72ac64ce408a940114b51e6e2ec8c388f1b076c2ec8abe8e3b2ffc2ecc1db018a1c742808ad90f1a0d1c3cd87cb0f92202440c94df06e209948be85d928011e6e283850121424ce408a940114c91e3638e87578a02302a38ec0c503b61c743ab85c3042a1e341f388670f9250dc850811528022cca3c6c21516751d5e3ab839b068e1e343cd8817216250bc546478d87360d1c54285e511c24d0456b881f108a1e342ff479ba6822a323abcaad14fe563c2e085bf156206bc555471d8e3a1d5a3c6c5bf035e2b2a34cd17d0d3250023adc3c3015903160ed875b0f1a076c062879b0bca2afc2e185ff10ca42c43a5828f17b51e6e062875b164d03160ed879b078e08543cf8601263a21c40628aac8f3f08541e3858115822aa49dc90b329bd1e6e0ed875b151a0e7c3cb860110e220841478b1727560f1458747978b022caa3c7d2fd220600623c6c5010a1230bc594821515811e1e2e085c315791dfe595958f18951de62258fae8eef03745ea475b8d5e17d43ad85d513821c76382871c8eb71e2c3ab475988460324271471da6621c7201bc23d006d1d5e998836304963e423aacc3517fe135c55f401d803a0854599943d161d00765538ae3003a2a323a1c3bb03211cf62f2950a8e3b092c1b18f8284971cf4125871c8e7b092c39e474186c63e4239ec353068e291a38eca53069a2fda389c34116b51c2e153832a8dcf0a3c07746dd987203845ed46c19292180235cc6ab14b20cbc52846af8a12140462546ad97fe4bf462042658a02099216bc3d905ad1aae19c834517f51a4630087b302091a3611285ba8cef0f9c61c4643884255da105c5090a02141c62140c59042537a060c0c10189076e0ed820b21ea0f1c85686430b7e29ac2c2931d18b1190e1e385e52b1e190c2fe88711042537c6054643ab1e18d62c28a7083070e6c0c185fe841717d436181db0bca42b40bb8c350a0e16fc2ff886521621d2c5ed8a5f222a161460b881317fe0d34105828b06d115c603694a884cb141c62c41dba15a076c5938a170c862cca105c3bb0bae06447c88f850f1614c433b41dba66217c485683bb02ee145c2eb90f50c3a4e4413281db267606441058011071a01cc2dd8571095e18d4316873c8cf7141c53246778da225b232cca7114f6178c28095488b7b02548a58067034905062f883d92172069c0a081b4886f10dc24e4265a7220f020e1c0a109be001c9bd81110386099432c44df800e1e1405041c395ba02ec62d41118222001c05082950f0a070a24bc6350c5a1cea242c74b01ba16f2183c1571e09043600d810d244d044600385dd0142224c94583d302ee0ecc3b3956b0f0a251c4c38229299a0fdc0529289072e0c1c76640a1800e121405085cf0d9e1e0c3bc850f0c3618642d6852d09bd028624280072582028408880d30f063a02050c007090a4b0461d836f014219da0f5c1eb092d19de62d8c61167a2efc05e84fb288119d61a281190d8118f62f5863c83cb04c40f2832a8ccf0f641794127824e21f2132c2651d0112162428c688c975354a1b44859876121453a46438a0e079a062c0c5004918f61ce92e08c7302141a4816e8c6721c441094d28bb31c5408a94e289cf21049d9448d81a6044474043878a1e4b3a178c37f281d09562939100841b17042ff910310dd070e0778638823f095412e83968223044405e80bb153104465d680b91599036e2f2879f0e95001e0038c6a80bf026c709400794ea047c21e800701422efc06d94a6800f1004246811f000e10f45df805f195a20643e493a315b9017e1ec85ef02f2173413683dd21ea21844d781a7038604c440e881b0f5e086c106853906a615cc02f816f02da045493d8191018e149c1c3823b0222245c29983630d523dfc7c4870104fe19347c382f11ed9123608f843d18b622bc5df44898a22465a106c9af01ae09b420684f70e061bf413f81031fa23f5c7be8087010a01f4321915c838717641b5411f851e001a06dc817167a42c49dc8c6081430f1c59e40618ba2139a003c43d0802001c0308bef023e143c2e68edd1032207440d87c90f5e086c5df93a315ba49342c780db01ae03840d492b90141036e06d80a1188e0454043937322d10186003843d00c2100208fcc6101062cf2030cbef078a42b476e8819103a1f2445187af0fe6)) (q (ReplayFast.packedGroup 6 0x21043e48865108e1d545ff896d0e2a0d3441d875d0ec21cc4396828f18721b74254852b023a13e439b816d022a496c23f87a488f700b409b80a10a0e15e42fa878b1f923ef42c8847b090e125424984451f5e3e7c7088fd10ce2021492e8cde826f12ec87a8136897704dc01681110a7e16fc2bc85e10a0e17ec43388a310d2086c25d829d0aa917e639a8b608aab2d641fe8b86897702141aa84bb02de04d442f4137805a0a6c4e685070aaa04dc56e857905a20a7454a4137826e2ef431f45558a0e17d42aa8add0af20b4414e896a8aab16fc09b85f88a7f15e425fc78519024a1a25dc17102de0454098810a852304e439a8554816b02d46134235827204d458e41dd879a25fa016c1dd005a09943e9420d810a1b020eec899005a30d20b0c39f0b8617941e381610bfa07743918fe2833b22cc43340ff94524c7c4ff402d805a03fc11a819d02820834990881514124cdc53d420d81fe29c20cec01d146503fe13281e704ca1ab4406801d005a08d41ec85bf041a14fc5d08c170eb202f430082d110ce21ac434880710821ebc10d8799017a0d042ee853f0ece17c40bc8517033a16ec5ff84a707460a8c25f84bb0d6225b438a82c50ec21d7407f87332a72496a106c01d0be20a4414a8c41017a0832148c3d917422e6c2c28341034e1804098886904360a440b7808516951ab600e8235052a1ab2046c34d0746023242ec5e318712036998802c8d5b2afc2c2880c805b1ab40168a1690ab26b453846b58d6a179a356c02d1132007452f8a330a070e744cc409f915e29ea016c503005a226428381e7164d00b628385f511321b0c43290b10bca44540168177003a08d435685dd077e43e49ea80a5013e1f040f38c168f830f548af409f90e220842df809f0eb22e843e08c388d5b2264016801d0b7e43d4438882110ce228c04f86ac8f8302f406f931a805b00b4281c5030bca141c42a402d803a219c3e4885d10e2208443387c910ca42c400e889b078e427c3e0802d153d226e44c88670f9200744004899852a08d242ac6e10c011f1e4188afc813f0f1c31d85e5013e2e5a0b3c39d178905861cf816710aa4d043e381611189059e850839f10aa059c9a0480190022afa419c3691f221e3620483492335140e2df85028bf348343658b968b0316042fc463fa7021b2c5e2459d8d9602fc52e431b8bc617ea079c58301e618fa11ac23517ca167411a831b0b82216c4198c5916660f343c6931c90b7170c56948338a7e317a18dc59d046a20cc59985f1063608d400e8c59176624dc5694833846a0f344198c58846b141c11a420d8b7e08323f8c58513f108d642d801d046a2fd45c7881517d914a605e8a7c846b216c2ce82350fe211bc29488518be20c6a294c01d0a52178c428886521623dbc37047f18ae608d400e885b0fe217c418d859c8fe3180443388a310ca42c42948f6f168621bc57f45298b7e036c57b92fb167108d644d801d01a6216c2ce852901ae08d444c89cd1ce908d611a85850fe108d62c28a2b046a29ba44dc01d114215cc30088670f92226c42e48a191361b84237489b8b7e036a44cc01d01a617d42c58513139a39ca31acf6f0c69217e5a1885f162d225e2c285811471220e55b86cb173521d61a68b4490bb2bfc3658a8c90b709942ce885b10ba4b7c29f80ef04161bf476d485d90b6007406989cd1d01216e3c2859c90b3082c7514857a16229145388f6f142d1c8e0ac8722859b0ee416648558b86253a428c5bf18310bde1d282f6887b1db421e41f38cfe07ca171c3cf05c5213620b89708e3b0f1c38e41c3803a070a260c479098121260338412907f0f544824565873a159241dc34111711e061de86d10f0120e61e283c7161d20c62e08830905f16141a983c70b8220ba41ac35301c612d2419cbe50f1a038c9a3482f8742077204fc39d013d1676417859c90630e8404f459d98b214042ce482f8a0e16720d0c3b903421df23f6ca090d9628ca2cec82f0b3a1fb2417c59d17b520b62f18b3a8f830e7c8508159268116763e081e70b391f063e085bf18691f0641687c1261a17fc43290b11ede30e2416c7c1164d16762ce882b8b7e29aa2ceca5f0f82285ca8680e314e10836106886f0d76167494b482984e23dc213acba1157e09d461a4811878a282453593991465203630088670f9230d4400c6cb17411ff62c283532ad91fc6504893714651fb60f38a448fd70f14a5347e1817a526a3e0d3310f811f7e1ce88968f83099400e87c10fbb1d6436e8ba12a0a30d23e0c7c10b7e1f4e0f38a6a8f83557c3e985e307ce1f04438839d104228cc84e8b9a8fa7079c53841d383a6012c02387a4803b0a6c00e47c5879e2d723e1c77f0f3e024a3ddce4f1ea2055c7894307860e3d2a219c67f08651ee63a3908c8f6f038457447b58a2e232a3d3c5a323791e8e98e8bec8f43145c3cf877f01291e7e021803f0a751dfe034806d25791b862c28a16828727ec9c08a4281e3050c078420b8dc2037410546e19676038458740598dc20164100946a80b33d840fc8f7480ab015402c8201040e3fb202cc0592031075652a83d30be205e40d381d5015615623bcc9c328ed1dde2e085bf14d11afe52280dd01c2284a105c0df17d9031623684611c6d00d638a94e2803b031400e8035051e1afa01ac035003a0314105858b1f92) (ReplayFast.packedGroup 6 0x319453885f5038610045dd932b0f92219c3e98699189515d62f0932505362eea12cc5730af215d412c8a629173142498f48b78e7e00145e8873517dd22ce2c28577147d22c6a008896915f16142bb8a0291531b2c51648a58ae615dc530825914e5228662d87351845226e2f18ad889b3178426c4879827e0aa242fc13714f516862d0885e90c304dc522485f97da159c52247579486159c5f545a18b4229443ab81e68f270a6454a45a18b4254d43c948578a022b6241fc299144900f601e91888b431e4c87a83dd286a00b405085e1026e0f14a4b85770d621f6c4fc85a113fd20ee3c594ca902b2ee49958ad68f2743d43c9481181c21ec20b3c16714f63194407c5010ff91e4e1e28793101e070c2f0880c901f4c441f2881f108a2002406cae310622822400cae300322b623fac5f514c216447e447938fea070c2f0839f0b860f142bb87928feb0e7c2e183c507ca42a440f884507ce2eea3eecae326562f120b3c3a102cd1f6e2e1895e8637140418d47d38b0626723afc2a3074620643af880705851d7e3b288171032203c451944a8407080c75946ab818a1aaa1c0c381252503163af80c50dc91d7e22d846708d238ea3aac22f06d11c9677a8ee502be37a2391ce492a3e115471f46abaaba391a354c04d0849198603b814c8c9700240974547854616d228dc5470a9e05b20a5c14b1879091e1e1839d07be091c40c43ff87860ffa123c173048d09e613c814a848f0464151824685831cfc28d8c2a84a3138c2728423095a0092123c8070f9206140c082c1058a1664126824704a118fe3ed918e84830d4c12045b5868a433c31d409f873a027a0e9c3bf0bba4b940e94559900e20643ef41d5a61217b43b382950b9e07521f7c11525510d0e1d683ab13f1054628b85890b9617bc43089af01ca05040a894310669027e97193510fbd017602e829b00ba29e414a809f14d507560ea83ee82134b7c65785b4813f0d0c084809e86870d0c04fc09f0ab117ee51e82ab146915665198a45141218fc53d4343832e4a3c538820b015e291427d85eb194d027e9758a33148a282435883a90bf5017602e828f013d0cde1a1833722690d0e50e8343148d027e535809f14bd06861d68878813f29e404f805c817f1c94512409f948a4b0453d85c5078a1c8c2e883bb007206440958a5080bb29e402e8a6b14be28cc04f8a330ab21e0c2e780bd017e0e743c1866725be285c36283c703421aac32583de83430f1c3c1864b27160cec1a38a5914a220fc39c81a08c97205c858942f14e1156651980a10f06173c05e8559017f282414986cb0f9a1fec1ce8a250d564e641b994cf017e1ac40dd875e8ab302f43338a17078e17a42ac819f01be29c22acc4fb14e1017653c805d14d50dbe354855880bb291452f805d0cc228ca02ec36f0c960dbc1e2875514f6173c504881100ba0d1c358875fa21a29423aac7832876281a1b7c75506de29ea3aaca330eaa02f453d92df0d624c1c42b87f48eab1e0c53d464b8ce228ac32589f88343173c0d040bf817e528c36546618b8a19821cac3c5065e0a8c1ca87de8e6f0a9c17447338ce23a02392c08914c51c8e52f943d14111b9682f908508c63922364c3690f820d9a356d5470df22722355c35114491026204834b233519c605e80bb13f104260ec8a16810304240404661878a25e21c8c715072112fe32985952ae511ee09c8135163110561ce9404833714040cd43018b0a1052132c3b90e4a198209bc0f3060211ec2e08c5f097e0a5c61a802d18b643d46038137103e211413292b2897f03cc180847b0b82317c0168c5b0af2165459981350ca612fc611465387961cd43c844bf98b60b3460386c9097e30d223dc02d01e6316c2aa8871104211ec6568c3488f711ec18080f3005a316c2bc82971666542417cc29517c90a5e3c282f9052d11ee0798c5f01e611ec60390f5060111ee01680f307fa316a180c0f310b600b4079830108f6316a180c0f310b60c02322c6b125c50c0607986450ca60c045de8c348603194c61a8ad30aaa21a43cc821b10ce228c3e48865101615e462f90c3217a045438a82e5184604e439a834102de0c043af8203053a2dda329c55510ce1f24569920d180d191601680f318b518fe1d686bb0bf708e42ce42cb86460ab40a64297877e17740bb876707a6523414b82cb04524f5487c8365251202948f142d783820b5a2aac5e1128514fe1e2863a85ff04e439a82fe89770214a5842cd854e04ac9da94a506b20b32127d01d040640fa11fc6ab06d506de11f81b7049d03ce079835301e600b41ee80a10a0e54fc9c24493873a0e6c5cb448795fe1fac587447b8bc215e420ac4150bf904de1a2836a823b129c75a40f38b7e00b409b80a10af24cbc28385fb10d21e6410d886b0f5e219c3e48865101611ec08e8ba110021b945b280f3090e09b42498c1702721cd41a0883b290205bc18095030c8a01f48ae4493854e0d64a524487826e141c08e87dc81e704dc08e8ba117fe0e8c28385bf005a02842bc932f0bf621ac3d786e508f60d34079847f85262d92079c5070b7e15e42fd886b0f5e2e8437280bd10ce1f2440088690f321fdc4d38bdb047203cc12986b112da1c543ae87610e621cb4329411d88f600b409b80a12a6a1b442df8579265e141c2fd88690f32086c43587af10ce))) (q (q (ReplayFast.packedGroup 6 0x16542fb865285c722fc52b89fd0aee170402d42118eee559208ec3af0f89007e01180e3028602c42bc83af0a8a04741e6813503ba16543c8872b05c60f3c15383570802007c185840700ea05340bd821082574e94095421185c2000c08f821127f10b8e08e90f503ba170c1fd8ab6823b0a6c08e8357054e04dcab583af0a8a04ac18b855508de2d0a095c357054e0ebc0bb93b5025645ec9fd80c3111e000c10882e30616090c31691d2823b15140a78b1d02720d0479683f51e3d038e0a1802301c604740588a17075a29ec2bb840b286a20aa205c5e10bfa21c441087eb285a20fc51943ad8aee16ca08eca5f01c7008c0a180b10a7a04741e283ad03ba4e1c2e090b1102e1fac9d085f321ea0a640714273a4a609ca1d6c53d023a0f142f090f5062e1554438882127420eb4418829915d90eb629e811d0fd60f142f087c6823b04740ee90f50f0d04762bc8137164a17042aa886710d61f24451883d097e1b4c9d28a81075a42f49c090c30e2a02bc08a8b21023a0a64a248b1f15ce102c27e808b123112fe2bc85e115e643d49928a80880304541e685e10a8a077409a8595111a1e44196872b2396554c77040238046001c26f80d4875716fc1d542dba6461b2a011c023080102062e18ad88047008c0a1802d2ad600742f2941d0faa42c43e488650102170453d87d318a61f74095940081031794a0e90b110ca1f5445187c9005a174c28b956b003a036ca8483e70a1215cc16d812b102a068404042db8a2e50049028c4905b62e8a237c86725762a32200c023016200b4ab58b43142e007457f85c1105a16142fe886710d6228c3d7955b0e2a45f42008b29264a14240438a850b521a42200c20b01662caa011c02301410f9609b8a6680b70eb42f293471fc617f4425805a8757141c06d4023805a008c05040e39462058454e40238756008c0a19435038643d41f285170ba6038c31a85730faa42c440b87eb0fe205840d08a3087cb17942e085c3140e20d456b40e38bca17f443888210fd64c4c0718bba8757008ca1a814321ea1d643c395088047050c058802316790c5e2e085c31515008e2e98517164e50d487a80230ae61e5c0a381858a1a45f420b871f262e10b2011c3c5003a008c2e187db0bc642a457b40818b0a2802011ca851516178c011405b80b602040c2414382862f22172c4171ff61dd493a41438162050c43083e505ca0a6c1d542e587ca2c3c172829b144d0b96ab58a4302560c5c2e085e50bfa219443390b11146556c38a82e50bf50f965878401053616141f24401961e100444e8865216211bc0e1820b257d11be200889d10ce228c23782a706ae17045c7955b0e2a45ea237c4010b0a1704ab98bd0880355ac5fa43fb826a161425f43e58bca1502180c5c106010c5e45888b2828702c40a18317026e283c10a90f513f5050e05883e5003a091425886d302861fd420b8ffb1f3e097c3cd414387ca42b4369850303860fec00e8705080203bc2fa846f0c023a8c2c8886710e2190c7fd87c910420dac05783530285140ea9a83e4844f0ee411343e58a0616042db90f508020f922d0c4831c210f96300886710e21f2441085a126220f941e381e7141d16de2b9889707f6143405085d3082e145c8be9317028e1c7c216c1ad085916865c48bd927462a82200c4010b421d5c2d9c5c10c5116862808b068b0350d4281c317026e283c5138503147510062808bd487f715144594317946e03cc5e940b181620c5c5e48861148a17d4ab583fb080243d414d85790bc215065539325171d0fee1d78405003a2a9c5c7932117d90eae4fd8a27264228f218bc0b10b422f6a106c62f127d061e286858b07f502c605885a1062e0eac0e1801d0bea294409b86d317fe2accab585c3125a304c433886b075a1f24451883d030e061485e820d015e045438a850d2892302c602840b085254021d5ca51215a04da18bc0b1062e2e5c559932118150c5e05885a1062e2ffc14bd56b052d0c5e0588a510b4202c45ff83b107de04441e981370af244042ed886d01864a2c609940f062e17042d6855510ce228c2a086410d621dcc1d58b968a8317d42c894c918090c1e183816302ba3ba2295ca552b110c5e18b847da8ea4a22215cdf71c6605646f5420d8ba61f2445190c3270242f49aa8115015e1c5435884e50b66174c23e8540816302c42d0820c86371404070894906350836215852b041a15d6ab581368a7b50d409b452b957e1d6461c85a90a2b1404070931a841b0834215d0f514110fbe2028898841b04dc1f7842b003a42b400385790a0203841068792885704dc2c290f515c62a7c28080e10b8200641d586c12636219c04380af11462b248eb8772880b176c945853d03250fbe87a8ad8823b174c32084171ff616cc1f78540822f178c27e8580816f16dc61440b18b4215d405880b7026e170c1f38a6b10ce02ec4208404816f50d4058c0b1026e170c1f38a6b0e4e217a058c937016228cc14d8a5e8163170c1f3886b0f5e0384280893701620a6c295829916c902c62e183e710d620f443388a30f92178c0b981790bea2f144ae8765075a4e0486187730ee2161405780b70162045408b86b10e2a1c5c7fd944900022ea42059501085210ac20086510be2319c28a811c8aeb15d409b8a708aeb168461c8a71117615e42ba48bbaad6) (ReplayFast.packedGroup 6 0x49a011c5e50102008c06d8bf50256070c003802d154e2e3c34c88b917bd04ae0a18aa712d2291206dc08100461d2c85888650faa1f240cd85d301b6070c00387dd0a2e170400c950915b215cc0d040db8756051c2e0950901b6077427b812a828f0f3457185c3028e3192011c0810046050c522852917e9008e13980230e9642c443287d511460f340408279113a130c632427994f64bf4528427384f202043a590b110ca00441398a51113a304a139c74b216221944d287d710a6086c3ec880301ba0f342f2840b0af2077409a931d0b2a17042a98639178a0c2c11c827284f315143a580dd216221942fa819b0dce032c28186af14c2164476c408184f2020416d81c306ee0b5a16dc2d712ae55ac16d42d7954e08545ed408184f20d0416b808106ef1e14ab5802d09190206050802d035e0f34aa59509263a020216bc2790022066cab582d6868309e40e189572a6a0b5e2f2874b2162219416b89b1042a0e6c55942d786822afa13cc279148a15d42c283570f45096601d825884f30f341df85d503361b3c61e92ff21f214c429b80af090a26b448e807b09ee142430182791895066e09b8a6b0756291205bc2a1016d05d60ba85e101be051c0cd84a909f20ddc2a68794855b0ab416b4529833a2272281c4f70a1a298430041ad835a143427244fd8a4e064a27aca9717390c6e043858306350b8e1718adc898f08e4a514195a3424a540ca44bfaaa251da258c0690299129e951881688df468494a818e88571cd460b440fa256388403981a288031004504440b87fa29ea16dc13714d615dc50482db14650cc61cd8330880b45cc53a4331878a0cc2200c3a50b860cc21f7c3c529be430497e42918afe0a42128c5d304a104263c1810880675484019411f87620fba062c5730189000e001811e86af0f1c1ab43fb8762101201bc179006d05ee0a18bc6803f0acc00f40238566008a079c4b101e504360bd810c833717840cd43e5a64231921d7d18d267a20148d094e485b717942df82da85870e8c0dd82c2875b155c1d643318bc20cc21d6c3c32ad10cc62bb895a85870cc41614357879a2f6a15ac50705690d062e19564856b0ad42ff43038d1e4842180c57726350b8e39a8ab6859b16fc42d40b78b7202da136c2a7271d084637e870525bd06162948a8315e9058628e8302828f140406f873c82431794416405b8a5a0842008c01105660a3c00f40118242004409b8577005a29d2008c121005a0044aac8137056605840a387770bfa219c45183ad06ae43d409b805a828f0584166814682c3048400890f50681051e090802d0022556409b826d0bfa219c3e487ed14d504860b08121286a43d40a38a610a1a2294457414782c215ccaa58517028e174c0c2416182c250d40908301056643d402dc2e314f6297c46b8a09078e016a180c161286a0484180835786ae170453d435786ae0a9c1d785e50bfa219c4518a7b1466556c95d871522f62822180c3e5263a29c20b0c1210022285a090c585060217940b0882f21ea0c042f2812117424c9455f4161a1ea0fec18083c702c21794a1a880c87f70484a1a8c40860343d4008812107f610044168300880300445798a81261a4c921fdc011286a2d0a1f2c3cb14b10eb65088a1510de28321a1c05714e90d0609b826d005a55642fe813710ca219c85887c906820d0c5358e1f11050d0e01683e51152280a1a0ca1113ee1b2c5064307891e1e9a154d15b29e109b62e185bf13fd08467fc852f05cd06d6aa386ad0df21a5437a41aba10e3d442a4907882c7114c83d40ff9ca637d42a78e40803b0c1c2154011803a17842a281790566007c10887f51a7643d4008813700ae204c1a080d30e6603fa02bc5450e7e45cc00240118a8a004417688790526105c7cf850d051e12c487a844507b209b40b180e704fe0a1c0da81ab1efa3f6c0138679081e20943f481e300ca015c2d08fae82c73ef485c8eb10b5a44bc26d80f91c210046286828f21ea15141ec873f000a45cc14a829306ce3e441a180e500223cb41548159036a04b477d4011801a00444138efb02c638421a1d0b9034616b400693bf019a44ba108c01d0bc20acc00f8211026e0a3c382834121ea034c07f86711ce50d06280867a862f01ac04942118566007c2fa8295286a1e2a0d5c50d082e4cb426d952324f1059e7a8904502b23c4a090c2b3052a007a00ec2b3003e0a54159801f014200b40a08167035617d4159801f005a04842f883d9217205040d382110d860b8c01380d7003a05e43c58fc90ac23ebc1a086011f7a2194433850d108e228c5388c670ba604b421185e3094e43fc7cf84f50e2a0c5c1a187708683140453841ab8ae606aa0b3c0a10b0a17d4159801f005a04841088141266200743c58fc90ba604b4211858b21fe1c540b34317896209647eb84c71f7a111c2758c4884b3193435394290d79059e0b3825911562114357860084b342f44608abe82cf30b462083c302cd0846a1a802c8357145c88e412187b2048498a81b524ce06aa09dc1cd031904ae53582591411038e1d4859c803f007c0718023028602c409d85450682285c18b8865042204ac171956486830d5c1e794b8862f42c49c642e38b82170c503413b803e038c011814301622ef450b83cd14f6170487a82e302762322185ce1f027642c443292b32aca)) (q (ReplayFast.packedGroup 6 0x16342f6832483bf17bc8c8933b03bd079e0f38a8f017a2a420f3c0b901762d1a0f2c4b7080600120eec01115c10676062819c838717ac1f541a1814e03420cec01107322daa0cdce13028d031635580c503361b9422f9066833711aca9b4187802253820c1c01118a105d61cd83ac82db17bca2c414b802231b20a3c0111709050e0088b40826f1c641d383e111a2166c3af412b8d7602f42b2886e824f00445e1412180223042014c0110051047e93781a706fe4f4a08bc5d10bde45a4178819081e7004461540db8022037c06e8be88197004444240b780222fca059c5e91361015e3c18b6680830044631402d802230fa011c011258230fa00fc011186d006603980772511004600880190046007c5598c0b26420a3c5cb4023805a008c02080b70b86015c99c87c91032219c059867680af008c02080b70b86015c0e18a5f0d721d8c51940b780322adc55f82a3073615441978819100e282409b85790b062b740408ac88083008c2c2804100ae29d49988a1680af15dc01140418046010410a8a5e808300642c28a088047008c02b80b70082070c1678bf1146502de53d80cb10f5015e011801915c60064504889b06f501064b4840a8047010405b80570b86036c01186b90ec628cc3ad8b9a80af02dc02b80418aea0064ab5804080af170c06d802301e60284998821500ad03ce2f08969264a28ca06dc28f003d02de05b801914122afc42b81e6816f00642ba8a0880af285c57f83450ec5008e00c8abf1742217499240198032008c0088c0b0a0200b40f38bfe80470064011805707fa04442e08137033a1f4c1f38c4b114e500202bc01900ae008c2b38c6480af0064008801f026e0a3c0e983bf187a1b3c3b680f300ad02ce008823e81630efc0a54081a8020ac48be40578daa1c6c0d8858525fe14c41b68f5f1f8209647e140238046015c1fe843d023e00642e081210a521b841ba405780461e3c61c4023804600b614a801e8047196400c813718821d641df8c3d0e2a007c1478ba10c02219c4038023182e0b0c23f4023803204dc6208759069a0efc61e87150c0221a43cc875d0e56007c1478ba1003e0f5430088690436219c40383a3003243e497f80af022a0b44162816d16ca0a840f24019803200b40088a51004629c41a3850106d61c8440f8111108a18040d7954a804700b40118a17003e297c880933725fe047c061811100ae070409182ee805b0204535802d0a0e004452886d90221020600f829514bd008e0118019802229ec13c88ab108a006453840238046176c1df808114be064c1e380af10a90206ab58023805a044453585bf0bca141c2ff886510ce211c2df817514e1007e05980b70102008c00f80b1154e0b3c5fa40b3816615d404040b7810202cc00f811f022215e40118bed0a02180443587af026e0ec430e85db1126149c05788b729164ca2059c02317da2f6c2b38080815b0d34a2b4081948a008e00f80b1004604dc056876d074e02041fe800701664ce434c87c910ce1f4c00c8c4a816717043b6813710022b64433886b01c2228c3d780b30ee20c445644081803e02c40568023026e020400f80b1015a0e9c01180b702220fbc2e081371872006418d886701b630ca05bc01f01620ff4056408187f60202056c023026e007c05880ad022e55ac5718969038602da08bc13707f6440408880af0af255ac28a8c64816f0f945e240ad8046007c05880b7024e045c09583c515c6170c0564127816e008c00f80b112d22afc3198857270902de011801f016202dc0958c41024e3192095c023026e007c05080b1035e552c357860110d621c43d788210a7e30e436e80b3186502de011801f016202dc620853f103e21149c280cb8a02319205bc023026e007c05883bf0d9e04ac1e2853f0662205c40c881f0b32166c4058845270a140435780cb0c820bfc5dd80b7184d04ae09b86cf0af230e436e8501256621ac3d7931b016602bc7fd8c32824f0f141cd880e822f007c0588abf10ba4e5a05bc37d07ae02da011c12b024e008c504801f016217043b682b3081609e453a88ab0d32211408b412b8046049c53d812b14be0f140a1411794c6045c538414394be28242e1801f01621004a6f8a7514e2207c0d785e3108a552c2fe412b824e55ac53d41278046007c0588041859a00b45048a6b09b20ad2011c01f016201042e083a7024e04ac2e0802314e104ae52f910114e202bc1f387b312a9049e020801f016200b4040c3fd0221010600f80b114f6010453880e10a0202041cd89e7103a207c36787af108a255430080af1ff6552a040ca5f21f20fec05783010221010600f8a7b016200b408885e114d616fc2838041052e297a020c3c50305008e2f183c50081007e00f8023161d007e0118081003e049c5468a17162e04dc99c89690f922cf443386990fa62caa093c08100462a345a18127142e170c2ba8aff21522c9a093c1c30bc202040118a8d1686170c0938b332ad62c9c2bb883912bd049ea1e8957164d0206011801f142e2c5c09b8081168617041d383fd02222cec00c831b10ce2cac06dc8a3030d02060118a17026e007c58b8921077e15d461e8b270dc21c5485692ff21f220e42438493068a1ff457f8115015e205c40d85b50ab20b1c467855d0fca23f404687ff0f320a9432780f90ec2463c33785690d4e) (q (ReplayFast.packedGroup 6 0x91c1b28119286e02bc1f586cf1ff602b41094011805a00a40908029068a0a64147835f00224bd20c5c5dd0f024bfc87c82c10a62062a06cc4a90986156497f8029022a12dc06c90cd0c7505ce0a581d9032e05cc368819b12da09bc1e08029096d09be368819b12da035c159871525fe0bdc08a84a902ea130a0cdc02906c600a406b8299051e05ec07082d105820b5c2f881a506020bfc97494e882e7052c0ec819705de00a42ae83630336157401483631a06341410980871bfa026c14982191eda05cc1f3848d0802154c2ab818707be09bc25341738aba00a41b18d05056a14041a0848505b60f2415183a9023205ca15ac55d00520d8c6818d050242155c15a851501720d9215ac395048e0bc2109c3310926084c28182470569066e0cd8dfd01ea03e47368f830a1a034a0cdc02901ae01ec1e5819b09b60454810848b092a1ed416043cb888a035c0fb86a3044608647c38f571eda1924339869d0ade21fc7c591090de23ccc8108f7f082e034a177c6ed0e2a0bbc1e0c0d700520bde2ba92ff06c60bdc05080cb0e7e14c42bf904885ef4cdc1e042ef87f612a42618559073a4bfc01481150a8e12da162c9cd0b6a0faa155c5f10c19076623d81d9029505ce0b980b904721f3a0ecc02905360b140cb81d92ad60a5415542c5aad60b1428385090802135c3e687af06021f840eb42c582fe55ac162848d07d6135c4e685c70f9a1f2c421880905ee1c543bd86b125b20fba162c121075255ac0bf85b507660a8c199811903021f2c40482c50e2a17543be42ab87f613e425b84c309b2153411c80bd07464b7c94392ff05460ccc3588715022a4b720cbc19702960a54155813301e50aae07983cb0b06066415580dd05dd160e3ec87af008255ac16380b70fc20a6c0934197832e00a42ba8740832f065c23d85830a02156401485090c76205c858942f0601160e016802902420e6c4be83fe88f71e140a540ab81563baa11ac23522e5058e2c1859902c61674720416982d211ec60f44878c4e56aa1a5c487069a0d2c1f24487875a0d5424345b5817a02e419740c1848a030228cc5b50a3113d64e684f501722ae22dac68b009a42da02fc1f700bd16ce01683c5016d16a6044808707c9169e0ee9437058d169644489e68b430c4405d830a87f30d641fc42039ea639640ab8f1883f7080c6f28ec503f63af2101c2031bba07f46ed42038412080a2cec59908a239422cdcf5d205253b471145998b06058c233844f1c85058e235846902c51616822904d08d638ca2c1c7232a3e11b422b90728b03120c93445799f86382c0af8f288aef1694800454186aa0d4c5b244b386a61c4a0e5c70b0395125e1da873688fb0ba41538366849f093c716442b88a650821fbc337233a292210fc21f20750eae203860e82ab0eac495866b02a90fa639f80050bf22e021d7c58f227505a623d8133165d05960b48f2482b71c940ad815702ca3c920adce0502b637b21d5c92b0756117c2238e42875738ec2299056872f169c939438f896620621b2c39f0ce90c160659050856f01249484297885630ea121c45308be40f48ef903083b300640ee41d7852a02da0e9c3a925ce094a0e0c823268a468a0cec10507d206020bdc2f107561504042802902f604641a4819b9dda37f413d8e26821f21342d691a48217382473c80f51d5103fe1e680dd0c7e4e32060c9cd014b02e4569409982124bfcab583b10bba1e143be853722161b140e9876702ee43e475d815306ca14c418280990dfa12940ce401990a20062038c2c7024e4bec0a5402b8756038417f40198aee0a5414d81d9022200ac14b928907a6069c2d18893014603b403888810216006423e85af076205dca6680a5071e0304a4682b7230a0ebc21e81270242052c0a3857f0e3202140dd80ff0a62386a060c3f5033502961cb832b092e090a015c3b1028a00ac14e947a80570ec41e9814502ee075ca5a85af0b46224c9458045038202941cb810f07ee412c015813f018207640cdc29d0e0246840cd41d7828a075a2bbc1d9058115d60168029068e04822b4c3530059159e1cf94048023004456d405d80220172160c0110581084e00882128acb0044a3f455d8022502a2acc01127ad155e0088bce8aab0044517455380222e322a6c011161515060088a408a7f00444f4453d80222b7a294c01118ad14560088ab48a1300445fc450780223082281c011183514060088c1489f3004454444d980222cc2261c011163512de0088b14895300445914493802230c2246c0111729121e0088a4e890b00445fe447f8022303a21ec01114f1102e0088a048807004453b440180222e621fec01117810fee0088afa87df00445db43eb80222eba1f3c011173d0f960088a2287c300445bf43ad80222d5a1d5c011169d0df60088b4886f70044575437780222d7a1bac01116c50db60088b828683004455d433180222b12197c011159d0c6e0088aae86230044549430b80222dca180c01118490bfe0088b7a85e3004455242ef80222fa216dc01117ad0b5e0088b3685a3004460442cd80222cfa163c01118b90ad60088ba685630ea43f342a5854a0ac415a81fd1e8e152481b42c380ee01a424f42b5a036152479e42b1a08e07f480f42a59fe63adc7f8427981ca0702139c1571df509660e090dc847f384431b8fc8842b) (ReplayFast.packedGroup 6 0x44bc20b858f00421bccabd820d2475003614a8141001a17bc065802906c500360a0810f099e137436983d92172069c48b800d001e158a087c29502da04ac087803482db0504a5580ca828304ac01a8141008a5002065c0110eda15d4065400da77e0034066412b888a0a54149809b02c60d9c0ba812b088a05b40b980e722620a4c14a836702c6026c2c281830f161db400841838be20f642e683d10c2904ae149829506ce058c222809b025605d628787050b5238ca0b9c293052a0d9c0b1873f02e6143c382830482e70a541498445013605b4073912b02c60d9c095c12b0e0238cc12190448257182c215812b206505b61ec82ab232200443b68295052615d4065802906c1032e065883a82c7058c1aa8351067e294a0b1c4b31c29055607c80f71ba1022e045803482a3128c0b18034829301dc0834023877e17740c9828f015e008a0a2c3bf22e21bb2011c575058e008c05b804101c213ec3d840f1893e055401a40b1877e1db400885dd0162051409f84fc816302c41df86cf087a03c40d980e700ce05243208035189a1644a6441498eda00441eb93f2823b06d401a40f18eda4a1400840b1877e30f43b6801102f21d9c9e281490be2145c63381af023a12ac29880b10f4a03c439c93050a4d026604c8174825711ac229903680c3161c01ac03500c230ca08ec149278a0bd427491b4810713b47d4407587a617bca3e93092b1a1e2414a811d113d01860c184bd00e900e6a4994ae806b00e401a818317be0f140308ac901064b043c18ba9044e02e4602836514c5020e01a8bdf00ea060c629838f1db901860c180390a1e00d45ef807500ae314c2c48c4b249a020c59540398306018456481770ba201741a9812b00ea17b46228b2b0072314c3b392c10f064b7c26a822921f20dbc9374039806a2f7c1e285c502a200e4602412b80c22b2403a83c700ba0d4c01a818302562f7c622815118a605b45d4839d017a1f7c40e87fb0f06191496f4151830617141c888d082570f1c02e812b1809018662294370f9a1ebc05d803517be526c625403580c200d431e8c4a80c3060c03a8b2b00c20544564406180c2314c5318035297a4e8a030c1831656298c01a85cf0cce2b243c1835300c230141dc910b0d62038c1138c4481c74e641b980e280c302e403a839d030604641b2818103361f349e289270f5e4dfa01acba9006a2cac0308c05078e298c095c12b0c75018601a8b2b047a00041da8061159205dc3e08a63183a05b462983a125e20ffa0b6d2c1030504ae40b90b102d901865318061025505b6a178c4a80c3060c03a85ed03b100d60308ba9159205e4531816d18a600dc1508173180a536408c83450b8e0dac622881921c6201c01a41739592298c0b68c530002204c0cd9439287631120b6c07500020e7c0c185c929b230144098c1d071e5142095cc45286e1f2440c93a105162dba030c18300c22ea207ac35905a502a607a90970152426a07ac0f50e8e1d4c84a40f5a1321d2484840a98e9a424a03aca6300ea2b240548c3306a603d4629816d059e2dbc60285c90ec62ea40e283b5025604541fc8c1d033609242b592210e2a1ac4057939e825717241cf85a505162f7a07acc4f14c601d456480a918660d4c2bf812b02e63014a6c836b07b6165c2c985c7102e206c05c8c45108e086c3cc8ba902e2438c07a80fb0e2a312c279851b0eb905ce095839f06a60dac40c94970f921ca40c08c4501724442095c7670ace2cac1cf8353023230141dc94970d620dac40b8819109e1f243fb9437188a1b5c5d480b9261e094c2c98595046e0a448258c1c815301d45648c4f14c615fc0c1812b180a04641d2834d01522cac09a94fd10ea18c41b887bf18a6201c15e80528153298c0958c05069a01d45648119189e15fc0c180a92b1a05cc629412b8306065c3c4811c80eb065c0958c3303061744945801905da0a746278a630afe2cac09a811516de026c1aa8085097653f46f687bd079a45fc03b8075216238046fd940303e504ae627824118a6298c0c1835311162cac2f783d7063e069ca3e83bb027e2ea40958c450a72149c8b481290a3e077a120cc4f03060efc18f8b2b14c64f7c120416d989e314c0c1835103ee0f741378b2b032e05b418f85d10c3e0eec602846f06d243cc5d4416d832e314c56485c906a2313c1378b2b02f2000453182cf180a05b41e28bdf10261d8c5d4416d86a2314c627826f1656298c2bf83a107c6206c10d84bb03060f5c0b6426f87423274531424d86d243ca0adc15b00b9091e19e8bf68427084c1a783490909084e1ba8345075907662c4853883ab075405441bfab2e10920cdc3c31839065e2668c4f0e6a30720c5c093013601b424d418783fa06fc12687e3110e24c20bac3b3296d05ce098863082af1e0c3b540f38ba245a40c8947700ce06a2008c0110879036e06d8485073e0c6a06dc39b074a0d0206cc0db0a9a038416b408181a60b147364011829607640cb81730022177404087810e2a062c06c4081805a02b41a28029030e0d8c079808104523a72040c2a30aca18ec40e87af1032201c40b880b068a0efc61e871502ea04543d280af01fa021c0ab8863019602040c140ad80520482008c173029607640148011024200b40568515080202e41ed40ad83ba00b42a8881b043620643e483c3068a))))) (q (q (q (ReplayFast.packedGroup 6 0xda2094c12903c103b6288850d053201c427b82930aea0b1c093802d008202dc05e881081d715a41b494428147028c076800d01d506ee7c08f8304a637f20cbc19703762d6c1998b5483774674123419f9ba607946ea419985ae37fa0cac1210e32052a0c5d06320ee090c726416d9f660b647ca416b85a2032c7d041578e221cea078c04901e104a63f4887d05e1048e11a8004821b07bc08690350a9e4122086c549043d04266fe8f8502be3c7a04cc51102ad02360c580c480e30234038802104fa0a54105408d80e2008413e829501de1e2475840759ff24a74134910e80a337e407c8e98807702240f1820e804301c401085db25160a6c01080ad00e20a7403a811500760f942aa81bb03ae0e9c88080af29861fe438c92ee8077008408a81290246023414e80ad05660084038834b082e0a6c1d885db032a00640eb957d04aa050c02883cd01ba026403d8849218a01b40b58e9f1d323a6c75081350caa00ec177867f104a453c1724099882e1434a7e81110b1610da046c29d011a026c010801903ae0a540a180dd01de3762010c0ad056601c414d8295053a00841fa83f30e0a0fb437d843d013248e40c1810904a23b8c00084ab021902661a58099014b026c0468dfc813319047fd9401095a4fcc26d83ab0199008603a80ad0566075c038829b053a0294188837d07ca02642e482390172074c358802102120a74188829b06fa02e40568075274600843e888ad0b920e9c0388295038a55448bc802b1d19042691c8ffa814b029405682b305360a740dd8555010a04240c185431c21042614d8a9f015a155404281191bd202b403a829b153e15542ef87d1115a01c4ab59121053a0e9c26d81c50135029603a80ad074e0acc0eb807105360a5414e80a529fe3d740848df904f6026c71394012456023a084c0fb02da0c44084837c82db02142aa840b0213530ca0993a2814b02b4159807105360a74286809b011a539c6fc4099862204641f2408d8112021c1f24075853601c4ab5829d07fa0db40eb8403010a01d400c82cd01ba00a423f81bb074637cc07e879d298501d6201853d01720ac2038c08d00ea075c14d8070811b01d414d80990eda0ecc3c285d5002201743be8715011a077203ac29b00ea02644e687890536513204cc0a50052075c1d8801900ea0a6c14a829d29f6026427d80e103be03bc1e685eb1d323a8c581819f0e0602f4753820906f9026602e80a503ae01d414e810901ba02640b6808505fd05b607e80af2af902660eb80dd079a00a414d8295053a1ea43d590b10fee0664099816d079e02640938647029505b60088647080104260ef80a580320a6c14a829d0f124a3c0a9805d021202940b641098212017414d928f299a54f414a80192822174414e81d5010a021c57483f10222053437441098212017414d829500324a3ca088075053a13ec07081d51d461444043410980ba0a7414d928f052a0064a088075058a0be45728af10212460c58684e70f550be606f831d16a10b163c4805d053a0a6c9478153052a2d34052c0851c2101d6182829500ea006407782f901c2017414d829d16ee02140ea80a509b1075618d928e814b017414e82f9060a01d45bb808501c23dbc3ec87af01fa02bc94782c680eb0a745bb829d05360be418280e100ba0214162878900ea0a5407780a5030a17ac1c984f705a201746ec88c304f6316c25886e8814b01d4182829501de0a6c069870f05f101d614d82f900ba0b14ac68131060a1e2404280e1014a01d43e687cb0f5e086c08184f70c3615cc25d4075853607545d88a9f0f1201742ef8b91254201d2052c29d052a0a6c17c805d058a4c2491580d3010a02946e7430580ba0be414d8295053a14a45b88bab010a0c7c0698acb075202e41828b2d261248ac6e7431f96e2006494780ef165a037418e42c587d60b1419782b1875202b408c81bb098e0ac218ec0850637054c6ec430581ba03f437187a90b26274a0abc58d02ad0c061f08c9d06f50bde0658fa285eb172c18e42f1888a1a72177c44524390b962228430806b11c401a42db88c600d216cc46500690b5e23080348113022401a42d38a0a00d2168c4ff00690af622f8034856b117401a42ab88d200d2151c57d00690a862bd80348523116401a428b88ae00d2137c4550069094e22980348493114401a4245889e00d2121c44d006909062258034846f112401a4229888e00d2113c46d006907ce235803483cb119c01a41e38d3600d2060c9cd0181077e00c814283b304a40ef41b58cfe06d209dc3b70275071628682e4836b019438481e283370d3c1a2833916a5065e19b83f7143d064e93495670189062632d86a883070054325418188b600d20bace071f6603e4753417383ca1c320b6c16d0f6e2b920b6c0dd01be2d32043c087006901e634980790bda4462060c0c117650556a6881551bbe398a0a0c2351be104ae034946323660532062c0c5094a00d2087c0350ea23e7a065c4290069023608780ad074a04640bf82c503021f4445687cb1012034c04690db01960ff2087c10f015a05fc16280d3069a39b2087c17f01a60b14056811906b60df4185818906da032e3c28e80804300d40438245005205fc08c80211bd248e46e74021897e399416c91f2801f0b0409580350bde4654160812b006a17bc006850d1ff6) (ReplayFast.packedGroup 6 0xb1c05e80e3013e077405b82930031018e0118127005a00340148121073615d41b588190f9201bc031801880df077400b87e680c715d40068023008200b41b580630d4607dc015881b0f32206440387f7024e00a4090853f016205144b682c70e2a02f41bc81bd00de01ec06285730b161f943b080a105261cc439682f1016e21fc35a809e80df008c09382c7017a20743d780810209018e40d821b103a1ebc043806102e2045400b87a5016202bc16382d3020901060118127005a00340148121073614fc2ba878b029606541b590ef1032206c0ee88a30f3200643b781f70d621adc359804100c64f14050857f0fca1d8439587310e5a1a5c2f3887f05e2021c2c880cb0152395483f820d087d018e01680d700de018c36d856d050e02da037c4f70056021ca1240638e0e1d5411886a3010e38ca011c00d005a0a3c2d980230296018c14c801880470a3c368806f00460772037c00d005a00a409085b30c7620643e483d702fe0d942d380af26623fec050804100c201ba011c0b1004501be207859105ed018e0ee88b5015900e61cd87bf0436201c40d92da8063172c2c7852f0a3a14b49304019807200a40188019007215d41b480b1288500e601890ad0032176c01c819110da3cfc06181ed053d00e601885ef06fe06a4a3e8039018e08ec05140398062143c018927b06fe076410f840c806343d402e803900de018c018808680c708442f78019015e03941eb9191034e018c06b81310ae603f43d6821b047a05ba072c35f1bfa066c0cb406f803200e402e821300de0d7c07280851bfa21242098069034a17c416040e580de0eb4185801906ea0ddc1e184d3002101be02e8019042600e403780e51bfa02140a340e590924ca4209406f80320da201cc0392156047c2f785d10ed201bc00c829f01ca0cd201cc20500320a7c1ec8039031e03940738334831f42e40d185a3031e1d3c7f5423d80321e3208fc5d10bde047a0ecc52303b108e61b48322843f1bec2714211842201a43a7841322d108462f7926f034e019c1bf947a802f005c0ee420f9386524c0a6420980da47ca0ebc1d71f29003e007906483df018435f406580ca10ca0f0c1e120ba38dc145905283c3078416d824320e1078671f82371c8d077e2ad843a83af380c1218fa083ab37fc1298f9283a713bc2758ea083931aa429a81178c46045c0099128838f11f41b441c59b2e07cc6d341b9837238cc822825303e640f48ef904c838337fc15a8e06837338cc81882bd2089066615e8f98831707d48c5832282f74ac49278e2121d905b6380861a826f04dc11482531c7904de72282bd20b504b63808150822f189421084ae820311d429781bf088103b60b68e02819338141378e00817f42440f990868133381c0cc8e0481133e7c7de82291f5d00ee7cf8fd1056a3ef201bcf811efe09047c34017823202b2007ce4f048641e2006c00d0166005c50b807114be10f40078a7b006e28cc01d808914a2187c1ac8a090b92505c85487630e2a29140e081c904f10226038800f14f6005c50b800d07ae10f42f78a5f00ba0d1c877871906d6282440c88a3034e51f48a9813f0d62149c2878250807701c452f8a2506a200dc519800f14f6003400b8a1700ba10f42e6942d10321f249d18a090c3e11bc1268a50806f01c40078a7b001a297c21e805d215a28248778a5101ea28941a8942d103220743e488a30fe6430c9c090bd022a02bc38a8497137206e401d400f8166005c50b8099148a0394044800f00e2297c006843d0ece035c2f7817900ba03b45198037102608f436b83bd055a2944064834704d650940e380be81db003c0598017142e026452280e500e2297c00683d7087a0bcc50480d701721ec41a38351038229445128259025a099204cc07114be003c00b8a17001a0f5c21e82f314120e7c05980d713ce20743d7810101724b045194089802e285c21e85ef2329003e00b8a17087a17bc8ca82d114e1003600b8a1700e210f402e808914e2143c0768a09022e29ec960943502f628cc00683630172003c742809905a1045e0768a09011201c452f8a590786172414790a7146503b621e805d00e2297c52c83c300ae42b487a8a7b1466294435c8136811303b40598017142e017421e850f0112282408b924d14e214ac16885890a5e1cbc202873f0315022652c807114be0cec0388a5f038a29ec1d08a5901da0f0c05980d711b20f7c519881d14e21ebc1688103011220fa0e2c43d00ba143c07680b300e24b04a1a805702f628cc5388a5506c6282405c82d123123a12076c43d00ba142c00b842f142d02ce21e8017142e17bc02e90b907ae143c8d58342802f03b45198017051e291200bc07114be005c21e878314f60e8402e850f016646ac53a401781da28cc0388a5f00ba4dec53d8a710bd6005a0e0c07114be0cb41a3835106762944512826d14b105ee0388a5f00ba50d41a38a5081db29c4038863d14bd03ae27584ed1d9d00e60158512803f02b401582c700ba00a42e380bb023200e427d94d9003d00e677980391ce5020602084fb058d00ae03885110a1a03b40158211005203ac02e402b8a2200a4076850d00ba084c0e28081051e1bf47c4817b1cda51744e1825f22f207040158e9c82f705ec02e85a1010a37f4245922b1efe3a7425c80e10a51071607685110052)) (q (ReplayFast.packedGroup 6 0x6e41b4836721ea125c06980870a4a38046e780cb0059016e02d862101ba34dc26841b980ba00c4419405b81b6016c1b48409013606e202dc0db0136016c1b381630371016e0e3805b0a5e14b415381d505d23fe4369821683ab036c04d837f03aa079e0f3820d0432094c72c41e7a11641e41488e4e83ab011406d90d3234e388438541c780b60114297852d01b6026c02e913b03aa0da41b381c7092e0edc06980871bae079c0278e591c9e434c10cc2490419075606d809b03a9016e022852f0a5a036c04d865b0d4a4a34343805b22764a4410c81d58062075210cc0d706ce071c1c084070186029202dc0db0cb61a94340928d0d0e0114297852d08461bdc02d875506ce085c0e393b72a2a125c1c0829f051209e4154421781ae561c0de80a480b7036c296852f0136016c10b81b904ba167c9688162842f026c17381d480b7036c04d805b03ab10240dc41c983aa08a415e8e0083473dfc1148f80833b149407281c90346002c0049129044a188c290819c842b21cc993401180da010c0084213884e026c0fb82310432088c1168eff1e223c047818245042619fc78a852d0086452c1738f172b123b9c15d8e91201213b43f7883700ca042c58881351499084e1098249056a3c1a109cf0d04523c22108c0d702ee1d0c8f6853301a1083684081f31c89080e1b4870b06cd005e00b929102a1040608082031c8a0914727420385560a2c83c4101a10e3954129907e8133026408082d9044e3e5a04ec0c301ae029203dc07b0f7607cc1014011813a0042055d1ed01560cd2080c101013106d6203815a82cb08140a841178132040411382d902c904067df82db1f310326064822705223e8a020c10123f2018a00bc041002e44c2020c5250002145c07280d7008216ec08b84250d5200240da41e181ca035c3d041818546032c8384101830204020ecc04b09c6138437985ad0121018e0f0806303c2076471c82291c8108160848525032507b606b80a283bb1c0438180ac83b3078412982bd20a9071674f8ea505ae3a9a0dfc04300da4d7a053c0cd01a6029ca594181830207940df4181838a09140c09056838b417c11b9072837f040413782d720a506d606b81b50082002c346417d809605f487241018202417482a824920cd0406080907104824212080c229056a41ea008c101002105b60b68010806300c4008407580ea00420dec387002106d617a801080f301e400841af842a0042095c12b002106a68878010834706fc008419d8a320042079c0f30021066e1d78010832f4b5c0084195865200420c8c5770021063e1cb801080af015c0084187891200420b7c3f100210596315801082bb14e4008414b847600420a3c40d002105161928010805f00bc008414388220042099c927002104c63638010825f26bc008412985be0042093d0b70021014e029801082435664008411fa582004208ed191002104369508010821749bc0084109a3560042083c1a9002103f68c9801081f745b400840e9a32e0042073d113002103962f6801081c7181c00840dd8c0a004206dc58f002103662c6801081af172c00840c78f060042061c5ef002102ee3c48010816f143c00840b18a160042056c61b0021029630c80108147185c008409f8c2a0042048c613002101f6308801080df182400840698ba20042028c5cf0021012e2e68010808b1624008402980da041a013c0a1029e1cfc086402389420472010c06f0145007e152820703f23d0200bc00925210046010801f002e08b400b80110aea009c0118e9c804f004400b829301b1005e0088575087a005c2eb801f00520da4052814304f6009c05880a0804f151428b858b0f3e024ca5f831700da01a474e8f6d1f023c7c06e80df026606d200fc011005210f42ba801f06d202946fe802b010a3e0c1d6837506f603e41cd83c726820c0440b858b2162258c084401f803e0044011c29301dd007e00f8029087a15d403e808700561a8c0ba8293016e008c01380f91f063edc10b8828804f07dc74e8ea31d560d8c10b822100a219b41768e9b0c9204a2011c6ef1d62004406c401f8aea37f46ec8217052637ec05b82711c161bbc7084017805210f40ee80db002e007c1b48023004e01140258091053248e2048c3691fd613dc0158755042e088437e86f1010e06747038df90216382c6fd80bb030d012e0148023087a004400b801f06d202b40134045803e00a41168368804f012c0158ef3008a03e407d8e8d1cca0a648c440238052007c1b4843d002e0774008800b0012009c04f802b01223bcc6f480f900463a3204fc43d00220774014801f06d2009c00b804b810e01161168de8804f009c0fb8045007e0134025809f0056021c6e78dff1bf202ec05c865521fa453204fc03f008a00240058feb00470a4c074401f887a005c2ba8eed003e011401f8e6d1bfa021c07d802b1f05007e01480110aea10f400b8eed0306466478f94430046007c04f80a0803f07740d7801e8047021c4a84011804600443b6802906c615d4a2140b1896204d478f40ada2b604ba051cded05f6042204fc13502850206039912c80df01ec084815d02c9018e1558245030238d2020c04100c6366c1138c8680c70aac0f28c8e80830714645400f826e003a016c9cd175602e4565402380e215d40168023024e010403186b10d9e) (ReplayFast.packedGroup 6 0x25e02784770d0a02c4025842d090211dc05886570f4e051203ec0d923160e62023c1f7008e561c023804f08ea02c40a181f726c5011e0fb804f014601f404b81f70c4610d421c804704d2039c2d680b10481011e8f880b101fa52cc2628047088612b40e881cf004a0b2412d8113061a08841b34097809e07dc02580b1014601f404b813d0cc603f43d3809f01b24464133806129fe0b548b79550812f012c04b40a38162012c34284770cba04f404bc4ab0c0609a40d4407d83ee01f403694f280fb01f402780b103ee031420c841b1fee4bb40a1407d80e2013c05881f7090611d406c918b00c2028403a807d01fa017c7fb80190c46121c040911905860c9c0b1824f011603e404284051da1022e0a08e3080fb013c05881f708ea018403a85ad04d2090202fc0b100be03f2030c26104be03f202fc047014d013e0fb80ab009e06e40158192809f013c05b80ab03ee3fd410f404f816e46dc0fb80610146469cadb804f012e017c1b3820301720f5c07781fb0d7e078c045802b0062166c27780af1cad013e05180b700c203948db804b03ee025c02f80b5236e01f402740a3816e01840fb8097015602dc03080c501ca012c08b80a281730f54101406183ee06e40069269236e018470b40b78e06559c072804b042d02ae0fb91df015502d61fa80a4815f1bbc02740ab805607dc05580af0cd23fdc0dc8142815f46dc0fb81bf073102ae04e81f7037e46dc9b1889501561cbc07b40ab8df604ca04ec1f7037102662b0814e80c71274031405781ae06e4048404d8096027a01cc00505ba3f22018c071187202640558031005600341a9804d028e2b6401c8c650b921d8c5dd8299037100e60068353015615cc018811f286a033c5dd8c0b0e2a02e408c83650072531c2ec829316f9013600683530132012c018802b1676013456c8197073e3274630404d801a0264018802b00ae01340998110813300c4015809d028e04cc08880b50131027656c80b70eda00c40158133013a02ba05bcc3900ba0d4c62c8c650b8e047c3b18bba816b00c4015814700ba02ac08f80b501b230e45dd8b3b082a044205ac031023e00ac0a3805d010e30e462c822917762cec1a980bd073a231c9a040ab8062012601580ac807b41fc01bc249212100c60638c65033e031c05d80af033e318405a80b7033e003401580c3025206e4074800106a605e41eb811d28fa103c0d3813f006e2b641678c0b06b203d47c181bb034600f4018816104a100de06183d728fa047401580e9000204a40bc80ab006e052c02481c8816f02ec61c40af98c2026661c8a71009b31944458b3a805b06240c6402b816e00ac02e8087005900de079803f0e8a5624085402d80561c0c03887050132026c8e38223052614ac01b802d018607b201bc02d018600ac02681a5023a041cadb874507120f5c170824b006d02663828e10805b01c401680e1015d00b601680c100561c0c04c40e1852606e2064c127070a04c2016c02b016e030402e80e1005a06e40648705021903260508525054603247df402d816e00ac37f8189252200b408681b481c30a4c05740c1815e00ac149809a815f01c40908b27033a048401580b700ba021c06084f70206090c070825d03de0dac034881d10361ebc10d810502e202bc05e81150cfa2bc2081c0b70056017404384f7020506760908b3a8207040c3d7881d1959048601580b700ba021c27b807106ae082c0ce944f020630e45f68bbb0f5e0e74090419d841601c41ab80b700ba00ac04384f7023e513c0818c3917da31943d783a1024320744f340c1841603bc05b805d005603040438cbd197637640ce857124d201b479d800b038a089409041e1808a0782060c26b0056099404d8299018109ae07780b700ba00ac0438e610ef23762060c0b70181099601580b700ba021c0778de101de00ac05b805d010e09943818de484cb00ac05b805d010e03bc1378de300fa379a12ec3530c8509662778ec684ab13ac2788ec884a701e488c80770655093618194bf02a1091e6fa80f91d2d091601580c301d1090e59680e1160903de2cd80f703f5090602584e30df6029211ec7a7013d05b60b6815083af018c15b8150833f0434382810881ef03dc07c819e839307240eb423b8e7e1a2439d871106410706841908f04a6397a0ccc06902dd03b60768199038108de71e81f320d908c63a180d123d908a616882d318b1013602185bc8093012402691ec84430f4c0a7421f808a031405880450131025e28b804501ae03943cf877f012d08660dc80ac841b039406c809083ab0a9c86992f3290506e606d820d0371066607681f3033106e606d8045013606e410c8dff01ba075210cc0db013606e46ff82191c0e0ad410f80ec8433036c04d82191c06087e03e8e108433035c27b82178e020292108cdff008a036c05b81d59c06072415a95671c0d06e606d802d0372038c000820d00fa026c0be81d4841b021c00641b981b60174043851d0a5e00b407180db0002068403e809b0372071c12481d58e02381a0d0c0d702ee47b43a185bb009206820e3c04501b631e4700872f1fd6012402d41b981b6026c016807d1c0505f628e852f02fa108c108804501b631e4701805b04923fac3978e0080b7147406b85bb0cbe4a02016c0710a5e14b406d809b008a028402d805d2276))) (q (q (ReplayFast.packedGroup 6 0xdc00a804d004a0064001802b051e012c00583690812007414080490476101c0a680932a7a014a024c2cb0395002e001828f004e00dc012801900d200ac1db947b001601240a6804fa2fe51b2024c2a7076e05dc01880030056072c140804904ed002e1db8177090e002c0e6813b0572034493e80f08017002c00d81b6809706640138037002a0064001835d04fe0aa48b581cb0096000c015918102ae06e40ed4027803206e4013403782ee000c015837f07160e341ea86c902c60a0c142801c802b00240cc80250032000c015828f299a00540dc93b5004e0da420481e903961b3411d801d02ae1a7c1264015804a000c14794cd002a066400c82a9096206e401581510dd64ed41b48036809b00ac02681b9025901360dc8701033200ac26483170dde006413d84b106ba0094001805903fe0a3c1ea832102a6012e9da8368807700ec0188a0b143e18f450c4025837200ac056804d004a01e403380e50096000c14780190dde07fc02b804f029e07d487a83d50471013e0278003065a46040b1405780561bec3d384c100f216b403a8398804b019c0dc804d01ca000c147802b0b5a01d40259267003200c40a8809b04f612c436f8025062e02b437781ff00ae0192033c1b903b9019604b804e80b300ac1b38163003901360dc804c80af000c19686cd02c5014e0158154809f00c45b281c315dd0136015819480970064034802b06ba012c0dc80ad0e020544040807322d61392025c01906ba53d401586fb0dee012c07281b9011a054420b872e809700ac02b404984563692023c0a1007a0fa2021c483013500860a78020804f0d9c0b18026807f035c28b87c28007000c0dc80c3005604a2001c1b9005602b4380802b015a00fc02180bb0062011c00180ef166613ec42c400381de0124025864319763a749e4836706260c24187800327b1012e2f5820b096901260e18b64808f017405d8540808700ac05680bb053d00fe01580ad0df600ac056815d018e039400385b10b5e02ec3d381bd053e561c131825700861cfc18c91c300b200fa021c00701de010c002801f041618bc75293d90a96519c0f84043800e00fe01d8a24807b0d9c0b1873f029e0214045403b95de2e1c4458b64806f102400ec031003a40cc12a9040803b03ac12c9038801f003400791c7009a00ec00e800f006e00fc2b8810e806f00dc796403b803a003c056803b00ba012c0cb8581011100ee007801d1e5a02b4044803b00da08cc8f980379f22056477d401d801e026c116802b026600dc0078043012a01acac484c1003a00ac08d8f2d011e0124296804f001a059c09c803d1e1e0924109403d82b240f48278047204500de0078043012a1304015803d03c20174948852f1f5e014c1518037035500f6015804b032e01340078043012a130401580530a5e06ac00682a3007901368fc800e803b003c111809a801f00ac007801d0d2e079c099843a803b003c34b81e700ce1a3c00e82d903e64194847852d0f71007634b81e70d1e393c72f82b51c7a14b43a38e5c801f019c796800f1c9e396400e86870d021a143418e291cb639140e084eb0a9e0bf40dc81f700990076007801d0452393a00ec00f1cb2019c0328e4f00f604dc29791dd045e007203dc06700960272032c00f1cb2019c796805d0096019403d809d1c890196727862f0d0e1a043428683003e38a472d8e4503820bf4275854f0099003e007908b00ca41e403dc133005d003e03d807d001d027e1688030801f003c34282bd00620bac76a84ef0dd641ba03ec07d001902760ef80a480fb3cb4033852f04e501ee15e823703ce019c099852f00f61cbc059406780560404032806700fa422c1558e5880fb089c0f28e4e80cf040403280bf1ca90196099956680c301dc8bf4055a3da05dc29981a080a7044426f800701aa060a027c0a100a6001a017c071005e0282026d1d1237e0192023c21523a100be0658030803f007c04e8047005605b200fc04b03ee01f4026809b04f6007c915802f0256042a026c1f7009a026c00f807d008e012c13d84b100aa01c414f86d3009e48c43778173060e0292027c1f700fa007c04d804f245601c414f86d30062011c033806101fa025c035841280cf07dc03e801f0136013c9158071053e1b4c01880470086123c18b81432b0e025a02ac0a12ad6001a027c07d009e1a7c350809e809b01340fb80d90135013607281f700fa013200fc1f700fa012c04d802f003e04bc00f81f7013601f40258055093203ea02ac1f700ce53cc13f80a300b1007e0fb81b903ee01f400f804f00961bdc11e401f83ee09ec25880a3013601f4023849b09924314053828d1ff2007c26f8054814f011c05181f704f612c403e809b0936132486284190142007c2658ff70285028e0fb809b00fa011c04e80a3051e00c438086ef093613247fc90c51122025a051c1f700fa02740564097a7b64f642768cb880fb02c404d404f8922026a00fc2a5003e081c1008fe91d2a3f9a00fc04f003e07e48168549204d013e808900b0a923ce2023c07d009e02c4023847709020762023c07d009e025c20c80a30d26011a051c04b027a12ac0d6404783ee025c0df80470731025e027807d008e03f4a95839901ce02c4241818e80fb07dc051804f012e02c49b6804f012e011c03e40a380da104a04fc04b0859) (ReplayFast.packedGroup 5 0x21da011c00501ca0284061802304163a942a58e92804b0cb407280c306c6228414b90f50e3a26d4171402380f216ac87682af036100860a8807901ca0284061872f001a0a8c0028ea5041605ec11a82471e9d007e00b801301ca00ac0a880c525620c0c20b805d015a1bbc0188579003e13bc7498ea502be376200fcfb11e46057c701401d816208fc02e401b81de00661498002802f08bc00140158d46000a009c013002a08bc0dc401583ba004e0728013002e005420b8e2100560542009c013002f038c06e80db2b6e079a009c0c301ca0aa420385a3002601bc0a880770cc245fc00d8231041e3faa009c015018603940a78315002602a200ac0e50186168c2d5853b00c2008a009c0c301ca053c18a80a10072039406184070cca109423980ac8017036c007400380e200ac10c802b0212002c001801900ce00ac009801d03720542009c00b0032011c1a1400b80060064018802b06ba002c009801d0dde005a009c01904f6002c25880a10006058c39f81231e3d002e00980e501b200fa001c003051e004c0058019002a06bc05080c700ce00c4001802b0076007c07180210df61bbc01283991ff2017a012c27f2316005a010c00b002600ac26d848f0481007e00a8019002606bc05080c70076007c317836906ce0a9c00183d500ce00ac0c7815d27c601d4010825302e63fbc0a84021802600540d7801f0c5e019c015923b27c60d9c018824d06264f6c9ec839909de13b423c86ef1f510056196800b0032031c03380310056017400a80d301ae06e40848191014200cc01d8085004206140e184f4804306e406b8e771cd2373c0fe879f062e39aa00cc2450025005e03f81d301063aaa009c1b90136002c001802b015a063c033815102ca0574072912b0026002414786fb019a3b8a00ac28f0005002e001800b051e0052005c031004a002c168809b00ba00ac1df83b7002e06e40b29131008206040c480c90141005e012800b013601a40dc8016802b0094034954d0029005e004802b02ca005c031819301ca1c0404840158016026c012802b03720594898804103ae00b2005c00b002a0da41db8003051e0094034954c801700541b38369054e0edc001828f0016009400c80690332446488d81eb009e198200ac00b003201a400a816f003b000c1ea918b003a0aa40a481ff031500768c5800307aa072c8c0868f02ad0056005802500ba0064018802b02c6005402180d926ea0264050803d0bf2410c7a484fb02d1005600591ef003a005400c8069000600ac1ae806d28f60e0c14486ef041a00a200ec00b06fe0054036947a802b009402e801903320082005c199004e)) (q (ReplayFast.packedGroup 4 0xbc0078007000200241a980130022006c2af95670e5e05f40ba4011801604a4296852f01d2066c0088f5b1f423eac77882bf05a62aaa009c00b005603a40068087002e04a40228009003a004c5694017801600ac0748129008a003c003800101ae006400e801f002e002c01580a5041200ac38080ec803f00ac3a191ed299a53740e490bf01d90066005851d0a5e0152004c00b030e00ac084800b005600040bf800f000e0a8400c801b0062160489595670e5e0b4407680091fd6345402d401d801e001c00d85810421006e01580168023002c0008011038d0066005802b005e05741028fa2802f05ac01840158016061c04f819f0686021c0158e0306a60872009c02b05a60874701400f801600ac02880c70149002e03880c300360394050800d006215fc00994030fb220f400a80df005604d4005800f002e3a5c7658ed903ea049200bc0e31d61005634b8015010e0b440658034801f003c00c8bdb0026039405080030db603fc14c8ba0801f000c006800b06a60a4c00740138016030c593800d06a60064007c0c301de082c74e400b801608b4001400b8026003c071800a801f004c00b806f001e005c03780130039005e00f8017002603940618151018a01e40108417083e10740ad80050a6e00941c0802301de01cc90881eb0366) (q (ReplayFast.packedGroup 2 0x297c0008071157e01c400780011882002c0158129001600ac0748087008a0004038800500060b3c5ff80f5000e007413a4005801604a4022873f052e0012000c015001a000400383530025001e00582a700060d6401580e90252011400780071bde0dfc0ea801a8003002c01580e9001a021c00b8129008a) (ReplayFast.packedGroup 0 0xb0056000400680e9010e005a000c00100e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30850 : (runProg 6 (evenMask 217) (s30850,get4 s30850 0) p30850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z7522,(R u1 Z3 1)⟩,⟨Z998,(R (R Z4913 u76 76) u103 103),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6784 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z148 8),Z3799,(R Z7786 u64 64),(R u8 Z148 8)⟩,⟨(R u88 Z1181 88),Z5062,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1852,Z5988,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4194,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,⟨(R u8 Z2039 8),(R (R Z6300 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7221,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4438 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2259 60),Z6560,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3209,(R (R Z7435 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7582,(R u65 Z31 65)⟩,⟨(R u88 Z1026 88),(R Z4942 u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 Z1755 106),Z5675,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨Z1868,(R (R Z6044 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u120 Z2666 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z491,(R (R Z4249 u63 63) u127 127),Z491,Z491⟩,⟨Z1407,(R Z5260 u103 103),Z1407,Z1407⟩,⟨(R u106 Z2170 106),(R (R Z6328 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2989 106),(R (R Z7298 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z768,Z4531,Z768,Z768⟩,⟨(R u29 Z1504 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6620,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R (R Z7453 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7708,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4974 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R (R Z5752 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2522,Z6849,Z2522,Z2522⟩⟩,⟨⟨Z281,(R Z4074 u76 76),Z281,Z281⟩,⟨Z1328,(R Z5149 u103 103),Z1328,Z1328⟩,⟨Z1949,Z6132,Z1949,Z1949⟩,⟨(R Z2758 u56 56),Z7092,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z551,Z4306,Z551,Z551⟩,⟨(R u60 Z1423 60),(R (R Z5306 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2187 106),Z6366,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3049 u124 124),Z7326,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z907,(R Z4589 u103 103),Z907,Z907⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z6688 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,(R (R Z7469 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,Z7743,(R u1 Z102 1)⟩,⟨(R u88 Z1134 88),(R Z5015 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1832,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4126,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1354,(R (R Z5186 u63 63) u127 127),Z1354,Z1354⟩,⟨Z1972,Z6208,Z1972,Z1972⟩,⟨(R Z2810 u56 56),Z7156,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z575,(R (R Z4367 u63 63) u127 127),Z575,Z575⟩,⟨(R Z1461 u124 124),(R (R Z5362 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z6496,Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z960,Z4686,Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5551 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6739,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7532,(R u65 Z19 65)⟩,⟨Z1005,(R (R (R Z4920 u63 63) u76 76) u127 127),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R (R Z6788 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u8 Z160 8),Z3816,Z7803,(R u8 Z160 8)⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z1856,Z6000,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7010,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5229,Z1390,Z1390⟩,⟨(R u8 Z2048 8),(R (R Z6309 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u49 Z2895 49),Z7251,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u93 Z1489 93),Z5420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2269 106),Z6576,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u120 Z3310 120),(R (R Z7439 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7606,(R u1 Z36 1)⟩,⟨Z1030,(R Z4957 u76 76),Z1030,Z1030⟩,⟨Z1770,Z5700,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6817 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z1873 45),Z6068,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2694 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4258,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1411,(R Z5269 u103 103),Z1411,Z1411⟩,⟨(R u106 Z2174 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2994 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4550 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,(R (R Z7457 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z7716,(R u65 Z68 65)⟩,⟨Z1102,(R Z4980 u76 76),Z1102,Z1102⟩,⟨Z1820,(R Z5766 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,(R Z4086 u76 76),Z292,Z292⟩,⟨Z1335,(R (R Z5156 u63 63) u127 127),Z1335,Z1335⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,⟨(R u120 Z2764 120),Z7120,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z557,(R (R Z4312 u63 63) u127 127),Z557,Z557⟩,⟨Z1427,Z5322,Z1427,Z1427⟩,⟨Z2198,Z6392,Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z7351,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z923,Z4604,Z923,Z923⟩,⟨(R u29 Z1564 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3452,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7750,(R u65 Z116 65)⟩,⟨Z1140,(R Z5027 u76 76),Z1140,Z1140⟩,⟨Z1836,(R (R Z5856 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4152,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R Z5200 u103 103),Z1358,Z1358⟩,⟨Z1976,(R (R Z6234 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7187 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z585,Z4378,Z585,Z585⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5374 u103 103),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,(R (R Z4705 u63 63) u127 127),Z979,Z979⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5561 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z7494,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7546,(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),(R Z4928 u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1735,(R (R Z5646 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2478,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z183,Z3830,(R Z7822 u64 64),Z183⟩,⟨(R u88 Z1232 88),Z5079,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7047,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨(R u120 Z2073 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2934 113),Z7266,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4482 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),Z5434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6592,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3319,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7696 u64 64),(R u1 Z40 1)⟩,⟨(R u88 Z1034 88),(R Z4964 u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6837,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3938,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1304,Z5125,Z1304,Z1304⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨Z1415,Z5280,Z1415,Z1415⟩,⟨(R u106 Z2178 106),(R (R Z6343 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3007 60),Z7309,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5479,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6648,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3397,(R (R Z7461 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7732 u64 64),Z88⟩,⟨(R Z1117 u24 24),(R (R (R Z4990 u63 63) u76 76) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1824,(R (R Z5782 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6863,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4104 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1344,Z5163,Z1344,Z1344⟩,⟨Z1961,(R Z6168 u64 64),Z1961,Z1961⟩,⟨(R u120 Z2775 120),Z7126,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4328,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1431 60),(R (R Z5339 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2210,Z6416,Z2210,Z2210⟩,⟨(R u60 Z3062 60),(R Z7376 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z933,(R Z4627 u103 103),Z933,Z933⟩,⟨(R u93 Z1581 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6720,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7769,(R u65 Z126 65)⟩,⟨Z1167,(R (R (R (R Z5035 u63 63) u76 76) u103 103) u127 127),Z1167,Z1167⟩,⟨Z1843,Z5956,Z1843,Z1843⟩,⟨(R u49 Z2578 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4165,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨Z1996,Z6256,Z1996,Z1996⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4402,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5382 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,⟨(R Z3181 u64 64),(R (R Z7415 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z985,(R (R Z4730 u63 63) u127 127),Z985,Z985⟩,⟨Z1645,Z5579,Z1645,Z1645⟩,⟨(R u109 Z2421 109),Z6768,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7556 u64 64),(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),(R Z4937 u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6800,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z7842 u64 64),(R Z191 u76 76)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5096,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1864,Z6024,Z1864,Z1864⟩,⟨(R u60 Z2642 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z471,(R Z4224 u103 103),Z471,Z471⟩,⟨Z1401,Z5249,Z1401,Z1401⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6321 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z2959 60),(R Z7282 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4512 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6604,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3333,(R (R Z7447 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7701,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4969 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1801,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1801,Z1801⟩,⟨(R u113 Z2517 113),Z6841,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4062 u76 76),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1321,Z5139,Z1321,Z1321⟩,⟨Z1943,(R Z6100 u64 64),Z1943,Z1943⟩,⟨Z2753,Z7086,Z2753,Z2753⟩⟩,⟨⟨Z522,Z4280,Z522,Z522⟩,⟨Z1419,(R Z5290 u103 103),Z1419,Z1419⟩,⟨(R u106 Z2183 106),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3045,Z7314,Z3045,Z3045⟩⟩,⟨⟨Z883,Z4584,Z883,Z883⟩,⟨(R u93 Z1533 93),(R Z5486 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z6664,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,(R (R Z7465 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7738,(R u1 Z92 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z5001 u63 63) u76 76) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1828,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z6873 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z303 8),(R (R (R Z4118 u63 63) u76 76) u127 127),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1349,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨Z1968,Z6184,Z1968,Z1968⟩,⟨Z2785,Z7145,Z2785,Z2785⟩⟩,⟨⟨Z568,(R Z4338 u103 103),Z568,Z568⟩,⟨Z1441,(R (R Z5351 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2219,Z6436,Z2219,Z2219⟩,⟨(R u60 Z3072 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z953,(R Z4643 u103 103),Z953,Z953⟩,⟨(R u93 Z1593 93),Z5540,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,(R (R Z7484 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7775 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z5050 u63 63) u76 76) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1848,(R (R Z5970 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4187 u63 63) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨Z2032,Z6284,Z2032,Z2032⟩,⟨(R u120 Z2880 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4428,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5391 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2249,Z6544,Z2249,Z2249⟩,⟨Z3205,(R (R Z7420 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z991,(R Z4906 u76 76),Z991,Z991⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R (R Z6779 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3530,Z7518,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7524,(R u1 Z5 1)⟩,⟨Z999,(R Z4915 u76 76),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5612,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6785 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z152 8),Z3800,(R Z7796 u64 64),(R u8 Z152 8)⟩,⟨(R u88 Z1182 88),Z5064,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6963,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4198,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1385,Z5225,Z1385,Z1385⟩,⟨Z2041,(R (R Z6305 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7242,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4446,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5410,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,Z6564,Z2260,Z2260⟩,⟨(R u120 Z3304 120),(R (R Z7436 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7587 u64 64),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),(R Z4947 u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z1756 106),(R (R Z5679 u63 63) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5109,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1869,Z6052,Z1869,Z1869⟩,⟨(R u120 Z2673 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4250 u63 63) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨(R u106 Z2171 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2990,(R (R Z7299 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z771 u80 80),Z4534,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6624,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7454 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7710,(R u65 Z65 65)⟩,⟨Z1091,(R Z4977 u76 76),Z1091,Z1091⟩,⟨(R Z1817 u103 103),(R Z5753 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,(R Z4078 u76 76),Z282,Z282⟩,⟨Z1329,Z5151,Z1329,Z1329⟩,⟨Z1950,Z6136,Z1950,Z1950⟩,⟨(R Z2760 u56 56),Z7093,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z554,Z4308,Z554,Z554⟩,⟨Z1424,(R (R Z5312 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u106 Z2188 106),Z6368,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7344,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z908,(R Z4592 u103 103),Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6692,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R (R Z7470 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7746,(R u1 Z103 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z5020 u63 63) u76 76) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1833,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6890,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z4130,Z320,Z320⟩,⟨Z1355,(R (R Z5192 u63 63) u127 127),Z1355,Z1355⟩,⟨Z1973,Z6212,Z1973,Z1973⟩,⟨(R u120 Z2817 120),Z7161,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z579,(R (R Z4368 u63 63) u127 127),Z579,Z579⟩,⟨(R (R Z1462 u76 76) u124 124),Z5368,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2225,Z6500,Z2225,Z2225⟩,⟨Z3105,(R (R Z7406 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z962,(R (R Z4690 u63 63) u127 127),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5553,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),Z6741,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,Z7490,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7533,(R u65 Z20 65)⟩,⟨Z1009,(R Z4921 u76 76),Z1009,Z1009⟩,⟨Z1712,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1712,Z1712⟩,⟨Z2472,(R (R Z6789 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z161,Z3818,(R Z7807 u64 64),Z161⟩,⟨(R u88 Z1228 88),Z5071,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1857,Z6002,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z7011,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4207,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5230,Z1391,Z1391⟩,⟨Z2067,(R (R Z6310 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7254,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,(R (R Z4466 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1490 93),Z5425,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2270 106),Z6580,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7440 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7611 u64 64),(R u1 Z37 1)⟩,⟨Z1031,(R (R Z4958 u76 76) u103 103),Z1031,Z1031⟩,⟨Z1772,(R (R Z5701 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6830,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1905 109),Z6074,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4262,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1412,(R (R Z5276 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u106 Z2175 106),(R (R Z6340 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,(R (R Z7305 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z776,(R (R Z4551 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5473 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6636,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,(R (R Z7458 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R Z7717 u64 64),(R u65 Z69 65)⟩,⟨Z1113,(R Z4981 u76 76),Z1113,Z1113⟩,⟨Z1821,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,(R Z4088 u76 76),Z293,Z293⟩,⟨Z1336,(R Z5157 u103 103),Z1336,Z1336⟩,⟨Z1956,Z6156,Z1956,Z1956⟩,⟨(R u120 Z2772 120),Z7121,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4314,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1428 60),(R (R Z5326 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2199,Z6396,Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R Z7352 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z930,(R (R Z4619 u63 63) u127 127),Z930,Z930⟩,⟨(R u29 Z1565 29),(R Z5524 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6708 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3454,(R (R Z7474 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7753 u64 64),(R u65 Z117 65)⟩,⟨Z1146,(R (R (R Z5028 u63 63) u76 76) u127 127),Z1146,Z1146⟩,⟨Z1837,(R (R Z5862 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2575,(R (R Z6933 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4154,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5203,Z1359,Z1359⟩,⟨Z1983,(R (R Z6236 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7188 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4386,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),Z5377,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z6516,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R (R Z4706 u63 63) u127 127),Z980,Z980⟩,⟨(R u88 Z1637 88),(R Z5564 u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2397 45),(R Z6763 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,Z7495,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7547,(R u65 Z24 65)⟩,⟨Z1017,(R (R Z4929 u76 76) u103 103),Z1017,Z1017⟩,⟨(R Z1736 u42 42),(R (R Z5652 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2482,Z6793,Z2482,Z2482⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3854,(R Z7831 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5083,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1861,Z6012,Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z4218,Z455,Z455⟩,⟨Z1395,Z5241,Z1395,Z1395⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6316 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2942,(R Z7271 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z721 u80 80),Z4494,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),Z5437,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z6596,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R (R Z7444 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7697,(R u1 Z41 1)⟩,⟨Z1035,(R (R (R Z4965 u63 63) u76 76) u127 127),Z1035,Z1035⟩,⟨Z1791,(R (R Z5716 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u113 Z2514 113),(R Z6838 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4050 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1307,(R (R Z5126 u63 63) u127 127),Z1307,Z1307⟩,⟨Z1936,Z6088,Z1936,Z1936⟩,⟨Z2743,Z7082,Z2743,Z2743⟩⟩,⟨⟨Z518,Z4274,Z518,Z518⟩,⟨Z1416,(R (R Z5284 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u106 Z2179 106),(R (R Z6344 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3008 60),Z7310,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4566,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R Z6652 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,(R (R Z7462 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7733,(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R Z4991 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,(R (R Z5788 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6867,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4114 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1346,(R (R Z5164 u63 63) u127 127),Z1346,Z1346⟩,⟨Z1962,(R (R Z6173 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z7130,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z563 u76 76),Z4332,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1432 60),Z5340,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2211,Z6424,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R Z7387 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z934,(R Z4628 u103 103),Z934,Z934⟩,⟨(R u93 Z1582 93),Z5533,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6724,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3460,(R (R Z7479 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7770,(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R Z5045 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,Z5960,Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4167,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨Z1999,Z6260,Z1999,Z1999⟩,⟨(R u120 Z2877 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4418 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z5385,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,(R Z6532 u64 64),Z2242,Z2242⟩,⟨(R Z3182 u64 64),(R (R Z7416 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z986,(R (R Z4731 u63 63) u127 127),Z986,Z986⟩,⟨(R u88 Z1647 88),(R (R Z5580 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6770,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3512,Z7515,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7579,(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),(R Z4939 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1751,Z5667,Z1751,Z1751⟩,⟨(R Z2486 u80 80),Z6803,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3864,(R Z7852 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5097,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1865,(R Z6028 u64 64),Z1865,Z1865⟩,⟨(R u60 Z2648 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z480,Z4230,Z480,Z480⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨(R u109 Z2122 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2978 106),(R (R Z7293 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z746 u16 16),Z4518,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),Z6606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R (R Z7450 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7703,(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),(R Z4970 u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1812 u103 103),(R (R Z5742 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4070 u76 76),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z1946,(R (R Z6110 u16 16) u80 80),Z1946,Z1946⟩,⟨Z2754,Z7088,Z2754,Z2754⟩⟩,⟨⟨Z531,(R Z4282 u103 103),Z531,Z531⟩,⟨(R u60 Z1420 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2184 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7318,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z894,(R (R Z4586 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1534 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z6668,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R (R Z7466 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R Z7740 u64 64),(R u1 Z99 1)⟩,⟨Z1127,(R Z5003 u76 76),Z1127,Z1127⟩,⟨Z1829,(R (R Z5806 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6880 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z306 8),(R (R (R Z4119 u63 63) u76 76) u127 127),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1351,Z5178,Z1351,Z1351⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨Z2787,(R Z7151 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z569,Z4350,Z569,Z569⟩,⟨Z1444,Z5352,Z1444,Z1444⟩,⟨Z2220,Z6440,Z2220,Z2220⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z957,(R (R (R Z4646 u63 63) u103 103) u127 127),Z957,Z957⟩,⟨(R Z1604 u127 127),(R (R Z5541 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2364 109),Z6734,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3465,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7776,Z141⟩,⟨(R u88 Z1178 88),(R (R (R Z5056 u63 63) u76 76) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1849,(R (R Z5972 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2589 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4188 u63 63) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨(R u8 Z2034 8),Z6288,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4430,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1479 29),(R Z5392 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2250 60),Z6548,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3206,(R (R Z7421 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z992,(R Z4907 u76 76),Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5597 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z6780 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,Z7519,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3542,Z7525,(R u1 Z15 1)⟩,⟨Z1003,(R Z4916 u76 76),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5616 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R (R Z6786 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u8 Z158 8),Z3811,Z7797,(R u8 Z158 8)⟩,⟨(R u88 Z1183 88),(R Z5065 u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6984,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4202,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1388,Z5226,Z1388,Z1388⟩,⟨(R u8 Z2043 8),(R (R Z6307 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7247 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2261 60),(R Z6568 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u120 Z3305 120),(R (R Z7437 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7590,(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),(R (R (R Z4951 u63 63) u76 76) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1761,(R Z5682 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6811,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),Z5110,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1870,Z6060,Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R (R Z7075 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4251 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,Z5266,Z1409,Z1409⟩,⟨(R u106 Z2172 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2991 106),(R (R Z7300 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z772 u80 80),Z4548,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5467,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R Z6628 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R Z7455 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7711 u64 64),(R u65 Z66 65)⟩,⟨Z1095,(R (R (R Z4978 u63 63) u76 76) u127 127),Z1095,Z1095⟩,⟨Z1818,(R (R Z5760 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R Z6855 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,(R Z4080 u76 76),Z290,Z290⟩,⟨Z1330,Z5152,Z1330,Z1330⟩,⟨Z1951,Z6140,Z1951,Z1951⟩,⟨(R u120 Z2762 120),Z7101,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z555,(R (R Z4310 u63 63) u127 127),Z555,Z555⟩,⟨Z1425,Z5317,Z1425,Z1425⟩,⟨Z2189,Z6384,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7346,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z920,Z4600,Z920,Z920⟩,⟨(R u29 Z1555 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3439,(R (R Z7471 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7747 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),(R (R Z5021 u76 76) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1834,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,⟨Z1356,Z5194,Z1356,Z1356⟩,⟨Z1974,Z6224,Z1974,Z1974⟩,⟨(R u120 Z2820 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z580,Z4370,Z580,Z580⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5372 u63 63) u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2235,Z6504,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7407 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z967,(R (R Z4691 u63 63) u127 127),Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5558 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z6742,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,Z7491,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7536,(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),(R Z4922 u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1733 u42 42),(R (R Z5642 u63 63) u127 127),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2473,(R (R Z6790 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z165,Z3823,(R Z7816 u64 64),Z165⟩,⟨(R u88 Z1229 88),(R (R Z5072 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1858,Z6004,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5233,Z1392,Z1392⟩,⟨(R u120 Z2068 120),(R (R Z6311 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4467 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z6584,Z2273,Z2273⟩,⟨Z3317,(R (R Z7441 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7612,(R u1 Z38 1)⟩,⟨(R u88 Z1032 88),(R Z4960 u76 76),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1787,(R (R Z5707 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2511 113),Z6831,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u93 Z1292 93),(R Z5119 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1906 109),Z6076,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4264,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1413,(R Z5277 u103 103),Z1413,Z1413⟩,⟨(R u106 Z2176 106),(R (R Z6341 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3002 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z5475,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z6640,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3394,(R (R Z7459 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R Z7722 u64 64),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4983 u76 76) u103 103),Z1114,Z1114⟩,⟨Z1822,Z5774,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6861,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4090 u76 76) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,Z5159,Z1342,Z1342⟩,⟨Z1957,Z6160,Z1957,Z1957⟩,⟨(R u120 Z2773 120),Z7122,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z560 u76 76),Z4318,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1429 60),(R Z5332 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2204,Z6408,Z2204,Z2204⟩,⟨(R u60 Z3060 60),Z7359,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z931,(R (R Z4620 u63 63) u127 127),Z931,Z931⟩,⟨(R u29 Z1567 29),Z5526,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R (R Z7476 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7758 u64 64),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z5030 u76 76) u103 103),Z1148,Z1148⟩,⟨Z1838,(R (R Z5868 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4155,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5206,Z1360,Z1360⟩,⟨Z1984,Z6244,Z1984,Z1984⟩,⟨(R u120 Z2874 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4390 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),Z5380,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,Z6520,Z2239,Z2239⟩,⟨Z3158,(R (R Z7412 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z983,(R (R Z4707 u63 63) u127 127),Z983,Z983⟩,⟨(R u88 Z1641 88),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2409 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R Z7500 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7550,(R u65 Z25 65)⟩,⟨Z1018,(R Z4935 u76 76),Z1018,Z1018⟩,⟨(R Z1737 u42 42),Z5658,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2483 u80 80),Z6795,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3856,(R Z7832 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5087 u63 63) u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1862,Z6016,Z1862,Z1862⟩,⟨Z2626,Z7054,Z2626,Z2626⟩⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨Z1396,Z5242,Z1396,Z1396⟩,⟨(R Z2107 u42 42),(R (R Z6318 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2946,Z7272,Z2946,Z2946⟩⟩,⟨⟨Z722,(R (R Z4510 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),(R Z6600 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,(R (R Z7445 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7698,(R u1 Z42 1)⟩,⟨Z1039,(R Z4967 u76 76),Z1039,Z1039⟩,⟨Z1799,(R (R Z5724 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,(R Z4052 u76 76),Z255,Z255⟩,⟨Z1315,Z5133,Z1315,Z1315⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨Z2744,Z7084,Z2744,Z2744⟩⟩,⟨⟨Z519,Z4276,Z519,Z519⟩,⟨(R u60 Z1417 60),(R Z5286 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2180 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3009 60),Z7311,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5482 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R (R Z7463 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,Z7734,(R u1 Z90 1)⟩,⟨(R u88 Z1122 88),(R Z4997 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1826,(R Z5790 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R Z6868 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4116 u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,(R Z5166 u103 103),Z1347,Z1347⟩,⟨Z1963,(R (R Z6176 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2777,(R Z7136 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R u60 Z1433 60),Z5341,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z936,(R Z4630 u103 103),Z936,Z936⟩,⟨(R u93 Z1590 93),(R Z5534 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6725,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3462,(R (R Z7481 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7771,(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5046 u63 63) u76 76) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1846,Z5964,Z1846,Z1846⟩,⟨(R u49 Z2586 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4170,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1370,Z5213,Z1370,Z1370⟩,⟨Z2001,Z6272,Z2001,Z2001⟩,⟨(R u120 Z2878 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5388,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,⟨Z3183,(R (R Z7417 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z988,(R (R Z4732 u63 63) u127 127),Z988,Z988⟩,⟨(R u88 Z1650 88),(R (R Z5586 u63 63) u127 127),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2435,Z6772,Z2435,Z2435⟩,⟨Z3527,Z7516,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7580,(R u65 Z29 65)⟩,⟨Z1023,(R Z4940 u76 76),Z1023,Z1023⟩,⟨(R u106 Z1752 106),(R (R Z5671 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2487 u80 80),(R Z6805 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3866,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5100,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1866,Z6036,Z1866,Z1866⟩,⟨(R Z2651 u56 56),(R (R Z7071 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z483 u42 42),Z4234,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,(R (R Z5257 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u106 Z2164 106),(R (R Z6323 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2979,(R (R Z7294 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4520,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6608,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,(R (R Z7451 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7704 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z4971 u76 76) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5745,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4071 u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨Z1947,(R (R Z6112 u16 16) u80 80),Z1947,Z1947⟩,⟨(R Z2755 u56 56),Z7089,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z536,Z4294,Z536,Z536⟩,⟨Z1421,(R (R Z5302 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u106 Z2185 106),Z6352,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7321,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z901,(R (R Z4587 u63 63) u127 127),Z901,Z901⟩,⟨(R u93 Z1535 93),Z5494,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,(R Z6672 u64 64),Z2329,Z2329⟩,⟨Z3432,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,Z7741,(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),(R Z5007 u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1830,(R (R Z5810 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6882 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4120 u63 63) u76 76) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1352,(R (R Z5182 u63 63) u127 127),Z1352,Z1352⟩,⟨Z1970,Z6196,Z1970,Z1970⟩,⟨(R (R Z2808 u56 56) u63 63),Z7152,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z573,(R (R Z4365 u63 63) u127 127),Z573,Z573⟩,⟨Z1450,Z5353,Z1450,Z1450⟩,⟨Z2222,Z6444,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7403 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z958,(R (R (R Z4647 u63 63) u103 103) u127 127),Z958,Z958⟩,⟨Z1606,(R Z5543 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6735,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3467,(R (R Z7486 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3793,Z7778,(R u8 Z146 8)⟩,⟨(R u88 Z1179 88),Z5058,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1850,Z5976,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4190,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨Z2035,(R (R Z6294 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7206,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2251,Z6552,Z2251,Z2251⟩,⟨Z3207,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z993,(R Z4909 u76 76),Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3533,Z7520,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7529,(R u1 Z18 1)⟩,⟨Z1004,(R Z4919 u76 76),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5624 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R (R Z6787 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u8 Z159 8),Z3813,(R Z7802 u64 64),(R u8 Z159 8)⟩,⟨(R u88 Z1184 88),Z5067,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1855,Z5998,Z1855,Z1855⟩,⟨(R u113 Z2605 113),Z6998,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z4203,Z406,Z406⟩,⟨Z1389,(R Z5227 u103 103),Z1389,Z1389⟩,⟨(R u8 Z2045 8),(R (R Z6308 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2887 120),Z7248,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2262 60),Z6572,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3306,(R (R Z7438 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7599,Z35⟩,⟨Z1029,(R Z4952 u76 76),Z1029,Z1029⟩,⟨Z1765,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4254,Z502,Z502⟩,⟨Z1410,(R (R Z5267 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u106 Z2173 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2992 106),(R (R Z7301 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4549 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),Z5468,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R (R Z7456 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z7712,(R u65 Z67 65)⟩,⟨Z1101,(R Z4979 u76 76),Z1101,Z1101⟩,⟨Z1819,(R Z5762 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6856,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,(R Z4084 u76 76),Z291,Z291⟩,⟨Z1333,Z5155,Z1333,Z1333⟩,⟨Z1953,Z6148,Z1953,Z1953⟩,⟨(R u120 Z2763 120),Z7119,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z556,(R (R Z4311 u63 63) u127 127),Z556,Z556⟩,⟨(R u60 Z1426 60),Z5318,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2197,Z6388,Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7347,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z921,Z4602,Z921,Z921⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R Z6700 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,(R (R Z7472 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7748,(R u65 Z115 65)⟩,⟨Z1138,(R Z5023 u76 76),Z1138,Z1138⟩,⟨Z1835,Z5855,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6907,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,⟨Z1357,Z5197,Z1357,Z1357⟩,⟨Z1975,Z6228,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),Z7182,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z581,Z4374,Z581,Z581⟩,⟨(R (R Z1464 u76 76) u124 124),Z5373,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2236,Z6508,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z970,(R (R Z4692 u63 63) u127 127),Z970,Z970⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5560 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2393 45),(R Z6747 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,Z7492,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7537,(R u65 Z22 65)⟩,⟨(R Z1015 u24 24),(R Z4923 u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1734 u42 42),Z5645,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2475,(R (R Z6791 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z177,Z3825,(R Z7817 u64 64),Z177⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5073,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z7039,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4211,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5234 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u120 Z2070 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),(R Z7264 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4470,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2279 106),Z6588,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3318,(R (R Z7442 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7622 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1033 88),(R Z4961 u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1788,(R Z5709 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1920 u103 103),Z6080,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4266,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u106 Z2177 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3003 60),Z7307,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6644,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7731 u64 64),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R Z4986 u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1823,(R (R Z5778 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u49 Z2529 49),(R Z6862 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4092 u76 76) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1343,Z5160,Z1343,Z1343⟩,⟨Z1960,Z6164,Z1960,Z1960⟩,⟨(R u120 Z2774 120),Z7124,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z561 u76 76),Z4322,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1430,Z5335,Z1430,Z1430⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R u60 Z3061 60),Z7370,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z932,(R Z4625 u103 103),Z932,Z932⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R (R Z7477 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R Z7765 u64 64),(R u65 Z125 65)⟩,⟨Z1160,(R (R Z5034 u76 76) u103 103),Z1160,Z1160⟩,⟨Z1840,Z5874,Z1840,Z1840⟩,⟨(R u49 Z2577 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4158 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,(R (R Z5207 u63 63) u127 127),Z1362,Z1362⟩,⟨Z1987,Z6252,Z1987,Z1987⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4392 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5381 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,Z6524,Z2240,Z2240⟩,⟨(R Z3180 u64 64),(R (R Z7414 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z984,(R (R Z4708 u63 63) u127 127),Z984,Z984⟩,⟨(R u88 Z1643 88),(R (R Z5576 u63 63) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2412 109),Z6766,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7555,(R u65 Z26 65)⟩,⟨(R u88 Z1020 88),(R (R (R Z4936 u63 63) u76 76) u127 127),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u106 Z1749 106),(R (R Z5662 u63 63) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2484 u80 80),Z6799,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z190 u72 72),Z3860,(R Z7841 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1238 88),Z5091,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨Z2628,Z7061,Z2628,Z2628⟩⟩,⟨⟨Z460,(R Z4222 u103 103),Z460,Z460⟩,⟨Z1400,(R (R Z5246 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2947 60),Z7280,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z724,(R (R Z4511 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1499 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R Z7446 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7699,(R u1 Z43 1)⟩,⟨Z1042,(R Z4968 u76 76),Z1042,Z1042⟩,⟨Z1800,(R Z5727 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2516 113),Z6840,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4054 u76 76),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1316,(R (R Z5137 u63 63) u127 127),Z1316,Z1316⟩,⟨Z1940,Z6096,Z1940,Z1940⟩,⟨Z2752,Z7085,Z2752,Z2752⟩⟩,⟨⟨Z521,Z4278,Z521,Z521⟩,⟨Z1418,(R Z5287 u103 103),Z1418,Z1418⟩,⟨(R u106 Z2182 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3025 u63 63),Z7313,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4582,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5483 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z6660,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R (R Z7464 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7735,(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),(R Z5000 u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1827,(R Z5791 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,(R (R (R Z4117 u63 63) u76 76) u127 127),Z300,Z300⟩,⟨Z1348,(R Z5170 u103 103),Z1348,Z1348⟩,⟨Z1967,Z6180,Z1967,Z1967⟩,⟨Z2780,Z7138,Z2780,Z2780⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨Z1440,Z5347,Z1440,Z1440⟩,⟨Z2217,Z6432,Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z941,(R Z4642 u103 103),Z941,Z941⟩,⟨(R u93 Z1591 93),Z5537,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6730 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3463,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7774,(R u65 Z129 65)⟩,⟨(R u88 Z1175 88),(R Z5049 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1847,Z5968,Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4186 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1374,(R Z5214 u103 103),Z1374,Z1374⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4426,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),Z6540,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,(R (R Z7418 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z989,(R Z4904 u76 76),Z989,Z989⟩,⟨(R Z1655 u80 80),Z5587,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2446,(R Z6778 u64 64),Z2446,Z2446⟩,⟨Z3528,Z7517,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7581,(R u65 Z30 65)⟩,⟨Z1024,(R Z4941 u76 76),Z1024,Z1024⟩,⟨(R u106 Z1753 106),Z5674,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2491 49),Z6807,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5101 u63 63) u127 127),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1867,(R (R Z6042 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u120 Z2660 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z484 u42 42),Z4247,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1406,Z5258,Z1406,Z1406⟩,⟨(R u106 Z2166 106),(R (R Z6324 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2982 106),(R (R Z7296 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4522 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),Z6616,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3339,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,Z7706,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4973 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),(R (R Z5746 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,(R Z4073 u76 76),Z267,Z267⟩,⟨Z1327,(R (R Z5147 u63 63) u127 127),Z1327,Z1327⟩,⟨Z1948,Z6120,Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z7091,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z550,Z4296,Z550,Z550⟩,⟨(R u60 Z1422 60),Z5305,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2186 106),Z6360,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7323,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z906,(R (R Z4588 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1536 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6680,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R (R Z7468 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,Z7742,(R u1 Z101 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z5011 u63 63) u76 76) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1831,(R (R Z5816 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R Z6883 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4122,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1353,Z5185,Z1353,Z1353⟩,⟨Z1971,Z6200,Z1971,Z1971⟩,⟨(R (R Z2809 u56 56) u63 63),Z7154,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z574,(R (R Z4366 u63 63) u127 127),Z574,Z574⟩,⟨(R Z1460 u76 76),Z5358,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2223,(R Z6448 u64 64),Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7404 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z959,(R (R (R Z4648 u63 63) u103 103) u127 127),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5550 u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,Z6737,Z2382,Z2382⟩,⟨Z3488,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3794,(R Z7781 u64 64),(R u8 Z147 8)⟩,⟨(R u88 Z1180 88),Z5060,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4191,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,(R (R Z5221 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u8 Z2037 8),(R (R Z6296 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 Z2883 120),Z7209,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z671,Z4436,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5403,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),Z6556,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3208,(R (R Z7434 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z997,(R Z4912 u76 76),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5607 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3536,(R Z7521 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30850 ok30850)
