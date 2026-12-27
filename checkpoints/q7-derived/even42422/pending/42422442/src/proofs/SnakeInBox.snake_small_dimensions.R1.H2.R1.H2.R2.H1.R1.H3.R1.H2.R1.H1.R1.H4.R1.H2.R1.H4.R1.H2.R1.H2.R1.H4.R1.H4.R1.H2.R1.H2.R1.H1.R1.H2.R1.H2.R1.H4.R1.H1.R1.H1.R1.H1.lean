import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 9076897090125446414440) (lf 57349)) (node (lf 127005338443943) (lf 1135014321366990912) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 918834384642424860) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1044931880975925296) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111943) (lf 94568939913260) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 112159850332190) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 954862082686615582) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936145) (lf 135249057988616) (lf 17248936145) (lf 17248936145))) (node (node (lf 3422740499) (lf 107214061027356) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 1008889885857382424) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1008916278968844360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347548) (lf 17181081620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094462601) (lf 100066833752118) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 8265060162915189489688) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 9298122900026426048596) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 117653516173379) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532530700077023240) (lf 963880277192015900) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 16375832692) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 123156242235488) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 810742500590780460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1008911876090232862) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 17181016076) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 112163272884252) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 783718704340123672) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 8265105209906579554348) (lf 6510288969) (lf 6510288969)) (node (lf 140753998954686) (lf 17181098006) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1269907) (lf 878307491996762156) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 105557411479580) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 140747891376140) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 9076843020541638803512) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 83572547633176) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1135030259721961500) (lf 5302231115) (lf 5302231115)) (node (lf 59930564993069) (lf 140751984877656) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 774698310208405636) (lf 810737553325326360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460911) (lf 954862086713409588) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 1135023662652096542) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 1153022669206519822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832446984199) (lf 11275624478) (lf 47832446984199) (lf 47832446984199)) (node (lf 1515577) (lf 7084333434206809341976) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 9298167918430513791028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 7969786164642314584102) (lf 3293443) (lf 3293443))) (node (node (lf 6510092313) (lf 864790095440904244) (lf 6510092313) (lf 6510092313)) (node (lf 12953575607) (lf 116559507521564) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 140747018821646) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 17181573200) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 98965710602268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990906280989769868) (lf 918828887084204062) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 963859940656201752) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 1135019265948090444) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 864790095776448564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 1153055654555844622) (lf 7986913369) (lf 7986913369))) (node (node (lf 1677910037) (lf 112155286855710) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 7527091320773662916632) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 127555160834096) (lf 3162383) (lf 3162383))) (node (node (lf 99517145063557) (lf 900827140743299136) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231119024) (lf 819750793317302300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 11007123492) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 9002947965552190685254) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 954873077803057219) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1008906378532012060) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 140749300785200) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325701) (lf 98966986424372) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770711055) (lf 123154966773790) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513262256791076940) (lf 864791188308672542) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 15906709681) (lf 8560181037701221892104) (lf 15906709681) (lf 15906709681))) (node (node (lf 12013723795) (lf 100066497314844) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 783709901133430808) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 1135023665605214292) (lf 5973401685) (lf 5973401685)) (node (lf 114852565098911132447113276) (lf 9003074038853966594068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280490633) (lf 11275624526) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 1134990677303214104) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 10402988040) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 7674737348549831868472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 963886874261880899) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 963882476215304220) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 936857584546742342) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 138551552508028) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 94567664304172) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 954873077803057182) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1153055654421626892) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 116559171977244) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 900812294651969560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 8265006131814288850990) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249050849) (lf 9076770944255903072278) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663780156267462668) (lf 94568939372588) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 116553869934620) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 792718756098211854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 114362497499206) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 810731505474502680) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 100066832859166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726093) (lf 1152999579059339272) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828891648401540) (lf 819738699561877528) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766673) (lf 900825488254632000) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 783720904437121068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 127552879132686) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834835) (lf 94562496643102) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 8264925054926368129048) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 9298023804341949300790) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 954862087988478004) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 783720896249823260) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 972862741596012564) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 134154915053656) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 112159850332188) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815628) (lf 1135001672419213342) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1958119) (lf 7674638242969750470664) (lf 1958119) (lf 1958119))) (node (node (lf 114908697059465) (lf 1008913529116033048) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 83564897206296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1135006073419169844) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 9002749779680795328532) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972893719) (lf 116553870237726) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495992472) (lf 864774696573861912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 7674737344151785357360) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 107215269249088) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 1008901980485435420) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 140748495478820) (lf 1876069) (lf 1876069)) (node (lf 3424585) (lf 9076897071433748742214) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 105558351282204) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 140749837656120) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 105562780491840) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943849737030778894) (lf 105564391735360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206733) (lf 963870381587218462) (lf 15101206733) (lf 15101206733)) (node (lf 15638077617) (lf 1153055654153191432) (lf 15638077617) (lf 15638077617))) (node (node (lf 46732801122323) (lf 105564055535644) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 900803493189894168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 8264925065921484406828) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609204256956) (lf 101165136543766) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 972861642219094152) (lf 123156577935456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 8265105198911463276568) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 747682759690207244) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 1153030368606601272) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 1135023665269669972) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 117653516173340) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 140750777180230) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217805837) (lf 89620398456856) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062790700) (lf 900815592649981998) (lf 167130062790700) (lf 167130062790700)) (node (lf 1744981) (lf 954875276826345502) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 6789194530728616263694) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 117653516083228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 7379562419573154644020) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248821441) (lf 1153056754604359702) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362330141) (lf 1008913530458210348) (lf 4362330141) (lf 4362330141)) (node (lf 1135012671898681516) (lf 94569274638364) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709890961617) (lf 891797947900542990) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 135253218738246) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 954846693550620696) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504266) (lf 11274928158) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906676941) (lf 9002677715489687502856) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863866925062) (lf 878307490654584856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460905) (lf 963875883037933632) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 94569274916908) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 9002947934765865107470) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782161559) (lf 98960543219742) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 7527082313574408159256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 680011) (lf 7527172407557188288576) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 8781623047872106397734) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 1135006070465912884) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 900814488306286620) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 10403102742) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 135255500439656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989884648439812) (lf 10939924508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936768500368374268044) (lf 123154966773788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806735) (lf 95662746484766) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911023) (lf 7969822176946659196936) (lf 16040911023) (lf 16040911023))) (node (node (lf 114910844559497) (lf 10938990620) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 810731499300290584) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 900825489865244736) (lf 135804116164807) (lf 135804116164807)) (node (lf 7047159865) (lf 101165002326036) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 123158389325854) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 9298023787849274884120) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 1153049059767681072) (lf 3473693) (lf 3473693))) (node (node (lf 8412526037914533249156) (lf 963875884313002048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 918833285130780700) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 936839992360697894) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 1153049061915164752) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 963882476215304259) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 1135012667535654940) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 14496784472) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 9664315459) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 117659019640918) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 918839882200645662) (lf 123709085524113) (lf 123709085524113)) (node (lf 1071986469257216176) (lf 108861046964236) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 29139004465157) (lf 109955995164700) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 963853888912605208) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 7379562415175108132908) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001711) (lf 108861718052886) (lf 17249001711) (lf 17249001711))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 94560953024540) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 936833944040112140) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 8560262128882793775160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 1135024762163740739) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874296258696) (lf 1008922871206674460) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 140751448268880) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 107213659242520) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783081) (lf 963865987433283630) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308436063486623764) (lf 116553870327838) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 134706483601589) (lf 101164599672846) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836387863) (lf 123158389325852) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7822194189957278826520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 7822320306140008218676) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 118758262374436) (lf 17248821441) (lf 17248821441))) (node (node (lf 6510092319) (lf 918829992434565166) (lf 6510092319) (lf 6510092319)) (node (lf 4362592287) (lf 105564391079964) (lf 4362592287) (lf 4362592287)) (node (lf 9445746397716005191888) (lf 1071941932995690510) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 129756331606096) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9663922204) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 138549740404766) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906480301) (lf 7674521149379438624776) (lf 15906480301) (lf 15906480301))) (node (node (lf 79174434898054) (lf 918841536568459288) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 963880281084444744) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 900815594260594734) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 1153040261392826382) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 107215269134366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 8264952076524132401176) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 8265042170506912530496) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 1153022671488221232) (lf 3178765) (lf 3178765))) (node (node (lf 10773348927598900822020) (lf 1008906383028650038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 963864884028997660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1044920335768289302) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 17181868148) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 9664225310) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 95667175669790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 819754091852234782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960177) (lf 114358336749576) (lf 16040960177) (lf 16040960177))) (node (node (lf 936845489248256140) (lf 13087604764) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 918817891967795224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 963875884648546368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338057388088) (lf 114359142055956) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846089) (lf 107213927809068) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 9298059816646293913624) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 9298122895628379537484) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 1153056756349190192) (lf 3408159) (lf 3408159))) (node (node (lf 10847144907794593103878) (lf 1008911876090257472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1008905279020367900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 11812429872) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 9003056061838852423768) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 1153055660864077932) (lf 90119)) (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 100060793061404) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 1071953478740197424) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432581) (lf 94567664214060) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 9664315422) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 963869282075574302) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040730801) (lf 17180983304) (lf 16040730801) (lf 16040730801))) (node (node (lf 10134659219) (lf 98966985670684) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1134990677302804504) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1008918477992099916) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 9002947938064399990804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280507017) (lf 105564391891008) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 9298077831044803428376) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 134152767569976) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 123151745400899) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013063) (lf 1008916274136809500) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 16510050422) (lf 16577781927) (lf 16577781927))) (node (node (lf 80396297311661228071944203) (lf 123154966773827) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959783715618958) (lf 819749699845537836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1135012667535654942) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 8707800028486463782924) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 10939383836) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 810740302104395800) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288921) (lf 9298122878036193493036) (lf 6510288921) (lf 6510288921)) (node (lf 140753462083774) (lf 7674737329858134196246) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1269899) (lf 900827139401121836) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 109955994861596) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 698140415144149006) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 1153049060304551992) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 92369178460184) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 94569274638366) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 1071984265065775208) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 918813498284261508) (lf 810731500307120152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 1135006071808557108) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771093) (lf 1008923970718318622) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 108861181181966) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84022336846697872777953286) (lf 11274838046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 7527055291976643887128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627771322520) (lf 7379562420672666271798) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3449251) (lf 1153018272770555942) (lf 3449251) (lf 3449251))) (node (node (lf 1297089473536049176) (lf 900827139937992756) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575599) (lf 117659019165724) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430691536) (lf 738675560972320788) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522871) (lf 127557845188696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 100065222246428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 94563234840606) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503516619794991923246) (lf 7674593206973476683784) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 97316511015053) (lf 963853888912908312) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 1135023663994601556) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 900818892795478068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913337) (lf 6789077440436839301140) (lf 7986913337) (lf 7986913337))) (node (node (lf 13745439023113) (lf 112163272884254) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 8264961083723387158552) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 9298077853035035983936) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 134152230699056) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 918841539252813888) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620096901296) (lf 864786790262095900) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 891802896575283236) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 1153035867104346182) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 963880277192015939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 1135007169977434140) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 140749300523056) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 107214464483380) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049777679) (lf 138548129792030) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 900819985864507422) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248919761) (lf 7969930263337716285448) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 100060054863900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 810731499300306968) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1008923975550238806) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 1153055654958497812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007061) (lf 13087604814) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 7896161310237346398232) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 698136016963354636) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 8781541992974418231352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 963886881576763476) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 1008918473160097820) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 936857582399258694) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 89620398440472) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 954857688666898476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 963880277192015902) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 9002686725987477143566) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 116553870237724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 918826693161484312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 9298023799943902789678) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249050817) (lf 1153040261929697302) (lf 17249050817) (lf 17249050817))) (node (node (lf 2080563215) (lf 94563235029036) (lf 2080563215) (lf 2080563215)) (node (lf 12685058221) (lf 117653515780124) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 828747553117241358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 118760544075846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 864774701003046936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 105564391079966) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 5534689829625983565832) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 878301993096364056) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 918839886764146752) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109332) (lf 864785697729937452) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041811574325428) (lf 134149948997646) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118207768879251) (lf 107213926793246) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 6715425574329711493144) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 8265042165009354391606) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 810742494416699420) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 135254426697816) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 89620399390744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 9664315420) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523139655) (lf 810743593928343582) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1153018270757289992) (lf 16040911023) (lf 16040911023))) (node (node (lf 114910844559503) (lf 1134996726496591896) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 92369177509912) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 864791195288076342) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597337) (lf 1153011674492731412) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677893641) (lf 117653516083230) (lf 1677893641) (lf 1677893641)) (node (lf 833265998702641304) (lf 7822284261949826400280) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 999920077649821850) (lf 9298113881832055013440) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375389) (lf 1153030368069730352) (lf 3375389) (lf 3375389))) (node (node (lf 125906229436549) (lf 954868685058244672) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 819754091852234780) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 792724804284579878) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 1153055658313941062) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112155421147203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 954868679756480540) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 140749837393976) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 107215269789760) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 109962438246472) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 1008906378532012062) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248690353) (lf 9002677717688710758412) (lf 17248690353) (lf 17248690353))) (node (node (lf 29139004497941) (lf 105557613084700) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 918817891967811608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 7527082324569524437036) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204125884) (lf 9002839852772854530070) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 972878684850667668) (lf 123158389915744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 9298122867041077215256) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 792718755963994124) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 8781587028970692018232) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 1135023662652096579) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044953874766045382) (lf 123151745400860) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638012073) (lf 140750776918086) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887652997285959254020) (lf 83567380250648) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524526761) (lf 918829991159496750) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262711230546) (lf 963882476215304222) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 7969786151448175050766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 117660831105052) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968320663) (lf 7379472332187444281368) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 7822284277342989189172) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249050849) (lf 9002803831672416895012) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509813789) (lf 1135001675037114412) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 95668786282524) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 936833944174329870) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 17181491270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 963853892805378072) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458444) (lf 116559507521566) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906676909) (lf 6124994647185017716744) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 900809545872900120) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 1008911879311720512) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254343) (lf 963864889532268588) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 1153035863346249742) (lf 16577880247) (lf 16577880247))) (node (node (lf 819738705199775878) (lf 100060054863902) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 810731501045317656) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 900825483825446976) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 1153052357631524902) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 918828887084204060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 17181769832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885655097350) (lf 9664225308) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8707709976289488486564) (lf 138548129792028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 954858784151683102) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960233) (lf 9002839845076273135624) (lf 16040960233) (lf 16040960233))) (node (node (lf 792713258540826760) (lf 4496539676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 819738698689249304) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 918839888374759488) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825560) (lf 7969822183543728963604) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3825410057) (lf 138549404860446) (lf 3825410057) (lf 3825410057)) (node (lf 499755) (lf 7527172385566955733016) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 8265096218100487585864) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 1153052358302613552) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113556504708) (lf 963875879145463872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 98961281417244) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 1044926383417786406) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 1153051260938453072) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 1008918477656555596) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 918844280247222300) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 15570526312) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793297612932) (lf 13087408206) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7010555477762724118670) (lf 123156577779808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 105558351282206) (lf 14027399313) (lf 14027399313)) (node (lf 1153052362329948336) (lf 118756651761676) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 46732801187861) (lf 109964249595932) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796951) (lf 1008889885857398808) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 7527136367765052981292) (lf 6510288981) (lf 6510288981)) (node (lf 17249001695) (lf 114359276273686) (lf 17249001695) (lf 17249001695))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 95660598870044) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1044920335097200652) (lf 6375989279) (lf 6375989279)) (node (lf 3506477) (lf 9002983986652628320312) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 1135023662652096540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 140751448006736) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 774708756306296856) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524493969) (lf 1008901983707070510) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879316) (lf 123151745400862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461525) (lf 7305739393590442262542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447000599) (lf 138549404860444) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7895981166252251250712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638600) (lf 8265060178308352278580) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371))) (node (node (lf 4362313753) (lf 918841538044854318) (lf 4362313753) (lf 4362313753)) (node (lf 4228309039) (lf 109962437656604) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1098963530759962638) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 130855843250256) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 11275468828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124504285802504204) (lf 810742494416699422) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590573) (lf 7969669054559328321544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667176464522) (lf 107212584894488) (lf 95667176464522) (lf 95667176464522)) (node (lf 92487031301390908245950482) (lf 1135017066924834888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 918829992770109486) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1153049057485979662) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386017198214) (lf 109962102112286) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719513) (lf 9297969744653746339864) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 9298059838636526469184) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 108863462883376) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 1008906378532118582) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545776) (lf 1008900880973791260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892547) (lf 1071941933532561430) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 17181884534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110510650499207) (lf 13087408158) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 98965710602270) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 864790088797028382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936169) (lf 118756383326216) (lf 17248936169) (lf 17248936169))) (node (node (lf 936845489248256136) (lf 94568939094044) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 83568118431768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 1008911880922333248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693417238545760312) (lf 118757188632596) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84122774184073) (lf 95668787241006) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 918817892102406168) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1135023662652096590) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927))) (node (node (lf 10847144912192639614982) (lf 1008913531800387648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1135006070465789980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 891809493645049904) (lf 15906676901) (lf 15906676901)) (node (lf 3440975) (lf 9076843038133824847960) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 9076897093423981297774) (lf 155659)) (node (lf 127005875314855) (lf 109956397858883) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 954863182198259740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1098975076504469552) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454789) (lf 107213927612460) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060943) (lf 116557896908830) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 1008905279020367902) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248919785) (lf 7674737322161552801800) (lf 17248919785) (lf 17248919785))) (node (node (lf 12013707411) (lf 98960543219740) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 92369177526296) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 123156577386574) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675216444) (lf 1153035863748902932) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007063) (lf 107215269986368) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 954846689524039704) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 135252279214136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 138546787237955) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 1135017065582231580) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 2097307) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 123158389719136) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 864785696119324716) (lf 1450033) (lf 1450033)) (node (lf 7718215763) (lf 918844280247222302) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 1153035863212032012) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 5235040284) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 819747501359153176) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 8264961095818015064110) (lf 5973286937) (lf 5973286937)) (node (lf 135255903944894) (lf 9002947939163911618582) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1946329101) (lf 918828892922937388) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 112155286552604) (lf 12953559221) (lf 12953559221)) (node (lf 6510321753) (lf 738675560569667598) (lf 6510321753) (lf 6510321753)) (node (lf 3522863) (lf 9076897063737167347768) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 774702708455473176) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 95668786282526) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1108013062084804712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401546) (lf 878300893584719896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390276241) (lf 900819990696493110) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098999269854716114) (lf 1135024762163740702) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513980596) (lf 114358739402766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517438318590189256710) (lf 13087604766) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 783709903281045528) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 7527136373262611120182) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 98961281540148) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 123156577386524) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 10403086356) (lf 827459) (lf 827459)) (node (lf 3178809) (lf 129756868477016) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 105562780467228) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 954857684640038942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958123) (lf 96766150443016) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059469) (lf 1008895936929988632) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 1008923973939626070) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 954862088324022324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815065) (lf 7969669061156398088212) (lf 7986815065) (lf 7986815065))) (node (node (lf 1677910025) (lf 5235040286) (lf 1677910025) (lf 1677910025)) (node (lf 106115288604825) (lf 7379562404179991855128) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 1008911876090347584) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 135251742343216) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 105564055650368) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 900815587817930780) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1062939682415673380) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 8560262136579375169606) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1008916274136809539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 900825483422728220) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 12349300792) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261111941) (lf 107214598701110) (lf 110512261111941) (lf 110512261111941)) (node (lf 91276186993368266130636814) (lf 94569275457580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432137) (lf 918834384642424862) (lf 14027432137) (lf 14027432137)) (node (lf 17248886993) (lf 8560226073697495678984) (lf 17248886993) (lf 17248886993))) (node (node (lf 1220629) (lf 107214597963804) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 819738698689265688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1135030262674980960) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527037) (lf 7305658333195195957270) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119309428007049) (lf 116559508168788) (lf 119309428007049) (lf 119309428007049)) (node (lf 855787295240175770) (lf 8265096191712208519192) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 9002902921859335503928) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 1008922871206674499) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 1135019264605519900) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 1071965573368102982) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217674763) (lf 83567380234264) (lf 42334217674763) (lf 42334217674763)) (node (lf 167129056133164) (lf 1135001673762045996) (lf 167129056133164) (lf 167129056133164)) (node (lf 16309215443) (lf 1008916274136809502) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 7969741115451901263886) (lf 8389566517) (lf 8389566517))) (node (node (lf 954846693886673028) (lf 116561319460892) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 963862689435271192) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 7084369478396991160372) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105569) (lf 9003083047152732979222) (lf 2105569) (lf 2105569))) (node (node (lf 86441664369572064459407374) (lf 107213927071788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 123151745007644) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490649) (lf 828740405016592398) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 127556637229126) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 900803498022076440) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 109962437656606) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 6789068426640514777096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 864780748853870616) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 105562780581952) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 900814494748966956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 17181032462) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 95662008287262) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639449) (lf 7084360455804573614104) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 1008906378532208694) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 1008905279020490804) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 819749693805658140) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 17181638744) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 83572547936280) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 116557896908828) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 819750793317302302) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958063) (lf 101164197019656) (lf 1958063) (lf 1958063))) (node (node (lf 97316510998665) (lf 1134990677303123992) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 774702701744455704) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 900819992307105846) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 9002803822876323872788) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410069) (lf 123156241842206) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495894168) (lf 7896071238244798824472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 1153035865627951152) (lf 3391773) (lf 3391773))) (node (node (lf 6641602578041397330052) (lf 954868679756505152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 864790088797028380) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 11141341222) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 8560262142076933308496) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 112163272900684) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 963875879145439260) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 13288824902) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 112159850332227) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 112161461502028) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 1135007169977434142) (lf 14027432081) (lf 14027432081)) (node (lf 1153052362330144976) (lf 9002749775282748817420) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 46731190542357) (lf 107215269134364) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 83568118448152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 8264952087519248678956) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060608667254972) (lf 9076626829067826954262) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 972878684850667656) (lf 138549740724348) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 9298167903037351002136) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 10403020812) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 9002947957855609290808) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 1008923970718318659) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 972891882211819656) (lf 138546787237916) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1049465172316979368) (lf 1044949473161969744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 107212584501272) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751783085) (lf 95667175931950) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429731860) (lf 1008918473160097822) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104664576213) (lf 9002803819577788989454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 123156241842204) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7527046284777389129752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493337) (lf 8265006135112823734324) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249050817) (lf 108862657576996) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362330137) (lf 864786790463569966) (lf 4362330137) (lf 4362330137)) (node (lf 4362592311) (lf 98967321215004) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 972862741193359374) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 118761215164496) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 1008889889079164952) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531386380) (lf 117659019165726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 6789077433839769534472) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460881) (lf 1135012668878323776) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 1008900885806055468) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 8781623034677966864398) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963853893275631750) (lf 105564055535646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974313) (lf 7822230218754297856024) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 7822320312737077985344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 9076897053841562697766) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 864791188510081078) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115557171377) (lf 94563234840604) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 936833944711200790) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 134156257230956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885655097348) (lf 13087408156) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707655931444491223180) (lf 11275468830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61028197523471) (lf 963865983540641822) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936173) (lf 1153022668803866632) (lf 17248936173) (lf 17248936173))) (node (node (lf 936828446616682632) (lf 13086474268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 864774695634042904) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 105564391194688) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 9002839851673342902292) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5972893705) (lf 138546787147806) (lf 5972893705) (lf 5972893705)) (node (lf 417835) (lf 7822320290746845429784) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 8265105225299742343240) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 9076897059339120836656) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 43435608825863) (lf 954862082686615580) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 1153052360450097232) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 128104984289447) (lf 1008918479804039244) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745161) (lf 109956397858844) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 15838961772) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399558) (lf 116561319952468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8781505959783715651750) (lf 138549740568700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 954868679756480542) (lf 15101206673) (lf 15101206673)) (node (lf 1153052362061512880) (lf 127552744914956) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 99516071190675) (lf 112161125400604) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 1134990677302820888) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 8265006130714777223212) (lf 5973385289) (lf 5973385289)) (node (lf 140753999085790) (lf 118757322850326) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 98959536406556) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1062934733606715404) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 9076770962947600744504) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 1135030259721961539) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874766045320) (lf 1008923970718318620) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1071986469458493610) (lf 1044953871208480856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112709673787525) (lf 878296495538143256) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702697) (lf 1135002773273673774) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230484) (lf 963886874261880862) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664461493) (lf 7674674275065304383502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327059) (lf 138546787147804) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 8264916047727113371672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638552) (lf 954862082686828596) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195139) (lf 134151425392676) (lf 3195139) (lf 3195139))) (node (node (lf 6509797401) (lf 95668451000366) (lf 6509797401) (lf 6509797401)) (node (lf 4228309023) (lf 112161460944924) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 1107970730014720014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 134154378182736) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 94567664025628) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 864785690750451742) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 9002686722688942260232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95667176464518) (lf 954852741401444376) (lf 95667176464518) (lf 95667176464518)) (node (lf 12282405043) (lf 112159850348620) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 95668786544686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 9003074035555431710734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 109955995164702) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107875993) (lf 7084369463003828371480) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 7822338327135587500096) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 114361021104176) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 900825489529700416) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 1135001672419213340) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 140747555692566) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 7969930297422576746566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001325703) (lf 11275624592) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349415) (lf 105562780467230) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 900818886352863262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040927441) (lf 127552476479496) (lf 16040927441) (lf 16040927441))) (node (node (lf 936845489248239752) (lf 107213926793244) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740197) (lf 954846689523630104) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1135012670488936512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 127553281785876) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 107214062026798) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7822338305145354944536) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1135024762163740750) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 114361557975096) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 1135012670153392192) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 864791188308672540) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 936845489918836784) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 9076897081329353392216) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 1153055660998295662) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 109964249645128) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 963870381587218460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499205) (lf 95668451541038) (lf 110510650499205) (lf 110510650499205)) (node (lf 25841409253391) (lf 117657408552990) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 1135006070465789982) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 7969885227341442498568) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161191059) (lf 107214463729692) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 774702701744472088) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603593) (lf 1008922876038611028) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050138345532) (lf 9002983966861419020308) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094446217) (lf 112163273637964) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 1008889885857792024) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1269883) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 17181376568) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 138551552344142) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 954875276826345500) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 2097275) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 138549405024380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 918828891647868972) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 109956397858846) (lf 14430150867) (lf 14430150867)) (node (lf 1108019665060905138) (lf 9003074034455920082956) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136316053) (lf 13086867484) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 864783497632940056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 7379562416274619760686) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105597) (lf 9002983967960930648086) (lf 2105597) (lf 2105597))) (node (node (lf 6241361941) (lf 918841537910636588) (lf 6241361941) (lf 6241361941)) (node (lf 12953559213) (lf 5234737180) (lf 12953559213) (lf 12953559213)) (node (lf 6510288977) (lf 747682759824424974) (lf 6510288977) (lf 6510288977)) (node (lf 3178801) (lf 1153055657374416952) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 783709907710230552) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 98967321215006) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 140753058881640) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891447050372) (lf 819744752580083736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686313) (lf 918834389206007862) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217428) (lf 1135030259721961502) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1135041812513849524) (lf 118756785979406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84023517546404981246148614) (lf 94568939094046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 7822203197156533583896) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 8265006136212335362102) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 107214463942708) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 138549740404764) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 891797948303196180) (lf 827427) (lf 827427)) (node (lf 3227961) (lf 130856380121176) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 109960827043868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464460) (lf 1008900880973791262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 7305703361494888349704) (lf 16040943791) (lf 16040943791))) (node (node (lf 97316511015049) (lf 1008889885857701912) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308920467) (lf 1135030261064368224) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 1008905283852566580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 9002686729286012026900) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410071) (lf 13086867486) (lf 3825410071) (lf 3825410071)) (node (lf 864792845495992488) (lf 7527136356769936703512) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1135012667535769664) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 17181311024) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 105558351306816) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 963865983540641820) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1071946881670430756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 1153040265150922822) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1135017065582231619) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 918839882200645660) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 891813891691561016) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001391241) (lf 105564056191040) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169870) (lf 95668787085358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724066449) (lf 954863182198259742) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248886961) (lf 8560262102494514708488) (lf 17248886961) (lf 17248886961))) (node (node (lf 29139004465171) (lf 105557411520540) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 864774695634059288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 783720898397323308) (lf 6510288983) (lf 6510288983)) (node (lf 1153060609204256988) (lf 1153018271696814102) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 828746454143238280) (lf 117659019796566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 9298113859841822457880) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 738675560435449868) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 9076689898154307928120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 1008922877850550356) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 116553870327836) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 140750776483867) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217674757) (lf 107212584484888) (lf 42334217674757) (lf 42334217674757)) (node (lf 167130062790702) (lf 864786795630952494) (lf 167130062790702) (lf 167130062790702)) (node (lf 14430134419) (lf 1135017065582231582) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1153012773601722382) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 117658683621404) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802102669479) (lf 1008898685709058072) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 8264961099116549947444) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105537) (lf 9076897045045469675542) (lf 2105537) (lf 2105537))) (node (node (lf 2080612377) (lf 1008900885470511148) (lf 2080612377) (lf 2080612377)) (node (lf 16980091053) (lf 138546786844700) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 10403037198) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162419) (lf 134153707094086) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 918817896531591192) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 112161460944926) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 7969660047360073564168) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448981879698046982) (lf 864774695835664408) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751733905) (lf 954868683783176256) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098999269854716052) (lf 918828893258481708) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986667575) (lf 1153030365788028942) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879239) (lf 98966985670686) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 7379508360984463310872) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 8265105215404137693238) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 17181229094) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 864785690750451740) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 792718756635082774) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 134155988795496) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496369373188) (lf 107212585435160) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 117657408552988) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 864786790262095902) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 7674674271766769500168) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 1135014318682636312) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 783709901133414424) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 1008906383364194358) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 1153018271562596372) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972893717) (lf 123151745310750) (lf 5972893717) (lf 5972893717)) (node (lf 864792845361676440) (lf 8265006119719660945432) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321749) (lf 9298122889031309770816) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 8781623053369664536624) (lf 3440925) (lf 3440925))) (node (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 900818886352863260) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 9003056057440805912656) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 954875276826345539) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 1008911876090232860) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 13959913552) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 112163273441356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 11275468878) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 900825483422728222) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362330144944) (lf 9002803818478277361676) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 46732801155093) (lf 109962102112284) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 954846689523646488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 8264961094718503436332) (lf 5973401625) (lf 5973401625)) (node (lf 1139544861982818492) (lf 1153022669743390742) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 972878684850651272) (lf 138551552704636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 11274534940) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 891797947766325260) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 1153035866164822072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 1008923977362178134) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044949476249747592) (lf 963886874261880860) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 140751447654427) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 92369916723224) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524526737) (lf 954858788178526254) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632852) (lf 1135019264605519902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1153018271159943182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650343447) (lf 123151745310748) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 774702704026288152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307448473) (lf 9298023803242437673012) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224555201) (lf 114360215797796) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6509813785) (lf 878307492130979886) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 100066832859164) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 1044920335231418382) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506485) (lf 127557308317776) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 1134990678645768216) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 123156577386526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 7305586267904576503816) (lf 16980484269) (lf 16980484269))) (node (node (lf 783705509597364358) (lf 918817891968114712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 109960827093064) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 864786797241565230) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 9002983963562884136974) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198226) (lf 105557613084702) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107974297) (lf 7896017195049270280216) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 7896107289032050409536) (lf 1827037) (lf 1827037)) (node (lf 3358987) (lf 1153055656166457382) (lf 3358987) (lf 3358987))) (node (node (lf 10773348923200854310916) (lf 878307492667850806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728441) (lf 954857684640038940) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 972862741730230294) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 135255903092846) (lf 3408193) (lf 3408193)))) (node (node (node (lf 84122371432583) (lf 10939924510) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486540) (lf 94567664025630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1008901980485435422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960209) (lf 108860778528776) (lf 16040960209) (lf 16040960209))) (node (node (lf 7674638247921714299016) (lf 11275624476) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 900803493189877784) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 954868685393788992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 108861583835156) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5973155865) (lf 94569275613228) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558540946620442) (lf 8265042148516679974936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 9298122893429356281928) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 1153055656837546032) (lf 3359007) (lf 3359007))) (node (node (lf 10846928735012479320070) (lf 1008911880586788928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 963869282075574300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 1153055658985029712) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 1135019264605519939) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039095304) (lf 954873077803057180) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399556) (lf 117657408553027) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8781442908838841073806) (lf 783720902826508332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229187940496) (lf 963875879145439262) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153051262549885104) (lf 134149814779916) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 117108257235091) (lf 112155286855708) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 774711505085366296) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 1008900880974069804) (lf 5973385241) (lf 5973385241)) (node (lf 140753999085758) (lf 127553416003606) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 221195) (lf 819749701120606252) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 100059182252060) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1071941932861472780) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 9003056044246666379320) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 83572547616792) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1135024762163740700) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 140751984590875) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 783715955561054232) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783057) (lf 918833289694380084) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311307530389) (lf 1008922871206674462) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 8781478919489890746382) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 138551552344092) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9297933715856727310360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 977398781112287384) (lf 8265096207105371308084) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3219847) (lf 1153055656032239652) (lf 3219847) (lf 3219847))) (node (node (lf 6510092317) (lf 107214061289518) (lf 6510092317) (lf 6510092317)) (node (lf 4228243487) (lf 11274928156) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 140747891392526) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 135253889826896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 95667175669788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298815690) (lf 900814488306286622) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298226494919463764140) (lf 1153011673687425032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 954846689523949592) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 954875280852942924) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 1008901985317683246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 1153052356020912142) (lf 7986913385) (lf 7986913385))) (node (node (lf 1253401) (lf 109964249595934) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 7379517368183718068248) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 7896125303430559924288) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 118759067680816) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 900825483422752832) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151792) (lf 810743593928343580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370119) (lf 13087604880) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060971) (lf 109960827043870) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 918833285130780702) (lf 1712209) (lf 1712209)) (node (lf 16040927409) (lf 134149546344456) (lf 16040927409) (lf 16040927409))) (node (node (lf 1543675923) (lf 95668450738204) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 963853888912588824) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 963880282695057480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507029) (lf 98967322124340) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 7896125281440327368728) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 8265105231896812109908) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 118759604551736) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 1135012667535679552) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 900819985864507420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 972874286937866288) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 1153055659521900632) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p27926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c10f91108f271f4c3c951358ab213da85dc1c7050642ea85cd0b90c5141b60e6833320d920ee41d8628a223073488850ef8c4243ba899c82f1013217c40451318bd618a2831c06920c5041e083856a83f7071c0fd5109838e44341459108842701940e683330425443e2fc910ea0ab073482a5105838e441240bc555102e214c4115055865a4152897c607221544b60318406a223188c8885121830e4482279cae300dd13c627984f0897f12fc2b5512b87d6019c27a8404a2531624264440387d6017420146638c6e198a3b0c8570ec121164268844a24f1e3415651258036037a3d3c1c70f4d448e0c49121806e026a424c6630f261f4c42448478a7e15042c187c98e5a050e2cf85be800b00140a1476990d21f241bb47518ed2211c3a8511f878a4342885c1c722154436304847507ed0c7618e910ca23b062488dc037012d44661f58617085a100a267c1cd20a9132e2658559099d1f8e02a910c8ec70fdc068c0d10ec61f8a88bc1a514b51e9e0fc82af0f1b1e9c3c651158e5e027a3b2c8570ec901d60e38074852703fc0a3421d85260872889c5db0bba0092278c4f10ad5430e2d08722908701244214211839a0842307c01b018d01d630790c280e701cc0008074a2230cbc108510f8d461c2c361510d838e18440fd510b850207e2884c7e5221207e2421c3e50c1a134c1fc47558eaa1f4c4218628a21320ac3c851078ac2117a41dd0ad1075441614181f889ff177c36144fd89fa157c27f510380d241ba880c52b21ff129c27d50f5864a43d287ec60d09b60fe23a9c82b0ea50cf602c809a86770cec1c0833ca1f717d431a4033838a00ca87ac1c721e943e60e3828103f2033c3c78763909a1d8a87bc00d0012054a87ac60700a207ea1ffc3eb07fd43ce0318402862f07840948313862e0dec18950f18b0616742dd505580d24152877c4eb07fd43b62ab815b87921c820abc15b002a055a365c5830a6616ea363c6cb0ba21b1a875c587092e43a639985bea1cf1ca439150e590c61e664258798a1c71ab43588d6aa1c308f414750df8d461b1286ec3c70669436e0818154a1b31cb42e050d78fde217c3fc41d7838a00c412c81d6a1ab18e432f50d38d461b22868c72f07bd433e0e682138c46084a866c3a7078a0f7a2e1c3830e4117062e185570b811f461bb87df0fa11efe42987bea197068c06150c989521a9a863c1cf0482009285bc049216d431680683650255430e18f81fa9ffb0f0c1ec4f9d8c220fde1f283f68ddb3ff437686eb1f393ff67d286f11ff91cfe0c1873e9f331b8c3708f98a1830dfc1c58270a17f073430f85e695c703743a54ac395c62b0c3558ac095c71ab43588ae2a17b01c43c3c78710b21d323d5c84d0f5542ee31481f92173037441d47a790ae1e9a85bc3e507ee1f8603887e110ae1d2a85aca5b036629d2859c4b321632184405c853101542be1db83d290a3218437b87438e862142856c8570fc142ae2ae856908c142a60e281d6a14f30345d181b515ed1c0e37e87029dc705ac0b281731dc5429652081b114951c0637e870080670bcc2f7803303b1428e35f8712a143040c09640c9888215c422940c5818a002c064509f8b12118284ec5a10db61c8284dc6bb0d6a179a84cc3a10c8a1c1a2a4c3c50b3e1cc4390861b0752161c38a863907c1116e2cf909888ab11542a4845aa1331cc484bc3c50e454256827877a87c7163438a43e18e261c5435185f90bcd04ce1608696825f04bc0068132813f0f8c1bc83e0813b027c004809c8e7f016404e473d800e1cfc39e503f856a40fa849c3cb0e4942462f781d6a0ff0fac83f508f87921c7a10ec1cd0c320874107508d85ca0e32845c2dd066d42266dc856aa10f21643c350858d461b72841c4252103185c83e507f89da108c2024105820a0e32053c1a3014d10061f58400a0fb0fac201507b8c4a0a72837c3eb20dd41e61be82a0a0ef16542cd8d1ea0eb006c0ae507388f21d143be50718426187c3118724a0df1894201506d8c460842835c1cd042541a608f81250049419e11f82a0a0cb1624263440787d6101a831c3eb0c4a101a830c1cd0c4a084a82fc4a709991d76426875ca0bb0ea41ef47f790d21fda82dc5871859416635186c28f73161423047498e921ee282bc587075a1c5282ac6250421204e41687fd90d2204a3a2c7450ff91e5e42f8796a0a721744175051a09a139a40dc8351035413e3a18816a09b206c41a87c0a0971ed4429876ea093068c06c50478df60c7c379503d8d5a0e7438242b9857240f2822c7b510a62182821c23f053941063a38864a07f0e9c1ec5033873640ca81ec36507b140ee1b0900aa073073c0e8838ca06f08fc13b50178dfa405a81ac0570132002c06c50338dfa16043568704a0630ed480d476d90be1db2817d01d07a540b60ed83ab04e11ece42f87b2a0570fb41f7856aa053142425184b6a04f128c270502585ba4082811c397072a3092810c23f07560e3280fc6fd06961ab41e98703203b21743eb501b85b20caa80cc35d0329405e2c08704a02b049c0cb50138f0a037642b878c81b7036c00980dc8fbb1d243ee47a58e921e923d0c84b0f411e76434879ca023040c012500f894e132242ec85f10b91dde43487768eff20d43bf500d86be402e1d283d88ee70eac13947478e8e1dca804c095032d) (q (ReplayFast.packedGroup 6 0x486e3b4885b0fbd48662cd80cd0359485e2fd81f0a10b14bc22d83c50b3e1c8430d9084a42b0bec3da88610e09484e3979211874e0b2c1ef520f83b60c3a906c4a709f1482e35886f6a41312742e052078b3a14bc2de5205888211ea901c127062134e635586ad1a7148061d391d6a3ff015c06f51fd874e0b2c88f51fb8cae1c528fcc865104216a28fbc15f23d647c485382c9223d47d62bc87dea3e70c1436351f1835e299a8f7c7ef08ad47b653f81b5149947ae1d390a7a14e47ac0dd81b1162147ae5b281af192d47a60d981b11ab10afe1d482bea3cf18841ff51e5874e0b248eb504da09a1392839c59b027e0fcc83981aca3c70b641ce86ad0fbe044c8f0d04505f5477e42e87de862b0c548eec38704e5476e1c18272a3b302a413a51d7878a1cc41ef51d58af21aac38251d38d56405a8e8c80b096511560588454857f0afc1e183dea39f0fcc27251c385b21da28ddc59d238511568e691bb08a947361cc85770162472e08d81a8a39314d48e3c5830b7947161b282cf013d470e29385bca3830df40fa829c841b186410651bf8f4a20028dec74310c146ee3f98770a373188420151b78fea21928dac645104a02c4805c8630fe6115a77dc1a51df53c361e08353201539860fe829a9caf1d1423c4e5380ce1002029c3c106b60f72028cf0d00a201540298e5280a33c3473080511cad3c36022804700923c328d9c5f7217700e40f7442d885a42ea808c05f202146c630881f8a17b42f48bd42a9849a0aa25b7c06116dd449602f912502b946be05280de8f4300b485e91a485330a6406f4757851e1e843ab51ad8c0e17bc31447958b3e1c82260c06322710a2601e80fc850f018426041fb8bde00b430380430e9a1d2c84380dd104e076441a903d03f60b641cc828705121da43ca825ea3570cac82684e0a35300ec09851a7902a13728d2c5ef22f500160d58004a3471eac15651a18c0a1054016919f8bde1d528cec5df0b9e1b228cdc029008601c282ac21520a9466601486010eab1d54038519790821d4c03943f78c0211b41fb519584a60ab2882c60b2209464e3058832a323019c84044258c2e10928c7c609005211b485b518d888618f28c5c2dd0671462630b90f2a30f161c38a51858c16011c145918380e22b8c0fc4425884a43ca8c0c625041d45fe02d809aa2db0f448b6517d80ae03840c18096a2f700c412990a8a2f3202c40f51778bfa07c28bac55709f545ce05f8462a01f049c80747598296042a0e2c0590302026a025c0a104a600c402581c501fe069405987590ebe001c3c585c52151001602587610eca001406751718abe16ea8b7c231013545b602682810c0e1e9a56cc4d515b145ae108820f03e240940f75169870609da8b3c5ef210e20f4314511980ba4462234c7bd0655118e231855b08d11e4e3088055050611b43c94b6f8532187c83544c185322dba25fc4c1097d45961ad83d8a2c70f041ed51618f321d5a8afc7af105d0346027910d050a03428aec2dd0619456e311820ea2b30b948645157848e179a8aac3c90719454e2c3870ea2a3187420350318b06131a41dc04d20610fde41d83f6a29f161422f41218242042a8a6ca4d15b204e453f4b29965233fc09c8c4ca29715842df51498c2a18d28a3c08f18994516562813f15b144be171810aa2131cd41ef50fd8ac216ea87cc05d080142ee02e8856a133378c2b550918e821e42838c04d225d40f630381f89f3b187420247938f263e72434c8691e6d40c68a2861105021e4a7ccc731013d1f9e2c285be8f271f9c3c981f8852b0a545b7c61f041d21a679c840b1e69217e5b78b1b03622c0242cc6250809215e30b840490a7013487c484d8c0e42ea425c609221120e60e69070906b010c8974833808e442a415c3e521f90c7602a831c90531b7c7cc4827838a4242412c6fd213115262a4845a8193120c06447098dfa1c220eac1c503a907660e281d88353066c0d44823868640c20d6c19d035907de0e381f687f30f941fc41f9838e07e23efc6fd20791c1637e870487f70f941fd47078dfa1c1a3e1c7df0f851e063ef87808eeb1f7c3ba47cb906a1f2a410c8351065203e41a880e8fff20d43ff47f5906a1fd23a0c82b0e811f9641587e48ebf20ac3af47f390961fca3f5c84b0fd51fa642987e88f6b214c3da47af90be1eba39dc85f0e751fbe42f87ee8f9b21a43e640a390d2028a3ddc8690f75201642688048f0721343c1475b90b21d6a16dc85705b5001e42b80068b9720e42e545559052155240fc8230aa91f3e41285548f9b207c2aa47cb904e15523d7c8210aa90dde3e783768eaf1f341bb473b8f960dda16dc7af05b5028e3ab80a2800f1cec00347418e82001a8a2c61100aa11bc1fb51438c3a0ffa886c04f221943c629390f09087104c42150f387d643ca0ebc5f103ad3e7602a8f9ca07f0f0c81f507f80ce41fa82dc58520b5042e0d0810a8497073c125420f839a083a106c1cd041911261f6844883e7072c0f941f1839607c20f7c1cb03dd082e0e6820a880b0fac20242e983a20ba20f6c1cb03d9405e1d19016a0db0194836512b8c4244aa10ec061043942761e4909ca0c301a48305141870e0e0c19b513f86d60e941b64279894e13da13ac27506fa09e289ec05d080d44ee02e91398c3a41f2812c3c7204944de12680b28fa7) (ReplayFast.packedGroup 6 0x1fb464b8749162248c4626809e995f411417c47498fda325c3a48caf195a3e64626c2d1189932be0de8ba299570b5488f4ca9a356322e82081a898fb12442c287c88e931fb464b874924b6322a3a4c7ed192e32a414a8c5f247a32bc1d08cab0e9231f41af8c4c8e93497c35682d90e9132ae36686cf195616841e2872f0e4132a629185170a3e32b46558ca924c31ce48ddc5832375497e0898ba2a4bb115c2a785a8a4b70d64626525985b20d1417c52558e6a4946168809ea49f15bc28d85a887c719541f1524387860b041ef455385f61ec43db8769101e154c25b523d8fda325c1d48a7f078a1cac1ef82cf189948c61b28c4c8fdb1fb453f51ab8c8a15f4384495b8afa20923f6c7ed12b5451e1ae8232994f0dd412782f8994b110422b47ed852a317c1c990231746161465280b10ada161c657882510ca1d1c0d4810d10c21d0c42d87fd0b0632a43f692310a0614bc2d98cab2356451c2cb8ca6a4630a5462f839320462e8c2c28ca5016215b42c38caf104a21943a381a9021a160c65491cd18fa1fb46269227811e0d8c0cb5147894647b42708341026a451c0c751ed8a121aac37b4f798b3a16fa3f6c3cd214d0a563f683cd052a429a3a4c2fb0dee1d2442a495f901612da379c20721b90a5614a895f0de632ba4afc7ed052a0ebc8f6895b995a06fc5d146f3852a29fc14a87ed12be256c1668ba3037e32b424e90230b0632a435591d310c21d0c90f872d0a0614bc65591ab0dee1bcc1e883470c4e3de4645869f23ef1b4c36c864b8ca6192c2f351ab8d9a1b3c8768c8aa2cb020c07e5023893a1f226abc3c122c9277635692148fdb0a548fe8c96879f076c16f830c86e30f141ec4295a3ee47f41b883cf16ca47a46068ac92046140c29785351aae3554251857b052a356c1d7858713ba1fb4403859f0e5216fc38a871308fe124c31f86a91aa2354c25b8441246127764f089dd0ffa409c6a18587075e167c39483c90e2a1c84391864d244d0a5629a8d550af614bc6ab84a30a061bfc35591d310b621842cf87fd1016409c25b8d43021a046c1e48d3107560b74188830d0bfa076c36186a30e421c9419b83390b6e0a1c0c1814d052a03ea811d24f159112c605d9254887f08fc15b83cb05410f3e1b891fd0362429c8f483cf087e12c45f786ad204512c60d891e9087e1aa42588c1f0d56408e9218c24896306c453384b1075647a4093831105ae0b748d5443f8d5214d460f86b10d562fbc61283ab0b0e48f21e7c1b114ce47f48f490a707720dc421f8bef07564944281852f0a6a308460f84a320460f3c1e8849d23da30942bc870510c21d0c37b86cd0d9e2ffc2cf872d21da16fa811c3ab23da309481185790e0a2184433880b0fba12dc1e9810d068e2ffc5dd82dd24af076c1865255816e0092920c2c503b608ca258c91712360d1c5ff8bbb05ba023c1628197032a048c08e814d2482009405b902c887f06c48fe91e9214e10fc258523b8e8a11ea258d22b14cd10fe17581b114ce47f48f490a706e2067425892510a5e30842cc84a3069648ec1d78c250d8e495437e857923ea3e9c60d885b0b6e16cc05f87cd087e118291dcbbb0a5e3084251808f058a48ec60d91ed24ab15dc2818c2524a742cc8fa52518362299c8fe924fa43e47a2926c7cb10c946ae8d58bfea49740bc382524985f620463a48810a4830e0c863814d04060cd21b8d1fd06e247a2693c2d9158b1acc3df4371a3fa429c69381b1158a49041a082d917de0eac533837123da30948ded21f0a0614bc29a8c21183e1b3c35585790dee46f438251ab836246ac533524787a6407438352419a4e2b141a09241248b06c48d5d21f077a140c29785351842307c2cc813f0d9e128c8d552438b0e48e2920cd270362299a91fc5870e2548ee24980bf01f948d622084509a4f47f4693923b246a47a291dc3ab075e34c43568d5aa46b47f456491fd1a4e48ec8fb8b6519e20d8c1629234a47b1ca4389521da4761aa43558d55024e13242af921ca477160c2c38d550d56356a693d1fd23ee2d946938d3106c633c2813c5030a5e14d46ab8d550b3204fc3679026a473167c917c7290b79487624e85ba9a4f47f48fb8b65158a0c641a082eb05b20d9c90e8d5523d230342c185351592023c1628d53245e0de41be83af1ab616043df87df021a216c0c881350b360ef43bb87bb035a0c9c06580cd03ea0a6c693522fa3fa47dc9178b64a46f043409a8190a43b47f48f491fd158a0b6490e8d5b24470ebc8f6521da43a0d042bc87bea43b046c606521585b21efe1ce92148ef70ef42cc813f0d9e06b419587bf0ef547b62c392229a9719b41e5829d00c20a82562d1fd158a47dc90e8b64958b352c8f68ac506ba2a4a6a5c2cd1a95489e30d83e0a3d71ca42e04d4ba3fa352c8f59227243948ae9108c1e9a9747dc8fe8d4b214e48dc2b685830b0e489c6a18c0d1aaa356c1ab8d310d6612749155237a3fa47dc6a590a7244e350c1ab9235a45e34c2919c4ab021548c60d28456a45f303424e9223245b356c3568581245743641cd85030a5e14d40c68d571aaa03f408d84a3015212dc0d492298eea2042913c1b117fe48961ae8bbaa4471ccc8fd52218a6a487e24e90d89a97352c5b281b916ed47a68f48c0d0372308a6a5d21f1a960d74680521f837248766a1835d19e1))) (q (q (ReplayFast.packedGroup 6 0xa4e02281630525035e0d180d693470a14156494b9c3e23f401c837f071609dc4a58d9504ae36244d18ded041e189430c8e151c36012420a85eb2331268e1418cc8929700fc01c8d9504ae36246e2894b1bda0a0c3058047055a1e340fc494b842a08647068e1b02e218044a591972261252e1c283890812105420d841d1c2a385c70c906110b2189483f84eb067123f66fc88fd24e2387247ec37f071609dc4d181a30342072c01285d303e6269c1c2894b24da23f24d1c9a306fe0e2c13b81a1070a068c6fc92791b1e26946ce829d039a009470e926b11fa252c442849d036626c26cecd8f244a068c06f81a1034649dc0e692670049363e6f28d8f1b3949e62b4855d08cd379612982571bc949de93b8285050237d293bc5690ac615742b38da70506422293ac1a301bd268e4d18df8a4e737b41408dae934f06840d189a6934738744d1927184ae3652937c093230718cc21b49a98346037c13d9182934f07bc0e585d30049268e1bf838b04ee268c70e855d0ad2119c4d489a524d606841c281a3117a269c0e580250ba6252c47e897903e649b680681b11341269e0d081a324da00944d38978a4db25dc4d3c67d046926960d081a3134a269c012526b9c2e113c6ca48bda09206840d1926b004a252c47e8979011e06bc45e526b928e23ec4bb808f248b06bc45d49a9871606841c281a3053648949338025135249144a35267935a252c922c0cd1b5d48b6074904881af03a406b49a38342068c0e680251c3a15742b48467134609544d3922b9b2a113c70b86811c49268e2e983eb1b2a095c4d3844f1c2e378470a888503de085c10c8d891c36105424d89a2a44b06840d1899b133200926c7c2551b1d487624d9048a147162c1d690a2a41707f41ae8236a3db19ac83e51e98c9219442f351d78bf2131231dc63b0ad50c2e1858824a37b0914150514587da117a652c5711949429e32786470bcd421635b86bd0bcd1b262ec85cd0d91409e21e84350c2e101a1b9c7451031098e15e81fd21ba08dc1c3867b05390976131837304b9402e53281b314f9355645881b911c9142e03c82bb01f50f56251850b096d0a561ea8295214d1d262be900b23550a561ea8749052a47a26a9c0d501f535461c982a71aa9346604782d301f92b5e24a8462904b17f40f947ed83fe08ca151c35d040608ca14fc2a307060a7a239c57123f2209214ac3d50e920a5423981b11a321fb42b685851aa2161c6ad864501622b5c43187f308b2354a6aac23d04bd116622084588fdb408c3f64d318caa117a56bc581073e1fb40d8870515ae1f7c90e8d3095af06c429a91d31aa911ce56b83d50e920a54239501589461f32755c72d1a8719b45dd4cff8e5a16f260dc6db1835307e06581ac983b07f45f7d14105392b260a7819488e72b24678847297cb0d2c9054bbb87961c8a239cac919fe30346128bd107263aac61286fd181a0ee442d886110ca1ddc3fe880b17ca0d2c5f78bbb011e405460f85790d5611cc0cb8195021a05448148c2088e70674281852f1842166425187cb096e04340c78135035a137c2398c1c97cb219c3ee88610e86167c6068c2517a20e4c90f83d30a6a14bc1538c1f18422f948f6866d0d9a424a67fcc0d184a2f441c98ac917fe0d1c8de4ad787aa1d2456b835706c633fc6a18bba9d5747549154d43959206c46a18d5b243e14d48138d55102a21748e94cff8e920f5467f4ad787aa1d2456b8cff99fe34e62c3859f21d133fe24e8ac899e3161c8114ad795ae0d7467f83d519e133fe3a481b1244a2b5e1ea8ad70e9133b62ce852f0b752bde35686452356407c42d88610ed21ed46534ad786ce0d0456482d3093a2b5c0d8922d1a612b5e5648c0d17de2ffc16c92449593299c3f6c1b115910f563a487ed247a499c56b83a50e7233b41ad83d515260d0424e85c10a5e063407d80cb15ed33b63a487ed247a499c9358f9895af1fb43a4926715ae338e1e2873123e12b5e3a487ed24ce2b5c16a91d695ef338c6768cff05b21dea56dc58715ed2b5e3f6874924ce1ce40299243078a447c22d859f210a0f7493686830b7e2b6c56b80db0b82160c69c80cd0a5e061436391451d5549b616a82c1156149ae16a8a92a4cf48f4933526986b64452933cd0103662eea932c5730fbd44261d483c52211498e1688f98a4a30d94928525f8d660bea92dc72f238948f61b2923985a2445215cc3c30571421639883a90b0e1c4c91c908524630ea439b8052a3e30e941b083dca02b14d480a51bf8162097a895d12b10b20cda820c95f10c1306e0a8833896f3167c2de4b73878a1cac1ee4b4f8b42425a599c5fb03dd0a3e14791bf08f51dd61cf91cd0d661dd443391aa95ef1cdc38a4a4d860a1b12469c3a507b91fb63a4829515ee293424e82d5169e06bc59988d311aa0e7c2a48c7d223e1f245bc8b73074a15b42c186450fda34e45ba8709208247325a7c739149a12742e082d5033a2f4448d89170a92116c63e911f0f9230943368c1b071e0e942b685830dfa2f9432287ed1a7214fc1df823d0e12427442d91c3169d4116428901682871cc40a14c4d8d9e3cba5afc0cd0ef52bde5af8af703662dda5afc1af036e308a526d1f114992d3e5af81af17fd1fb65a781af17dd1d263a487ed192e31341a091148e931fb464b872f0e912c4617881a88e93) (ReplayFast.packedGroup 6 0xe44d349a3a0aa36524b6c9450366264a443c38b070a119c30c80450446083c15080030aba07340d08563034603644438087012210c401285bb134625b46ce81bb135136764b6895919b706cc4fd49a386fe0e1434283de92db23d449c81b91229221e2338619008a088c00185f30c69119e443846712d922f666d922488cf221c82488871bf20114718837f071609c44d18e110342068c45e89bd08ce130401280910126343e4a088b7035e23da4dec5690ac615742b38d9704a6426245ec8bd006e119c0428dc71bd2365a443cdf924e6221a4cccdb7050237ca443c887070a0e2c14d837f1c6209c44de899911fe02c485589b8937b385c1c2838b0536268c02281a1034638444de802499b72a7c0428cc8910f0e141c5829b1346385c0228df91b2e36446c5828107d606840d189bd0eaa009483e897b0126221a4dec5690aba11844de8ab3156a2a3c240808d156126f6043808519ba33642408cda9347385c0228df9071606841c281a31c8e268c14d8d0f1b22362c237828119ba26f455a80850049343e1c2838b13460a6c1bf8e3104e2385c6fc8de11b5e37b4129846f0502343a4d1ce4706fe0e2c71882711c2e01142b4855d1b2a25b46ce84611346103470d49a393460a5483dc08d010e296c54a80b11519268e0d081a3004a0a5482480910126268c47b906f835e25024b6c38b070a25b2723cd951c8e0dfc1c58e3104e200440228df9117a41561298de09c8f0e2c70b8df9070a391a718ce17008a37e41c581a1070a068c0e58039004a38447188e47853649cc4df846f1b5d38c60228df9000638c46ca48b98122024c47c8945035e22e271cc8e9127206bc4b84e31834606840e58039004a17ec82480391c62089c0f883011b8a069447c4e3186fe0e141ec8e0d07a226144ac8915011e06bc4d44e1187d638524a3c947248a23ea707c1a1034625dc4bc80249bd306945d84de58cea38e26e4c2531bd136fe1b1823291fb19cc70d42879c3e36bc1438dec808b011447e8e1a95c701c457191049b3b19cc0014d8fa32a3782279c04709e6441268dc0f3151d062e0d0803f0602062c0954a4d9b2237d46f780d11b4d25b614e9274908700a46ca47e19a3a2f3c0d98c5c8f430f44708474f807e0c2a39ec0490fc2210a2e3c7191c8d0c0e6c4841d082a0c0a022c0450b8e1c2e6c4841b1c2d02ae0558bb28dd702c454f45c780061a2c71245c587160e140d180df20f643ca232d10d1b5d108e06e8834860738642328e14815741bc11a40459b12108c6ca804501550a6670a8ccf1bc102ae01486270346385470b8605216e463c2378e1f1b5e0a643a740458dd638646fc8d891b2a1e846f086270846000c6fc8d891b2a293434e83eb005215a40d0855d0346072c0128461007e387c6e286011a3618a42e285c70bda3884385896d1b1e37440b1804502e203fc3a6874b0e7a03740559105060637b26c7c5fb03c207743628b2b8bbe197a055cb2b01562baa181c0030e16363c71186e71c1a085418186c701fa14dc5494d8f89d6443c29b885892db06841c2838912da0614276815d1c1a44ac3738537221e388a68dc02910821d4c039817102be344e4b68dd0949b19d471247a184a646943d087890f16010c02287ab0ea60ab4039827b02be25b493a8da28847108c5264ccf80924682526c0030cee37e46ca8e1f034638540688daf01b2126c14a44238dd638642118294909b015442640d1814211d406846eb8a06000c37886eb0dca15742b38e0d1c42389471185f9221e1a8c3858a4d098d2a9e6df87191b7927de31c90be935322bc45a81b111a1268e45b8235012621aa4b6c1a109da05524a5c1e504e123f600187ad8ac60e1434286730e451ea64b681b113ed1d560d081a32225000e6fc80031c39119e0d184c1010e0362232c423227105c6022816300dd02d605080b480070dfc1c5827711fa000c6c48d9504ae00dc6e281a514ba02145d840039b2a05c447e8027000611942338e1b009217ac20a86050ea9119e0138e150c3a41f4204842308ce48746d7474f9c361d3c6f6446784ae119c13d82ad23361d4c3d644678086386c2338281207a2b8c8cd44678086386c6f68e190bd6083c85e8de1042a1bc47064465a4d615a42ae846504ae01b41bf838b04ee119a3a7c0470c0e26a2233c0fd154d000e0b888fd004e119c2f8874f0006012485e840f1c2d000e2b4855d08ca095c036802706fe0e2c13b800308121ea407b84c10cf638c23d4d26b154d000e2f8917b0f121d7412b90bd000649ac05a474f8cfa05c2233c17104ae23f41bf838b04ee15a42ae87a90e9e078411484672456344c1bf83850cf60f6c68d834b1c211ea612b817106fe0e2c13b85690aba119c9158cce8e9f19ec6f4417983460a620b8c94b04f623f40b881791b29075e84387a882f3095c15687a9210e075c6c480391bc105c64a5827b11fa009c0b88d8f1bc217c485491a30f1105c61c5838512960a7415088fd007e09ec01381791b2a095c15687ad0ea601bc6e2815f02c605c46e88e0d065b0cb487b4179934605e4039874f0f5649c41564179808a01240d0815f1ba205540a98179065a371c0b88e0e82f301146e890551c1a13b40b881791b91268e02484091c2a1894879494b929637846ca894b1c3e363c0eb87890f56268c0d180df1b5d)) (q (ReplayFast.packedGroup 6 0x1c64712406b882a000c0208e1d00d600a46c98d8b1b22212c41d8d9f0cee3662035c06d000601ac3028415008215a42b1855d0ace01c43a580dd215a0fe426884231b52369c88287e321120c640ab8aa700e21d2c06e873d00ea36d40c28daa884710543028003008201c43a590ad01ba42dc70e910d08de37243028415216e11bc70e9071149a19dc6f840d7800601047008d9b1b6e00a406b80710e9603742118dd900ca37cc3088832884738046db8d9b0006035c0688e43008200a4038874b215a20ac2e38e4483ef385406bc4151c35001e001806d1c3a01a40318007046a07dc07b80b5816a035a0fbc06d000601a40038235070a018c1c5829b1c3a19dc6f68e1f218236bc1458cc9134637e20c5c60b220a07e41458da8800f000c031806900ce01b470e8d1b046e001c33b8df9031636bc6c6874b01ba37b441a91931c85062e4218daf1c3622f46f68dd1031620d46e287910ea605c2003c06d000601a468d8237070a018c1c5829b00ce010407b8de503ee001c6db841b1b65001e036870b1b3637646f989991c6a00a40508419000e38f43a5818b02e2372a0fbc06300ce01a402081f71b3637646db8df3133217220fbc04100d2019c03181f71b7a49dc53c8ab1156a0ff455c84231b4e368c6dc8d8b027200a427944239b1a11c43a584231be907de6d98dd51b3237c46c6802901420a040fb4dbd802e387431c85fb003218742f3806300ce01a40208de71b4e368c6c58607005201c43a5875301ba210487a86291b7a17b43518dba9bcf019c0348d8d0e9603748388dec9b1b01cc8cd8d8c9bcb000c031806900ce37ac6d48e011b26373c6fe8029083646148cd8e030e96037487a8e070e32382268dcdf900060e14031838b00d20a6c0368de524ee346a6f2c00300c6387433b80f70169375e6f882811b65372670186771bf9370e01e8dc29b1b05946c64dc782a2064a6e1c5fb04da07ba28ac5151b4b336c6d2496792ce06c44934cdb99b606c40dc893899b7336c48a4da592b223d40df89709b4311748654d9d81c2039c0014ccd834633340014d8f88220a526aad0a5147d33462068294999b432c3b0c6590181099e1338b328b9300a48cd80a103ef001c3a5413d81de00d404c40cf8342068c0e680690049001e0e3876101ba07e40fb80cf0b9204f40034c618836181c8cf4b1f8eaa41f2554c9bb193606bc5b449bb837606c458a49b98012037a4d8c1b3193126b620d829493532f4c0d88c60934f018406f49a599f62f144d0c1b118ad251654481af14e124062c083a30e0d233607e80da917b107470c446788ce11c42378e2c8a2b06840d18295010e02440128515122222ac0e089348a2b14543afc8cd035e255228ac1bb1aa9119e2b485630aba159c6d9908908da36c2156c5150272375a143c1b1152102d653a8a5b016a19d42b1855d0b7d035e53a85690716158c1c2855d0ace0a8454b8a8f019a36a46d9908924ee11b40348db0816b06cc54d408d819a2aa2022c2570559000e00180d70cb2035c0018045011a0a1c0d081a3016a072c2fd803903e600941c2900d092a21d443d81b1112502d606b8d951bf2112c022808d050e37844d1922d00620e2c1c28daf016a1d7c3c591a51c36088c14d8ded050222f206bc003008a02341438df907160dfc2338039006e021404482710cee240406b89451b3e362c1428a4714be06bc53c4945928a094c3d0ca770f4229124a2cde71b4a370c14281a514bd2406046800306fe0e2c0228467007209c433b8287010a37e41c2829d043e0f644d188fd954a221e53b81b114b91e860d78a5c8e67385470d84111c31119e6ca81a30342119c0128003008a02341438df906fe0e1439986770d16221c10f821707b637243d089a0910f0e2c1c2829d01ae49dc4809225016226ea399c1a30342119c01283eb0006011404682871bf20e2c1bf838504e2085c70a8ded0cee0a7470f80d7050636bc23a89be88cf000c022808d1bf20e2c1bf83850396073413886770d160a7406b9277244a23fc4dc80b11b410a1e6fc838b06fe0a1c0e58271134625da143c0451bf20e2c1bf8287007209c44d18c43176206bc58f808315190a1e0d081a3004a174c0468045070a23e44a2828703e221fc24d809b207606c44c242879bf20e2c1bf82711346383a046c287011a37940014287808a119c0e68df9071606841bf8389034636541438223043e085c138873307d6009401b808501120c344d18dc514ba29140898aa08e67386c3b18e151bc218148b391a4850f1ccc44382870ec7103470a4287910e1ccc233808d0c3e083c13d8d950cc207d470a82870c0a013c050846f0ec5221e6fc84670ad2157402281cd08c2023430f820f1b2a0e2c0d0837f03460fac012803904e2221c01c89a320f63332443c40923d91cce00188fd011b37e40228467134e085c4d18569008a119c2ae81cd08c2221c4d3837f0716085c1388e17011a000c3998085134a2aa2046c1cd0342068c1f58625004a023483e49a79c2e011423381cd000606840d189a70bf600e40f88755004a084478683eb134a249c4b381b113d1269e6fc804508ce221c4d3838b06fe09c44d4918104f6365470d8de11b1e075c8d249a999a2269670a846d1c3d1cce0d081a3004a26942e985e10cbe26b434e84830e6626c24d3c24d1346) (ReplayFast.packedGroup 6 0x199c33585e68acf0ef483945638732329a285c3c918350a8e03e82a285b70354285417189063292015c02b02e107261d5920e809b0134885419f83920b6a051c19f014509ae159826a8a2b01548d8446787522dca232c3a1235511761f590ee88470e5c80f43f788ea18241428662865b1bb436f86e70dca3e6a040c5fb01010c2e1d48ada860708ac8d9406980d22162135c3cb04d50bde1d681270d7e0c42156c1fd21b9056e2cf815a8533161424885b884d70804335904284cf1cbc84b41fb87060de4162827283f30b241ef41f78e6a41720ccc3c71cc1062e22085770aa905e61c3837b03b609ca0b1c3ab23ba0c3a0a3c39723a9035e03090ce819f0f2c336871e816b016c10d8098815700e41128266810300f413681f280f300ec30791a880eb17ec13581ee80e7149429185171ae900a60d081a3005101c60d781b714e101ae85c81f88093017c06f404383623582000c00100863622023c3650465010e024804300ae3672021c049008e38741c5838500d601c402e805b00f201dc14d87330ce6010c93b8b21176606bc6224071881202ac001875500e241f470a8e190816385a035c0490156011c70e85630aba01ac00180710b760a5405581a10346024c0488d0f004a25b447c406b8716158c1c2856700ba01ec02d805900f201dc14d84f919b22ca403540499c3a02ac6668049008e158c2b3805d00b6020403f805700b213e41c2838b05362a3c5218a75153204e4035c0751b9d012602385630ace0124001805d00b213e403580731bf6373c6ff873315b101ce023804900060e1402d838b00ae0a6c039806b00ba158c2b3805909f21ccc03a8a9300fa453203acdcd0502368a039c05d0ac6159c02c84f915622a3c55c8a7900fa0ab4523406b8092000c02e85630ace011c02c84f9070a016c1c5805705363874339804324ee01cc1158a8e80870e1402d838b00ae0a6c02e8dfb1bd6010c03540738006017402b838500b60e2c14d927700e62ac455c8ab507e626f2024ce1d0156035a023c075008e017421580ab163d011e0008d890092011c05a82950ec6385a05ac0ab009238740388003028e37e402c805b019e37bc6cb8dd30c0e02d20a3c0571b5d033e02c805b0c0a36546f68dd1016b02840d588528093012470d40ab801200d4001404780023624055842f008e3874001807b0102015c05a4047881238741c581a1070a068c01a80d70126038403d829b008e051c0678989131600920a3cdd71bf9033e1bf8563070a1574233867507be16fc28a40ab9c3a06840d181cd00ea016c001803501ae22e4012407580023622039c38b06fe2a7c547822b04e101c60778da080d737ec02a8e0300ae01646d4818b1b9e11d4145879118e233743f2807d07f604e45a240498f5a3872023c1a1034625ec4be8024808718243088df4800338743d68000808306fc0dc8ae8806706cc57a40278ac60e148734007800e292408a8a60800f046c08b8a3e800301b470e838b070a001c00084091bf2386c20a841b0e1622f403a8e1500660024013803b007a0c0c6e28de11c3e171415085ef1b5e010c14280ab008201bc279874d0e9637b484387650c4a216483081d920fe134418c810f028e3742020c15f02c6344a019c3eb1c3a068c0678da1018e37b4072824d04da181c6d78de1106600b480988268003000470d4029839600f40124001800e01b470e800107d600a402480331c3a19dc70b4033800e00041f58041019e00ec01e80328083001c0008049008237b4035804700e237e493b80728083387403a80a90332068c004804100d2018c063826d1bc201c46c38ded03f636ba039c74b01ba40f46f6406ba092039470b40498002001c024806b001200ec01e81f7053205e4019cde11b8a17bc70f86010c5220f442090870ea600cc03981711c1a057c1968dd0853300f401d83eb1c3a37846e28daf0bde010c038874d0ea6421c42081d90c520bdc30186011c42388c70f86390d4617e485f41f7800e01ac01e80491bc237b40238c6080d7012400083eb0342068c067806b03ee01c43a580dd1bf237846f681cb106a00940318dae83ef06840d18041008e00940e58dde80d7012400083eb019e07dc035807083ef1d4c42091ad1bd901ae0238dec809300041f5800700da3874014c027005a00ac0678de11b8a17ec6e1826d03e60c0411b4001800e01b40008049004e00b4035847f005101ae70e81a300ea031c1368de0809301ac0fb8e1d053201d402480710e9a421c70e81a3018e093413688270cee3cda14cce1d034638a422e8da101ca031c6d8824d04da010c6f180710f0e209a035c47f00d5035e0d187610185000600380011c2a181485b8e1f1c3a11d42368ccf01ae07de01e829881af01d40d18daf0186031c072826d1e6d01d622e8e16800338740d18001004e00ac70f8e1505323714136830b018e388422e85ed07ee385a035c06d005310dc14a4007800601ac0308ded000601ac0308075000e07dc014884300060104038874b01ba40f470f82831bf100a600180411c02366c6f98e4300522b8a03ac66d00d6387433b806d119901ae0038e15000e000c02080d7082a18140358d95005201c485b874b215a108c03a84651b7101d60328da30cc201d2211c00300ca3874237847500ea375433b8dda80eb01044158e1f1c46)))) (q (q (q (ReplayFast.packedGroup 6 0x39ea187c38106f20c3a139c1cb04e53ff61d28ffca12315cc2ba8a72a113418411b4a418b462902090c4ab0241407e2ba857114d122f6170901e85ff195c6c941e58756079445e82ff0619421e8438fc284e7073c1395087882a3eaa3acc5710ade3572257c4af0eb141fe290891aa0f7095479b506b8c5a41aa27fc5f909fe197a413c8270bb21b0a839c5f50bee0c3a833c5750ae215bc6134a41a0ce29040de8a58a0cf01c40d98a3e85ff0eac17f4b2b8b1a117a2e8c5d11655417616980fa9bc30d8c0938de09ea3072c7a850559b3a031a16fc0bd0049048616f8120a09317ec85d475985be1d6270bce17036606e42878c149c2f385c0df850f175540f61c3837d16ed40862b985750ae230b280fc6b9219140761c090c8a0170c4c18883ab03dd0c5618a81b9037e2e5a804c955036624427f6c1b9037e23c27b7c5730aea15bc61d4315862a312a7a8c1cd04653d0e06380fc9d173f747f684151d1526c67a189b1181d3d0e0dc81bf17490c560d98bb883830eac18a40418dfa1eba019c0410066010458781bd174101060e08040806706dc0194e6198960d1c624433787921b4c19b4e478a46391a56acacf0d562b52723c50f0a362e2a722ca8101622962721c2dd22a938f65928347164d38d616f811d021538c62fb914895c7017c0308ae29c1b402c0df81b914b12a467068a909c5b15cc2b88d628f3740e43cd838c9c53017407d4e25850a0a047a84e2385163dba710c5d90b9a1b0a6dfc1db1b7d387e54881b914e938761da83289c2f143c64f484b86221a8c666884a9c1b38345474e118c4e1a62707c59109b91d2632283a10e9138361538a8c9c13178c2ed86dc9c0f005400481309c07166409f81ac83f30f141d381f880cb019427c428d835a04d41464def86b6027a6c6cc67035e2cf26c1c58b21361c4a41ac6c71a823dda419c83510650bb61e282ec9a8336346c18d409b1b1ab46f741f383e617ec22f48359b1a20d2700ccef19ce0d0c67d4dff8016002406c4dfda1a61c826fdc36303c202241194df9873615ec8e54df5833606745d642ad82920ab26f9d01d215d234e251924c84bb439412e42ed86be234a12dc19b05da096c0d44df18d521c3a6e7c1131b9d37be3558d3e9bdb0a2c7a142fb87220bea39dc7b30ac61cea6f5d1e11bc537a625184b29bcf0d9492a4de5847a0e6439d4de3873a1c226f0c5372011377e1d7838c99b3077c13a4ad98c622b621bac6cf0a121bda146c37505ae33641464ddb8b1213326c1c6b11b05376631f82749baf0eec8e1465d83be197413a4dd58db644026e9c6571b3e1c42177cdd305de34d26e9c34b068a351a19bc2e5066d374616c82f885cf0b9c1c64dcf822e30e26e6c1dd011208e26d0c11b1b41372e17183388a2b0f9428a4dc98cda0a726e2c6330d3d2a4e1e48a929b87046c35882fa9a5f18cc29b843c97cb14245f242ef868e34ba12dc2f305de458412d42ed87320bb20fbc2d103ed36f6178825a8a2b01548488514855b0b8c1564db986b2027a176c76b0ee21da43cc82ec9b6f0a741be83d885db0dd4176825a9b6b081c14d4db385c60e326d8c5f703e136be2fb82749b5712342314da98236497a562c58102362b126d3c5cd0d89368e2fa86c49b43412c17d4d9f84ee09cc01e91769b3b00f401d830c9b370eb46ccc72707c5365e31982389b2b0024096403f862200fc187496d83c225b26c9c3ad0d7e162c38b4d73874a1c0a5bbcd2500720c3228fcb770a4a147c6b94b77971a14745bb47038582447a128c2510e0536462fb85f50625363609d81371985362e2948d87894e419242ac7c310a907ae0f583129aff2eec38f85a10c461b726bac623046d353e2d087249a4b0c3466681ee84c343941304d1b84020a7a689c3a5223d337628f8d7e86470c8c37b4cd983ea0cd2667c85b23a9333618685fd0621097e1d0825f21ca1c22664c3a123a9329e59490588497092c1c64ca5806e04b24c4c123131131c602f815298c30f1460dc72f23e12ece2c4845e96e71b3c2518509027e13825a2c2d106e12ca62fc85f50d292c86571915b0671291e3328a46963f155c26346f3829a1bca17fc38705fe09ca571c2dd06692b6e433870895b318b42f34ab9870e09c2558c05b04212a9e1cb870495271b6c3924a4d872a0e4c5ed4a478c9246324dec1270625268e1ab8dc6933319c4849498b8cb209d24c4c1e1062525ee09a818e92db048c18648cd83420b7c81048bd83ca048c18948b98f86219a42cc3471811212e36183108b9318cc2e4483f868e33ba314c83f0c51210e1db83b918ed210601d812c907b0d1c649483b870e0df41c58786906b2e4409f8b1a90672d8c6a78139192520ae17086a6904f0c3c18887e3807e07ba3d6c57d0b0230aa3cdc2df00491d8e2c48603098919be36c866e88870a743b182a08497110c222824a8f0f40e48ab838c8ecb0ee41da8c928e9b0edc3a6476380c208423b0c36d0eab076c11a474d876a34923a5c3cb20cd1cf6170838c8e1717442e686dc8ceb0eac33a41e783ce09d2376c43d227a10ca36fc05b041519d613982fd071919be36985e68ccf19b431982bd0d31198e337918c8c1f1e646a8460b858e076c0bc830c8c07159422f41e383c608e2300c7f50f35172616385c88bdb074c11c45c9812a171e0ed82388b8b) (ReplayFast.packedGroup 6 0xbe00880190712102404d815f01de03a40788005008a10442e982f5038a44847b08ec91d3a3c7c77e804f014213540d580ff034a012c01781451e761d9c0f7875b226d01160598005071210241f580190022385430285af008a026409e878f1d323dec8908ef7034a41fc49c404587d618dc7d680b31c2a18142d783890f123dec1168227043e3d6c79a8f450c0e075407480ef1d86011474c41d5800a0e2420480190022025c0c081870436148428e81d48f130fac30280b30d261e223c7c3eb01e21e261e88f5a8c6f18141f5869105ea17ae2f58f5a8c0b0fac204838901660014026868f1eb614342f5c3d11ef514362ed85d307f308c431a42f5871208c428640b381660fe4002838900220064204809907ee143417a8f868a1b10241c48019224200440e28099000a176c2e983eb21f6452424e84cb09fa14321fcc00507120fe411883f687f300141c48f8707a23d9c11783f787ee10447e943f787d63eca17ac0b3071203c4154c3d11ecd0a2e43a81b110f508961f790308437144c00241d587d628bc58f8a36816b02d42088f80816b0fac7bd40b387d643d2026c3eb009a3eb420b8fa8809b10442058fb6800b0e241f5800507f20134824822f04463d7c7a490f51f6a412433d86851f8e3f1423686370fc901367e6868d1f8638e443483f9000a0e243028ec71f8a02cc0268f4904363d7c1fb83f9000a0e243028e391d8e21a47e285eb044a3ce4059804d1e92087c7bf83eb0e66174c2f1878903aa0bac17a8fc91f9a1b142d7821f24aa3692026c005016a3d7c1409127009902d634182c7057a3f1c145899a81670fe41c480051c723b1c4348fc5044a3ce4204801104aa02cc7af80b50d060af47a48fc708ea0aa2112c605044a085c7af8f49009a1e3c1fbc84507ee3f1c3408fcc9c73007c00c838901d203623f2c6090fc921a63458fcc8ebb3acc71c41d784a6075c8d24045809a404c8d240058812176c2e98635000a004400c8409071202641fc80451f850fe61f58faa800b0fac7d58011003210241c48099000a0fe4059d04901e23d7a002c4090bb6174c31a800480630fac4344005802200641c484090136057c04c85db07d6412409e80e91f86442c79c8ec70062028412991a50f0a1e2406e875d20e202cc7a48efb0422083c0bd831904f6001478e50499f6a10347e143f98812176c2e9863487130fac82483f9210e1a341c45087a10e104c20e8faca0930fe4824868d1cf60fac836ce77082239f281fc3f313d10dc61d2837087f30fe481f450d8a1a28dc2838a2ea0930fac1c4503f9cf60fac7da840f1f5526fe16a8dee909316148a245af87da0fbc2d785b50ad51f9602a8283109244121fcc3f907d639dc2058e788fa70b741d592568f27024421a479187d649ba36fcfbd0b6e3f62314c76f101612d230fc3a507bd17a646c848311b510ce2cf902a87f30fac20c84131f510aa614589be83db045c0898bc081a333945da811516450116302803907f20344204840d1f6a03bc07880e91d363d7c76380451e9210cc7bf83d1055241240f681ef1f8a173412b8ab11e1a332a219cec707e207143e98f1d1f9613f40d59112855300e402d809b1d8e3d7c1a083d105523c740d58c4b074e40fc6ab86de855341b43738fca808b028401c828120e2214c3c781ab0f563c7402281c51f8a3dfc59983d10551034631383f101a210cc14a43f9844a3d7c1138f7f042e3d241fc840d1f6a03a48b68ec687f3085c7a482251ebe089c7bf80d11f6a1e4c7e386e71f961c647e640d181a2024c14a40d181e23d7c0778e9b01d23b1c0688fc70142013c3028039052a024403d84990bd23d24140907110a61e3c3c881ab0f561f9478e804507f23f14268921702ae3c3442f45e99c32187c8b5820f0bd217ec13d8fc5008a1eac3144b1f894e2c7c90650cb8d7e432a895c1b103762c12889c4db18a9434e24389b095a7160c2dd49a5862a26924a2c58721a50f56251917907a91456520894514a9071e0e385148103020407e4a719c1a2a2456981b114e1217e019885f221f443c0da81af182d443e65081bb175944362768e52a1a70ea4869510b9d32104474d41d783ae0ac287bc491093a1a040628ea0a0bb105414a406b8c0e01aa70fc08f20b91e3670f8a9a87131e347d9438587120e1419a50f5a1ea3eca3c6cfcd08263a0a155c055050644143c682aaa1eb3f342058fc0a1df205c27350e787e6359a872c5650ab613126cac0151b29436e16581c0a1a71cdc38950cf8b0216a48299016a1970b741ab9202a1932144553509187e6137280fce0d2122407c1f1c3a90e6a0f8a860c3cb0e3d42f630b83fea1771954393870ea08347d4359904096e716645b94e03877a380a156c35d055926261b189888cc7091c33147ad8ae61eb21c5c38b000218fc1bf82769e8300b479b4af787422bda22cc57708b13b5602f90da84c70f1c13142e783420b9a759ceb311ea06f445a4eb3836606dc4574e259c4a2c140de8b969d5b2c340de8b9e9c4b06cc0db8aea9c47388c7568ed505063aca711ce251c463d0285cc3a10e0924fe2d1893ea16f0de419c50ab92b62f3a804cfed201128ae0098009018d14362868519145542a628d8ba8895f0474257493f99b625640df88f4925b24b4355893ea14b004c00480c08493092431e5099a10e)) (q (ReplayFast.packedGroup 6 0x433406343ed805e0e2439c809f02aa028407e818d11b206bc4b1421b82aa225c011c02f071203fc39c802305964332011c02f0712008c1fc858307da03fc2f085d30022007c063865f0436174c2f186c31152221444e80b10c8a1aac753421b805e0e2439c80a10bb6174c16a80fd013e086c34f43f9805e1f241c4421b88620fe2011c02302ab00bc1c480a10022007c24e85b10b561a0c06184328047249c1f6802f071203fc39c80a107d6008c00c84d50a6a149c299893312360fcc240821b02aa3c8a26ac5d30bc61b0c4968fd887db00bc1c480ff06160ea433c911e81ff0fb444983ed13c600bc1c4849d005e0e2433687c90b0625644f78d39140227a44db80a10ba600642f1801f019a03fc06f8539052a1b0c24086ab1da110ce00c800320550fb614583ed0866118614a8967090224840d88962886700bc1c480a10a7207da1f6c02f07121cb4336849d0022007c69c83ed0cf20b4c16680c708663a8c4c388f9016225e2219c987132e19144bc43ed87da10267cb83d11ed90fb60fb80a10032007c0c680df01f508b61d284d4844f00bc1c44225800210ca0fbc0ff044e23d20eac4151cf105161f9847681b30f2c303402f805e0f3449f402f83ee0f1439780d905aa075424d84950032004400f809f2422031c75989bf028a19b406f80f3031a00ba0fbc1f712b1075649f80d91d661cbc16a8019003e26fc0a2809f0cda037c07d818d000a07520fbc5a319b507be2d481d7a3be20ba0a2c72f078a099c38f85a11c11036606c8893078a051445481f710fd051644d859310fe15cc168911506be0d94445886f0fbe148c8fc40d983ae07bc0a2889307c622a439782eb0ba60fac00c85e3003e1b1406c86ad1fd63b84237889a828b051449f872f137e3aca0a2c1d703de08b40a28927090a246c20488f8828b1cbc0a282eb0ba6178c1128a270d8a1ab47ec4225890a1cbc0a282eb08fe174c2f186c5037a08940ea88cb11aa0d14356840906d63e9a0eac1d50529089650881d511dd07be0f7822507da275c48681bd0bd10fb611285a31b4a1cbc16a89bf1e1a23140de8906844b07bc449888b078a1cbc1d2888d06a60f720f7c22508c207ba112c1d708fe174c01183ed0bc6196459584631766117c8b9855d11260f1439783a705960f6c361888b06c22104165867504ca436a0f7c915078a1cbc0f7822510e9118618c81d708fe00441f6801f037a08b41e285e901821184231855704ce19e4437903b111517a61e2847f05aa17a424289c72076236a2f4c72f078a3acc0ea91f11385075616a872f0032007c0ea809101f614c470480cf01bd08b64f4848513c2224c204898483af11fc2d181d7078a1cbc2f48a15090a280c44b875b045917a623f81d70e5e0f1424384831136281c493875b037a17a23adc2d50022007c04892111e85075e0eb89e287131d6c1c489fa8ebb162409384cc8eb70f346d247338af618de35890288c230ebc8fd43ef8c4e1bea0a2c4950b1a05121c4c3ef07121d721f7c3ef2229181e33682a08c0b037c70f43d986c20e941e282d507b116be39a90a28a1b0e9465544d586a6458a204c49b0f210fde35582f487df0b444c9438986ca264a17ac39724950aae1ce902f23e90726048819682f305e40e4422f890611ca116ca1d124206f446c422781fe25640dd88b4844b0b541ef421f875e195c388421b915e24cc09c88f483df0e9448341d7890627a20eac3eb038b126c3c9414587da34c209ec49721b103fe07f88d1035e245207fc1b5036222ba05ac5870865028639680a10b8102ce3988b788143125c017404d85b22b12018c59d09f100be14a8005809a00bc01880050d220bd47cc4005800a00c402683eb0e6616bc1fb404d800a0134290852511d10136002804d082200c41c484090bb6174c05080e901de023c31a8ec91d3a14844b881ab1e3e05ec49c81a51df9028600285211149012e2d084f8805f00bc002804b009a00bc050802f009a02cc0028031071210241f5801900220fbc27c849d012e05ec112851d13dd02ce2ce80a1a07e27d2026c031009a0fac3468fb2809b00bc01883eb0e66013405089fb0b5e3eca050c521000901361f58011081200641c48005005e00c439980a1012e02647d68365009902861f58fad0812176c2e98019002203c407480ef1eb63b0c74c80a1013602cc79a81f122d63d14140898512fa0d847fe40b387d63d6c2ed8019234a094c4c2878512f203741d390711aae08447a240a187d603bc74c80f11eb63eb405081d71e6902861f58fad044e013637880b4809714844fd4031800a013420485db0ba618d41f580311f5200bc0028389046208bc02585a711263e64452404b8712023c1f58031071208c47bd822f1f5200bc00285a702ee23a47cc88d080630fac01890f4808b0b5404f40318812176c2e98635000a102c3428fb90cf63eec1c4868f1eba00bc115822300623d1c12a82aa805f02cc0028045081600bc0268409071214347be868f07a23d72017c005008a104405983eb005e028439985af03aa02d4349804a81431a34059402f800a011420880b3071203c4017868d00970f447b0402f80320e2407880ef000603a40028045082202cc017808f00960bd410f8f611d923a747a585af0142184442981b5037223a2017c0b3000a00bc025c68d0169) (ReplayFast.packedGroup 6 0xf5c4bb823106ca1a7c178849d110105660078021030e04aa0a9c15304b2095c79941539d2a095474b404780021cbc868809f074a011c47785d50bca072c36289771eee095479f40478baa003c01085e50396011c86286c502a6241c47c81591dd60954777415982b209540b58e5e82b305ac735415383963ddc79f8f0b04aa23d2016c8d90d5a2342000c0012072056439783a5071e00b4023897f008e23dc474809f06b6011c1a089951302160416c870910b621843dd87b51b5226344a081b3113a26448dd898e805b027c1d285d5001e00842f2812b0d8a00b4481892d11ee0d6448488ab002e00840a988f1026e39740b58ee6805b0e940168021001e04ac04f8341071e07340e584f3046a0d6412781a711d623e446385810e120b6442d88610f761ed46d488dd2376238444e88b0834f07340e78017003a06bc0d386870ce60a7406f80fb10ed069e08985d50bca1b140d38f0889e741bc45b402d839a072c0168235132207340e5823510d500b604f8341074a0e3c2ea81cd0bca189c362888906b2229c3d488bb005a06f449d89090ae61c2429188611eae1d0c823402d839a072c7488f7720063cfc7ab802d09e619cc80348a793962394453893514762764089858105b237aa3d4c7a9120522ee47c81bd12592226435899085e322ec47d4159800240e41d2838f222a0f5c0ac888905e122ee4d781bd117522261a085d50bca1b146878187031a37bc47b89951302160416c86ad0e1221843da8da909962632435c8b7037a23da3d4c1bd11810bc61d2897e82b3000481c83a5222a0f5c3d48341001e00840478359218a0564481824f918206bc4a741598baa1794362800120720e3c1788159049e072c79f42f191f626cc47a899f0b020b643568dea82b30564127c8f9125a069e0d786ad12e505662ea85e50d8a000481c838f1ec617542f286c5039a003c0e7801d049e094c75480e1018e0a6c78582f102b222ac47588c7117e066c0d386fd07761f4456d41598bba005c01085e50226045c0b089091252162482f8159125e1b7462647a98baa003c01085e50396007406088711112220443e8365218a21ac36287a902263a4c77482531dd9011e0e681cb008d24b6356893a924f003c00b801d0182000a453c9cb0d5a28ea3d4c8a70d5a22220bbd0090f5224d20bac97f023623da0b9c1391dcd05be0b9816f02ea05dc726417382e639c40b68e4e82e705cc0b58ef282d305a4493816502d63b92493c1691c9e058472d416982de05d40b48e4a9243023c7a8491b922a126414a83f313ca06c44914915911e06c4438490d89161702483c99d0d5a26ca47cc8c10d5a23aa47ac99d1176044c47d48ef92fe23a6356899491b7074428548d9939e1ac451848d586f20cd2468c6ab1391232e32388cb0e46155c2b0871506fa18f2465c37907061c542ad863c918b19bc84748b58dae21fa457c08903ba08ca392c66d0e4922a635f900e914b185c89640c380260024061489d827e0d1436783bd2035226e16e83570621225e37e85790f5d224e22985510969223628e85770979222e15390ae90df17d482c43eb90de1c82138c6d70da2179a017c23f07d60adc14d9037005e09c2442c59f0e620f14390487f8b421c7243dc729075a1c4a43ac6ad0696432203fc6150d4a179a01dc08b00fe0092002c0a500760012437c61b0e2a18e41f0486980c61002429c585092616fa183c149029a07b2134c03d04d20c1c41248499c861b72002c00520211e6e002879a908b00146c14787800a1e1a41dc005107519be002866e908300148fb464b800a192a2e2c0050b891fc600290688fcb00148534793800a47a23c8c005210912c600284b08f1f00148634789800a42fa3b3c00521351526002854887c300141f045e7800a179a012c005004908a61148e308eb70b0c14f4683806a45f233ac4a3067315e4820420ba2b60ce41054607898e1b1a2f4c0051ea22b6202dc05b0446448a2f1c61904462ac200cc0191b1a2f6a230c03700b205ec04b4389894e149c26242df800a0f1c11f82dd204a23340d1838b1b3a00945718db485170e8c0588ca8844f0e1c1be830c83ef007c3f08bdb0362319a0f6c00501720b7a07fcee31c9a058472a40d1816a2c9c1a58b22816b0d341a78ce0814307b40684043960a2c9c0d88aea805f00142fd89f6805300140148002804f26c465a80431855007e00f81b303722f3a00fcb99037e317200cc019173206f45834019836606dc576401189023ef2002c0050516009c00280110032007c0178389093a1cb42cf8c7d08c2259c5dd80b501be3b4a002c005004f089c05081f6800b03fc4f0800503ee009c2978226804f03fc4fa822701fe2784002850303ee14d4013891513de28042bd84a30bc3474c2edc6ab2165174e40587f0814314e405043eb847e0adc15040b580220fac7f184751fe9009e0088027016916c62cf871c83ef03fc0fb45ab87921c8a26ac5a1241910ce1d181a8844b0f0411243f99d6e37b47b942b587860ad482143eda00a3d541418f7485730e9c15c43538e56425a112c3532315086e3ef850f23f105561e2871e81ff089c008845a8047103420d8e76802300bc1c4801109221614424863f0cf20892008c0ff02aa008c00882d1130d004607f81550046248401783890e72004400f821b07da))) (q (q (ReplayFast.packedGroup 6 0x233c47686fd028e15e49264547833a151c2bd88ac8a8f0f9c1f4889711da161c40484b30d521ac443d88c2897312e42a384bc91130b1c0ef8631047122067e98415882a3eca42bc3e707d21eba422c3c718392106315843c8fe30d1c1a4834516991f9603188568f7f434c14a4793856606621c5c245014d085e1e582b7208500be10b838a80030004017429b80020a6a193c001064d0f5e00083d6800b000400247918002231201dc00100750c1e000830684e3000413842df80020b7a0f6c00103d91d9e00088448cdf0004337464b800221022f3c0010c95171600085c48bcb00043f8454980021f92258c0010f250f86000879087130004258427380021d9a0f7c0010a91073e00083e0839b00042f34025800200920e5ca6903622a020d3c1270a6e05de007856520c905d624b85c0805b15cc2908593090a07ba010c2a70555005e24780fc800300b43df8017004209cc000817502ee1efc1398001111e24841ae89d306c6270416c808f0682161c24e80fb19da032c4f8877b12a905d63df8273000205d2010c021034e073a010c017005a1efc0e685e50396069c48889fd12aa05dc4408175111208cc11a836313a60d046d1849d138203ec16c80cb0ef627c40108ac513d5069e3df8388802f0f340d38016911300b43df88a8834f069c1e68888915307340e58881228e05d2453c5830a7d0e268fe8000805b00b41c448a18b0e1274874402d805a1efc90080008f7f1efc16982d5071122266788176802f005c0bb48818712023c0ba487d8b06125c29985b890ef15cc8fc91f490e30eac721486b87960bc241dc34b05e91efe43e82d1122a21da0d3c1a710e118e634e86390d3d1ea605480f28ebf15f422085548e6715cc35688510fbd1c962fa85f30e1d0e2e01c917e85370684258838a8087010c14d8b972256312a14dc1af036a2ee2017c3c7047e0a6c10383af005e12c40d08db2805f0ebc1e3823f0716423401745dd8b421772007c589001d1c6e29588a8851715fc14546c382361cca2eec1511ba90a0616682808183160c06041d18e4e232a03fc1d100fd17561e5872480b710c402d45bb875a432a279c5f521bd134e1c1883a884f109c89d425b873e096a22fc6fd15ed10be1e58d7e83cb048c0f24407874636a21f5c36312d90f5e2d082710e410c9e1d483c50e560fac1a9429985c6052486e4273875e09ca140c0bf1315073e14c8915002e2552023c2a5008e3b7c1408f5282eb0c9c0e781748713260c47b81b112810c9e3af8910861b0d0c16c82fa84e7195c13942f18b3e1c8a14cc877114206e444742598302063427d425587560c32010c58307110076297921e802f008412a81b1002e007404b81a701be127470f894084ab00840e7c1bb036222c20d3c1b110ed05f62cf8186804300840bac8ab036a23c204bc59f1d5500860ba8909076a24ec1e6834702fa008449485790d560bd415288f71242069a010c021094e14ac2ea85e511e2025c36281b9126a160c2624097804214ac0938fed04aa24d2010c17d02ea24241a385dd002e00842f2892f0dba1b3c0ae809711e105f649d817512120d1c0be892f0d9e093c49483cd039e402449a424f8af21aac28490c8839f05d4484892f0d9e17742f286dd079a175400b80210a6a0574478813f039e049c3628903125a3cba0e7c909125e1b3c00b8021027e24540ae8f290322144c048891682fb24ec127818502fa3fb449a81cf0af2095449441cf92760e5c0ba8909076a0d1c127813511e23fb449a819d02fa061437e81cd039e095449481470d56096442d82f512061ddc3dd82a505b21da4193827d11fe0f2c491829b0b36307a12ac583094e131a127c24f126a06e4478424f927617542f2852f04aa15e42be824f1252247436281271b0d0956297825504b30d8c47b425582ea24241a3893b079a240c1b3892d05b21efc0868191011e069e48a88f082eb069c0ba424f8ada15e41c4892882eb05d446d892e82eb23c40ba81a786ba23da0c3c72d053105d60ba81b9126905d626883b912760f342ee85d5002e17940c386c512060d2c4968fa7122a05d449485830a6a3e6c2038f8d09a6246c7d2871b0b7505d61a58579094614241559041054a24840ba4187927617542f281cb030e24a436185790946051c355850906262184086895e830f0f3429a921f1229056629685c082a7163485d40c18b3a149c2dc4097827e3c52023c66107f20a141418eae80030f14000400f891a117a001c4990d95000600781cf002e074400e800107520e3400183e3018d00b647b894103662642000c5d50bca00040239115030e069c1d283d704aa1b142ee85d5001e072c00e802d02a6030406380ef049e08c431a8431121a2222016c1590c7e003c00b88f9005a096432282f10d3e10bc04b8495093a286c0de891c885f10bc26542f18bba175411886350862132a12cc93b035e25ca12ac047222a069c1d2815907ae061c00085d50bca06341b286c504aa132c01642558baa1794362863f0bba003c0e5801d02a6030407780910c6a1a7a127c63f0d3d069e02380010c7e003c0e7801703a200741c6855d0ad2000c49380c701de117a0c3d115030e0d844a34187a22a011c00085d5039a003c0e780170bca07440c3838d0006249c36280e1053648944838e051bee0a046dd41878c7e) (ReplayFast.packedGroup 6 0x6741f483e70dfa1f2c43281b70fbe061c4564327808224dc2b68573064e24f22a2c3e507ce0f6e2c98478830b06144794187983624120c2c50712260f140ce83db008224dc2c8818707d20f9c0c28135027e242c1ad8467127a1bf43f587cd0d9a216c8c587df12090616283891307b6010449b8591030e137c37e893d0e56119c72081851bb9141e0208937096b06e447943db91e60f6c4898041037224da1edc041126e061c1f483e5096a0f6c70744b5808224dc2b9893d0752061c40e87c3078a1cac8f8805311e6241444e890a87b7010449b8573127a0ea42b686cd0d9e242c1e2872b02aa0d6c38a867907b512662cb8a22830f061c456448b8b160c9a1b9c041126d061e4798041036e24da020c187096a24c424c845b0cc2151402088850d9a0dcc25a8924808312d4020848b0bc2141c48c45e1896a061c49844b58bc212d40c38a210b3625aa2f0c4b5030e12640f78a3908b619840cd854500820fa41f283e7112e1fe423b8a20896b17844068599008215ec0cd849907d20f940f788850d9a13743f588150dfa202445888ed096a338c08d89d0901b142402045e18916257402085450932141c4064545893211fc2a2856d0285151624c8731030e122c2a28a0b08fe1704281849903de221450786cd0dfa24640cd888f0fd5151623f8499028616142a2858708fe170428184990bc2206c2cb8481143e221437e86cd0fd5206e2c28a130b0e12640208925144a22641e291fd05aa0f7c4d583a50eea27122f0c1871432120451045458336247c24088da893312644f3849912ae15144ff8d3908fe1ca4020818713e6122c4ef85070bc203344da83cb10d61e5433086cd06e517860c3849913e6255c2cc854513fe34e423f87290082122c4ef850707d20f941f384790ace1fec4ea904f1196056a2a2c4990a8a06744ab45458932255c0208187093227cc24589df0a0e16642a24041893201044f6858320462242020c5e10b06061c1f483e507ce167c22d81ef110a1cc433086cd0b7e16f423f85030a6a206c0ce886d10ae166c1b98477126228e43fc8581008121b60ce88e3115a23b42cc85810dfa1faa42bc7310b06167c2df85bd0a06206c0f78187144a1bf451089250b0221ea40dc1871036127444f481b88fe203644286cd08b619844b2837387d20f941f3859708ee0dcc26e47eb87d20f9442b45e183de2214366892b1186066c51986fd091628240c38a2907d20f9428989690b32215a20fc6ab0515061e0c38527083e25a40c385270a5e21b446f441f883e061c29785030fd6203443685e112e920362f088ec8fd71fac406859d0b0e206c23f85be90db06bc20f480d883e061c297880d10da06bc43c480d8b3a1fac4298961083e061c2ce87eb10a614bc0d788d68fd71cc4441441f9156107c24589190902249220fc883030e149c281848b07ca0f9c455892b123221cc40d8577112a20343f587f3083e114c24e806d01520b5407e45d388a6174c25a48ab9106167448f88730e72214a44ac8951279206e2bb8883030e140c1f483e70616251431f86a9103522561f488aa910712644ab81870a5e126446781af1225061e2ce818711c21cc490485c1112a21cc8fe9097110602c487b48e18932487c44848dd8b0e1cdc2de48db833624920c3c59d030d137e1f483e509bd223e2cb8a04898f179426344998932487c44745cf8e5a0ffc8f385ce911f223c43c48d98c4243ca463c587245d223e0d88872893312642cf888f114206c443c488f8b3e126445088728933140c24c8535118e24ac447893c918f126429a8503118e06c44ba48c78362223c4b444998932122c29f8583118e408c43648cb8d9a1372463c48b093214fc2c181bb204621ca42bc857234d173e33485b08893173c22448c18e5a329c2d844998a4e14bc2ce85030932237c0dd892a89332304450888f093123064658872903711442e984b28d97206c3ed449991b224f2245c48b243e14b424584990b3e1b2c69c88c1243e140c29c88db118e24f246dc8d9111e06ec46f48d9837623b2468c52d243d232e0dd886c8917122c43c48c985ba0d5c28548c7926224ac284888e918716042bd8a3289bf215c40a84de9183230c0cd88c1091621e424c88c712ea167c39886cb0b8205644b4850312d615142cb8964918f07bc46048c5a1661c22461c48b11e5230624589568ec71aa4383863f0ec517862c083e90bc1000615b800090f706741f483e70b32145c3d7881510f5122e245813c917f1f3466748bb8db613f245bc4450bc91f3e72b87ce911f0fa435585790a8f42cc0a3448b8a0614b429985390916151a2a2c579111d122e28183e90a8a20240da848b116e07bc489857b022a12d245bc48b0a6606d40f789ec915310c407d448b8a5a14cc2a28809115216640da88b10ada22dc51989ed0afa122c50b48b78ada06741f483e7112e15dc4ff8a1f0917122c0a148b18b32067442b86fd035e24f2454c8a9145122ae3558579096522a645888a88a8b14cc2968503102a22ac2a2887b145222c62bd8930915714cc29688ab0b36166451048ab902a140c0ce887b1452223c51c81ef036a27ca454c50307d212d408a8930911f0fa41f386fd0d56474440f487b87d20f9409c84de8a8f06741f483e507ce238c46f85990a8e205426e8b730d9a23240ad88850e52)) (q (ReplayFast.packedGroup 6 0xcc1678033036e06f45d7852311f747f45d3822f173123e62b888210fea4972459caf103662c2a1bfc64501620dfa1d4cae9163a2c2c3ba8b16864314842d442cf875232aa148c321052107e639781f883cf194c0f341eb859e36e2094c6c1025207aa326c2cf201907a61c4864d04ee09d4121878f03d2073227bc8b309ed1bae3758a5e8e57148c290851b16e90dde39581f886430c841bb475f8dfa1d7a46dc2d111b5239e39788e691cb120c47248998e4e22621e7c3ab079d1e4e11f879291ef0d7c363445f8696117a050c15f01410b7e1d582de90571c9c0e883ad11ea0f842ac87110c9e1524138882a91eb0eb41f087128ecf22642ec876691e70fbc34b46938d263d7a478c5930b2a326a35ec3ad0d7a1c42445c393111523be1a38187872e061a476c14720a61d02475c3892059111e1698f6c8493111c12448db812a18cc46d48e9865a3fe2173c2e70bcd239e33288e087f319940e64047808e0fe2472c5932409238e31881cc91c30f141eb48df8e2a1c442c586c891b70d9411b48d78d623302467c86f025a070245dc1511175232e2f98dae9187155c88348b78b422a4a113c227205918f6872863c9167084c27c4429885210ac8444607a20646e419d44c98c0e1322458c3a7223d20e60ef823480cb168441c906100c922b68c884f69157018402b8236820b068408248a38ae615c45c1489f8a56483244cc1d104e20734334887e912b32bc6f14891883a39e238dc58b0e35223e2d08d428c0715643014883824e362a440c2430399182e1d5860a90f7129c27b806721fd21e62c98441090611e2439c6db067521b62d085d488ef168423b486b8ae615d460c483b8aea15bc609481f89f613dc0a79138800f001c5368a5102262b022e4c3630b911fc641d87f1103d215e340909c90771fc441d477383b60b1c3b9483b869e0d2c5a5481f96ba0d34696481ba1c634dc3558d3286930d2467547ed8ab245d2353c63d039907567db81d51f5112b64408e82856712b4353407d86c60acc0ed807d0fd91d8e0a78762901b053c27c805d03211fae1718dde8f97146c64e47c38e82326a3b1c14b004900ee298802500762b223a0c5930906493a064c5950906493c41787ef01911cf62c9848310ed0ce62a683388dc346e487f46bb8cde033a0bbce4719ba2e42007cdab001e05dc85288b68cb71e5c1c883b7047a36f46f2464d8cb619340e6463b86ca3e622e5c36524c5169e2f386968b4b14d45bc45558a6a2b4a2a2c3ab1135022631882bd0112482a273c72f1a85010602085ca89bf01043a044bb87720edc63a44998c661a72245c73d10910fa63b1870487cf1ab441d43e5950e0f9c1f282d115310f9e56881b114dd0f961f28ad114de06c454343e587ca1cc404f83e706ca2a621f3ca6f14a606bc54343e594de2b940d98a8687bb0d9488a437fa36e05c215fc6ab1fb10616393861080a71684253858b0e1e1c5435d837906fe0f5c31d87228083061402081b30f860f740c28041036606fc4ab83c5037a22cc2ba819b07d20f9c2aa87cb10ca014c4ba903318362542029c3dd030a01040d981bf12ae0f1443c81bd1166066c39583a923e20afc1ef805312a22534164895307360b644a483bb047a1f421eec185008206cc0df895710f206f445986fd12ea1cac8e2894286a718bc34f42258b1609cc38740418082089451e8353145a137c4fc83a9078a1cac1ee83e511ce0d841ad89cd0932276a1f2c04109ce06121a9c041044a28f41a98a35030a288c2cb84df13f20ea439590a312de27341f289db00a606bc47343e587d20f94367813f20a222721b9c72721450d4e0208225147a1c9c020818506a6168439083c506e627e21a9c0410db6276c36b8225147a122c51683530e3219941388499139a0eb41f0864f0e2112660c2857b07360b6435883450236492425d4353808216841128a3d06a6126226fc18500820dca0e8c66503a1122e0208225147a1684245849993f206141b9c1b112dd0896020896f030a010411281b113f108960c285810dfa01041b98a35044a239c43d896e844b01041b98a35114616944ed849906b606142c086fd033601041f483e70f9a216c26f8135044a1b343f585030a2606540488a0c844b06142c08041044a1f7c4e644df830a16041f383e90dfa066c3e6885b0746151426f86e10e09169602086cf12de166409f8545830a160437e819b07d20f941f390ee86e701041b98a22897706141f4811b09750dce0c2804106e6239c273c1af12dd0dce0c283a30b021bf40cd804107d20f9c4b7859b0f9a216c8ea90170fbe28b435489cd0a56049c2654185830a0dca193c72f2139022604482ad00fa00920c2c3270b4a0612193c327124912d62539065086a049408f83fd004a07b4222909e864f06142d3859307d20f9425a89130e5e20343fc88150a8a0c9c330826702aa23cc2d086cd0356139c498480d896a244c397859307d20f9c479819d1c4e1eba3e1c59312c9178616982a28a0f19a445a422f8b2608ba23bc6db0ba90c9e1f283e70b2611da0c3c95b054e37ca0c2c1851262010449b83e907ca0f9c2d088f3033a16542838913078a0c9c0c3893d0e56122c390892b036e22b42f0881f101612cc8f886b11209178671984eb1c81061e0c289310b42141c4898327078a010449b88f30b2a) (ReplayFast.packedGroup 6 0x234a35ec1d10e4e23d487686d90d79234e393909d187a07441a5888b0faa1f643ce874321c2198484787910d9a1b643278be5044a30e21e7c52b032101f61b1807d023a0f3a467c0cb01e523064908234917f0e6c6e148af873637e43588da090e3269c19a47eb9ada1e4e6fc92290d851b4e1a18dd0896f0adc0fe82ad0f260d7425b4671872e15f4923455380ee009226ec1b1188112de06a80d3115e00920f4c30d209637e203ec2b7047e01f2000c3cb056e08fc1d7800101aa0a6c3f5908d03d208243388216861b046c1864455823a048c012430d8d620c3203ec07d11d5014e29584a700a5089e16281db06c6089a13cc52b04f1058e162836302c50bb608e802484bf34740588c16831719bc8ac414384be062c1368a4f05da160c22d91fd0da6050a176ca4f08aa1ce452891fd147e29143ba8a4905da290a22ac1ef14ad09b60c5825f04da127439c859d0b7e15b48dd82d5241214b4450809f0682140c14a845516262e0c5be8af923ca025c193911f0dfa21c43558b3516862d841d283bf047a2d4416c811b0aa511568fe849d0b3a228416a87392376027c22d8327223e239c1d2913f0d8e18c434f863f08aa137445f8b85167212dc5aa48bf8d56004446744dd95f62bf424088be88ab2e2459f8b03171e2d6c2408454896f02c42208481120511ae07d83a9896e03f2136c25f031607bc39c92090a060b5424e91fd04da2dfc5898b7b170616644429023223e067437e86cd15f215b42c183a516fa2d44363812f09461aac361811b100e3c0c3fe892d08d61372136c25f012e097c0c581ef05aa09b4811911f0b060e941d4426d83de12741368583028509b60ce88c10afa1bf439c92090a060b5422d911f0cc20e94136859911a62e1459c8b4716aa110432283bf019a1ab46f1885b0eee1fdc3e681ad09ae11f2469c19d0afa1bf425186ab119e110449688070965233e57d8b370eea2d4a460c2d517262cfc5819023223e160c1d28b8f16b61b0c91491cc8e6f161c39b85be917f1aac7de487187460e8457647a588f6435c91a470989020a5225bca2b235d09b659d8aff17161dd45ab418b84da062c5254291894622fa0c5c26d04be33c40c5849d21e22dac57a8b7107461bf40cd8b670e5a025c90f909d168214b45878b5d077e2d9435584b7059a2da422080cd0902166c7628f5d1f7a23043308b6f08f63d1c40087ff04fa1e043d28291035912de3558af516ce2cc4058846516d246dc3e8418b84da097c5b68cf1161e166457a8b7107461bf45b3857f0336127439680972046487c5a085590aba160c28183bf16d61aac25188d3059a2da422080cd031624b43c0880710b6380c0d684b70d861c245ae8135021a2d3431f864b02b621c416e810b0d3e02ec13288ce91a7408c2c18b6b0d561bf45b38af50afe066c5988b6908ca1104496885a84db09b46aa46d3923643da136c26d162606c457c426d84be1b4c24e872d012e234c021826d052a12047e0426d859a127449186330126244407d80b704da269c11a46d38da6097a307c6450c1e256a3ccc2d312211b4e3698cf1122a1e643968097213a24ac47789288f3333c448a857d012e408c90f892b0b061e62469c9bb15f51b4e3698b068f33234c29f864512b6218c3cc80431aa20b4c054891087530ea4583492f8c8a256c058860f8c1e218a496c597202924ae58481b115dd24a658681b115e5245658e81b116051f462bb84410902114a369c1b115d9097e52a8b1b10be1b4c8fe8b8110be0b5459e83a10dfa06746898b590d5a097c232886110ce1ed448a8b63077a0d1416c85630fa12456397809f06b22cba12fc3a10dfa0674356846510b6219c3dd825f16c60ef416c889d0fa22e4411e84e71691097e356825f047a2d24465c3c10e5e19b448a80ce84bf19142be825f01622c02369c85f05aa44245ca41458b2e1104240814488bf0ee40ce82d908bd07fe16180d505b607fc340829e8c97167c39682cd093a0f240ad87230c961b4c36c86650d3e232c0e649278f021d7a492c66f02b5248e24b8dc48c3b18741ff48d38dfa2cc45768b3716762ce40cd84410b2e234c0a346bb8e4e1aea0ccc2bb033124860e98dd0923f41f48798e288c3b21a430e47eb847e0f1c3f5491da132421c836461d8c3a440c14f491b947e02c45224819a476206248cc6cf0e6523d639381d111ea23fe2e689188a23144447f46bd8da619bc2a486bc923319a43c8422d85aa08b235dc1d10cda350c16186bb0aae193c3928696922b490c04f837d065e0a7247dc22f18211446019838f122a14440db81bd14b20b3c0db81bd11f62eba24cc49b093123368558c188f370adc1e588cd047e0eac06c8d4b01a60a6c1c4894b0f35122e30d848a922f0e1c1be8310827704ec36784e0922b06f40db8baa92270ed41dc8c8c80a7162c8eb805283c3078411c49118936024c07e490d857a19ac68d490b94b202c453b490981a60354012438f871e00ca483c727111d2416110869c871f0e3c273c5a109cd0e3e1c788ff91fe2c4c0d98af891ff06f40db8ba4871f29041c785238a462c240d98aee8a4706f40db8b9a871f00cc1678523006615c42d1832705aa47f488f8019071e0e9411e88ff163a2ba458a8b0b0162110424189038d5a1d2247fc19d03660efc5818af315e21bf416c921a8a47))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4112862d0d2d17b660b8d6101620b0c60b857f05b2014c6b68d650ef6227422080cb0f7a17b48f747678cde07a43a6858d19420bbc6948d470eae014c6b6475785b22d7c6b2474d8cde07a43278695892a195439381d11b3208941bc86690e3e185434a464f82be028c013458d831607a217cc0d323790a3e1bd88d484e70b8c08f923283d30b3c0f4426985b222ba0f4c74d04d20bbc39381e904e635a46948c171a8e223c16c82fb1ad909ce0f4826904e61c9c17781b1192631dc65f82d9111e0bec661427385de2eb43278be883d309a4177866f03d235a460b8d4705b222bc054825f051e35820f4c2730362324c65f81e9015202c4013828f8caa2b5a139c2a70eca08f40e887271bea0e641778c09175a0b64139828f187a009c17c858d0caa12546cc837907ae430c23187250cc21a7c3ab82d301c60d9c6d6426984d21d3669a871d97f218160d88c8484d309a430246b78a3a3562302c6bb17d234a40d88c7684d309ec337815f0e4e427435b8655092a054c6cc8463017209a413d89a50bc21812389cb290f211ade01380eb1ad2305c12f87ea8d6b33ec0518d028cdf0b3c42f465b985630cc2408c2283171c9c0e888ff0315191e1538cde8c4307b423145ed88fe120407d80931ab100ee05e80b90075163e67382d919dd159e0488537032d157e06582008a932cbc62b81af1789130e047901888fb144c8e74415811e0d740ca84c3031d0c3628b817685ff123c29b902685f71b0c40888be85f30334619425b8d7a3212120c2a30482115211dc0a301d606c411d42438b8e090c35b85e884772fe45f48bad05fe30e461980cd0d7a30241008507187908065b9810fa12a380a075c1430146043c39380eb0362077e308858b05d6087c8ce83af0cae0b346498cbf061a07a43db80a9101e09d413b86c30bfa0e0c1eb8cc281d7302416c86110b162fa4175821f233a155c2ac8657075e0bbc6198bad088203345af8c3d01d6198417582ef18122eb416c8be916be30f42cd80cd0722269460482d90d520b340478201017602dc3b181df03f60f5c2fa869f046a126c072906118463b6c20a8e4883bf074c0ef82f904e21ec428087f707e211f2100c27504ee077c1c183d6821f0bac0518657059a043c3938611043e162c8ce81b1197e42748768cc3023319bc3c985fd23b1043e17583af0cae1c9c308821f11be162c8ce86110b1630e410f8657059a42748768c3d0cde14242fa85fd0d3e09d424d80ef184614ec1ff90988147050c12d85490146043c08c41c7831e13bc0cb4119990a315c1d682c3011e0d8c39380cf0e1a18546ba410f836230241618bf9075a241c393866d019e1c3461e8c330c2a188c220869d0eb611fc24d80cb1846159c5d640a383ee196c4d0865b05d60bbc047858f0362191c058857f03360bac1778391058609ec393866d019e0f2c6498765197e32ec36682d9088217b40d48119021e080414e875b0d6a08ec1be80cb0f621c343dd87690146188470e81c71c65080665d84410e4e350c2af80cf0d9a324c33682ef03ea080411083290e1a0bec3e046b58e4e350c2ab83cb019e19b414e837d0e1a1c4c30a86a9118117b63938d430aae033c36683cb0cda1dac3b887bb0fe638740fa829d06fa1c3438a86150c7e1a7423f84568b1f023c058857f058606c43238391120e1c9c0678d43192632fc6618cbb0d9a163c35a810d03521dac3b787bb0f6a17b235ac197031e140c29b8135052a208c1f9904c8c8f473482586468bdb0e44393866d019e0f2c6498cbf0d9a0b642f691c11c39191e1868c928bdb162c38a87130c8e1aa435a8dd10bd217b2386c1d1019e350c2ab81ce8cb72eb417582ef0c9f2f141618c0905b2241c39381d1019e30f46a1877b0aae032c06c890d06fa073a2a4c6bb04b7096c0a1445388aa063a029c1d10e4e014a1a1c7272146141c1d681d10e2a1c442ab83e10e3a185431086970d2a03c424d8cad0a762472029c05311320f5c13886b520390bee2bf87470fea06a408682fb0d2a11fc22942fb8b161c34266428f98120d0c15381d10e4e09cc61e864f06f20a3c61c80530ecd0a3e11e8c09068609cc61e872703a20a9c3278379186603342cd844105b20bac35880eb0cc20a3c87084810f3e1e8c14a87b30efe024429882fb246e06b2075c5a103a21c9c38e88b50da209c42a48711165217d434b82d301d60d9c75c464f847a430c1eb8661186611042cd80cd051e438423f84810f460a543ff80910a6218bc23e83f1087509ce16c8b5f1865062e0e88727044a09cc327818b0a91096e4158c771056234c12d8c67107a141c39390a3075a222c3eb87d90f2e1d0c5d680b11aa218fc38886a9192632fc1ba8cc284b720ac642872711a620ac526874d18ce0a9c11e8bad0afe02c432d87d71116380412d82d31c15196e0cd82a70eda06a432d8e0b05a6315a415c8eb11a620ac477885903622f6a42cc5070e4e428c0d88c0910b230e461e888b0d962dca283c7270a0d23be0d88bf89057234c3a68a4d033a1c9c0d881f718120a9c11e834305b242bc3ea87691c160b4c4d245078a0e20aa469c8d318ee1af43938c67190a2eb46fa8a4d054e0d2c2bf80b1215e1f5c3b681a90cb6384c1ae8c5691a7234c475c1b117d1234e46982a703ed234e1dc86bd036207dc6198bf9019a) (q (ReplayFast.packedGroup 6 0xc8436787a28c9b06cc0dc83a11c1a304c3ff91d5045e216c4d887fd092a0f645b984af1829157e63083a487b323b43ac80d503da4594012403b8ad206e40d9803b06e6304a01dc569007606cc0dc855f07b21af45fe8201019a30422afc569007606cc0dc8e0d075a1af41618bfd0abe19ba01dc569036606e4175803b120e30520e3c455038d15a62338361074902ae32680ab0e350aee63491d318c9092e2b4824a83330aec1b182dd03fa0ab43798dfb004a034c12281988433086414e466f8cda1c9c33790c092531aac60249278d56304a490cc9d23a62e82108c4cf0422186421d491b8a36314a475c4cf11d6084238dc71b024e364c35f818f06260d0c5994915a0e618d2488c5a1038e175247dc531225a10da373c6e71fe11b0633685890b42424c36886d70962198c13886c120bd23d6385914891df2c4c58e895b160d23b612280d3088a02e4053407b891e01ec07d80fd01aa07b2475c62309f923561e1861e9183103c7f241e1810a078245fc6cd2089095e12b8a8c91230adc11f83ab12952206493876e874b0e940194817827e2c923f5c5730aea2c0a3e0c7c1036e06cc57f47c1963206f45d5475981f603e403b81ec8e0301dc0c744f78ca21a7a00fc01f18c213da2a9c0830aa50016002819489ef007c1d2c50d14810c8e58e81bd175d089e1d287c0803f007c01d81b9102d00ee00f8323193d007e01d81b9003d032683084f6803f00ec00f80c9036629942d1838f0e3638b460c852b024e1c040fb84a7095e16844068389044e0c52380c1b3181e3044280c95b10c61fcc32284832469079e2908c0c819300ec00f87eb0b461d640d98a711362304c28d8507183222440fb82cd18220eac35586fd0b4216540ce80cd0e821104416882f0f9a1ddc3fb885d09421dbc43c8701026a0fc431f80c90a0202a436b86d103ce220413b489191f626c201dc03b003e0e3c3f585a3112206fc45f84a70a56049c4d189b1173e0d1c0c388c103ed234e05280489183168c53884af0b4220341c48227134922fe0df8891136222665d488ed174d224628387c3837e2eba01dc01f19320e3c2838ca300761f0c2908c971bc2312a3e1cc9b090623c4093852b1742433c35484ca80772e8464c8c9d23a6219441087c2803f00ec0dc801f00760c8e0d98c14803f1fac01d81b9036630442838c191c1a168c42f81b9036623245fe88910cb2304c191801e9123129c09388838a564192191c3a1047a1bf41df819d0a364754355885b10c21ddc3b487430ede0c6c191403b8076216664f8817837e2eaa01dc5a30a0e205c0df885f175e215442c84a7024e14ac89486a900762a9a42cc1bf1752051c01dcba710ca20842d18e0d10be0c8401d829490ab15cc2ba8bae9057146c63248178a0e168c651885f1742205c25381270a56220c89482950d5214844788c9b090a433a40bcba10a0e328c64e91d310ca20842b98817052a0c8464d48178b46383442f803b862a12bc24a8d1906c600ea409c0f923fe03f2408c5750ade2ea23ffc51b18251fae1ec8c6b03662f7a3ecc72f137d005e04880168a47023c92043d98a461f641ec87ea8feb1cbc02247eb94f206cc52f47d98fb206e40d98be28fb331bc0df8b9a8f830d7c5a247b18bb2369a3d1c81308f90d4e24683528f3f208419047979822121460643218b261214190424f868e093a3c8c08501f91dfe24185a88ee7125470f424f8d9e093a32cc495017e1964231477181f603cc24a80c684c3160437e8399016209844ad885b10ca1da43a38b1088d30b641dd8de508d11dbe1df921884a30b641cc87d704a21ecc6e84767913a21541ba474d878e19b419b84d30539131e2c484c68d6b0c1c13981ec84c31914058826112b5094637e87d50fae1da442e82508c371cbc33690c10796011488f837d1a96444414e461189e6437c2fc869688230b54208458d8292372a208c41105a6339a26ec5790521104616982c319be0a9467d83b7000234341f3858117890dde1828e7a86870034004815c861b0ec41c64305860a22447db4305882e106473e42c99d1a3a2c2088e8484db002c4dc408789ba331a03dc08700f60092105c20b066909a630d81cc8257057c18640a3801204aa000c0a306ee443c000425b87060e1c1ae83348487128c40b8b728477064c0c780910a7507a60ca8305032105e616686570ee6023c1b1824302f104660a681490711000605183af1b32046400080a3059a195c1d78727043e18442ab858b1a8647f46508d471aca35a469480cd040235b428381df0152305c6a38d6905de09a469a41df84ea09dc2fe83831bf90466051826d00020ebc0758c170316074435e8657059a1c9c6b48d35043e184484e90ed023235b2075c2c91aad000605183af1b32000407581b101461c9c10f81d10cae077c64283e10cd20d0a075c0a3079a2eb46158727047618442ab8d428003028c1d78d99079a028c0138001079a08ec1e68cb501d6096a051c0a3075a3664167858d03d2351c65080a3075a1c9c28390a31ada35a410080cb1aca033469482c3019e19b4337c70d0c460a7a327c49b01f517b60c7808f16ed1636327885e83d31af4051c2cf03ee0b3c0f4858d0d2a34d4337815f014634ea2c6c2cf03d21a542c6874d194219bc0f482ef02be1d9c35a82c31a8e17b431f872703a2) (ReplayFast.packedGroup 6 0x94e1a582c3072616bc18a808f04a624fc0fe808906ba482c316874c84a7110424182d90c6e1f0c32286ad04a518de16c8727120e033c2228e170d9a159c41688310fee1eec3a1887911ca0ca437c86f707e61abc42645af86960f4c1f387db0f8620844838e170acd12d625a8e0c8ad3302c8fa8c04896b12542d181f7072606e401d81a101b2032c1cc834b096a2e6c1db82a7215e1f543eb879d10ba438493286610f86195425480e308c512d61a5849503720b0c3368937095221543e187df10ea1ab442e86cd105e213c2ea83210df6168414a8627088a0244367893f24160c52254c6550e4e1a6a223c495088e0c5217fc09105fd0e6625a893481b338342b485af0366304401d83990ad216bc0d980d917c612a44d885710b4607dc0d080cd0b76140460c45bb8366014c0c5844517fa11ce16c83450ef503662d781b30b2a168c0fb85690586036423e8c1903ce12a423945af8b4607dc01d81a10ad20e6425489b10b272e84058857511e224dc241844102e2014c4818ca282e3120c2228e170436159c3e1882f1062162c0c587270fde1d0c49f8171068a1b3c31f8df10ded15ae3cf88648ad315ac25483990076168c0fb81a1037206fc4d8839309c22e6c1db82a706960f9c1e987c30fb6014c4108e170ad115ae16184a90b4607dc0dc81bf08fa2e8c49b859301b21f0c29084728aa3140c70b837303cd12d62818e170a420a541b9c091091e12d20d1c1a306e50ff6048848f1b1610d41fe85e489c315d42b88ba4873313842a881b30ffe1544270856b03662f8c60984a9136220ec1cc4551895200ec0d085a303ee138449a85508ad712a401d81a10b4607dc27082c308fa0a542d781b3182614642b545af927214642a844e1837224d425489b1037224e440885a303ee0e4c0df803b09c10e661cc856718210e661df85a303ee08f40d98595033a00ec0d08399105a20bc3fb885d119a1c9c6088483088203346e0847b0ed224b433082d9088a22dc5fe456b836616542d181f7058611f423980d9183115464d89067174224e48e6876d105e15a206cc0d906fa19ba270c4e117360a9c2a88569926e159e2c9877e8aa3068441b87dd069642ba270c9b1007606841e582c30cda0a841be866f126e1cf43e1447d8122193a1edcba11bf224e20d0c3db18f606cc5f6410782620684083444590b206cc0dc8c1487b706e40df8b9c86e716242b58445098d003e29b800e85f7110448142f78b5244cc31b42538e92094c44a41a78a1e0d1448c411d868a349a055c5050ce901ee16c834505f500ee01d807b015604743f581b710a904762d185af10bd02ae2b78575102206dc57e407b8076407c01d857100f6419c81080ab136101ee01d807b034e318408e803a834f3dbc2b4883a81570d840938d930d7e16ec17b8313070202ac81d411d86e621aa03dc03b0aea15cc0dc8d9b175d00ee1d288510abe00ec17585a303ee01ec00f859108fa047435e87c3126e0e8411789b1034e0a5424285a9105e2174383863f07b6475449c43db86ae049c56b83070e021ad208ec03b0abe2144175807b003e11f449f81a7052a04743678937090a0fcc190882d0fee1ff4707855107b6032c254c773062904760d3803b0abe0bac03d801f08fa16442d181f713621efc23985a90f8620b41b98727023a24e471f8e4109461f342208936834f00ec2af885105d601ec00f847d0b4607dc048849b09c2366c3e185671272049c29b9065034e12a442084b08acf0e8438d44e18abe26c401d82eb00f6007c23e85a303ee138401d855f05d601ec00f89b10b220dcc3938939094624dc24184410e8238ec71b915e8a0f049c2b3447d89a2385a03dc07b0b46157c0fb8851007611f414a8521052a24dc24285930586141c42c861d07e63f747f384950e4e24aa283c9370b260b0c2578907127513863e1822f126d11f603d855f10a224f4488407b8b46157c0fb88510076140c03d88c910b2164423e84e10f8611cc16184950a760f640a4812089c323242dd853a88fb01ec1ab82dd0de6140c1e585a30abe07dc428803b012219b416186bb09360be407e89370f861154117818f060e26c203dc5030b46157c0fb8851007624dc2c9893f00f60a5424285a9105a20bc3fe885d052a24dc2c982c30a06168c08e87c3074247542398939092a0f64295812110b204d4367847c823b0dcc283853a80f700ec2af893f079624dc2c98851058619b417c85030b4607dc04885370a6224e442c893309461b3c6cd807b0f8604741d091d50d56216c3d187fd068225ec270493f991206fc5cf493390a2157c499893d86c60c5249dc7c308e612541ec49118586024424d8d53122124e65d481bf193924de5d381bf1935244616180910936065c48880fa926b42a40df87ca92670b0c048849b01f603f406a80d308a624c61a18a2b20ea031a495c4730f871f0c651491181a61152469c487150121462af8e0c8c9b23b403d403b836606dc0dc855f15ea157c01d85a303ee193418a428d8eee1e7414687688f47214485c464d836606e460c83a11c1a16541758363011e193400f850f0f46304c0938de1031e11cc24a877311a63462239c9b10f7e11ca3d1c50f0e371aac8ea84a32165193670682d3011e0d8c0d981b9183216540cc8c1117fa19340938de1031e244414a8135182a))) (q (q (ReplayFast.packedGroup 6 0xb45d783af0cae1c9c38a87110aae162c5d481df01521f421d4c00f23fa0e661cc8bb8802f1c9c00b439983722e5a16fc35705bd0dd660c81b9175d0dce35486b10e2e162c60941a38346131a1a9c02d126d0ce62948372815f15e4057413b8a2e04ea18ac2c10c350bde1e38bee85d338942a4416383b6058a15dc5710acd094e1c886d283af0d8c29141c98ca20d4a098c7270e19047616088ca81d71cac28f40c581762242055c3a701d501962eb88fe8083228c0a1401f85d6007a01dc15f0a21005e1d78dd2801f003c0628041002e02ac01d80910a6e0b5424d847d01fa07241b282f68077019414a800f007604c40d98bcb17aa00b45ee40c5857629da032c041001e019416782ba80cb003c0eb8a76802f003c03281b3007601040558a77002e317c62d8c63005a0f8c6344065808202ac007806517ba2e6401d8bcb0576005c5e8802d17a901961f18040801f01940d9800e802f123c16a847d002e0294174400f862a094c007857314d21404535400f84a60e842b983150156031429b8065008200ec007848d07d21944324885b0f761cbc47083e50a1e0474356889d1ffe298c1ad87130cf2027a129c253062b02ac06285370082024416a849b08fa03f405281c906ca0ba417bc61b03890ba6048853707fa10d4452843c818b01940d9829505ee031401d82e902390bde062825380820ce412940c580ca06cc020925b0189044624a87731a3202e41838870818b0a540eb80c5178e00b45df40c580762ed2032c0ab0082031429b83c50222236c31980950872418c25384e7064e0192088c11114e903160888041062a29fc06283e306e90316020811114fe1cbc2d180c51c8a234c24f8ea482230104055803b05aa075c08880910a6e126c23e80fd03920d6c1b28c4718b231240d3861b18aa0dcc0e241118082075c01d872f238a31646238295005a3142055c0ab022231940d98bd682230bdc08880ab05750bde0558111008206cc39791c517610aee0d98a5c822302ac01d8c5b105615bc0208b990736046c53b82d5022231a415d82f710ca11fc3a381a9015234646214111a2120102055c0ab02222a140d98a6c822300ec02080ab073204441d485310d8e146c561872f1ffd0ea61cc80ab07ca128c282856f0076047412986b324a50e6605580410673119c1b290b4862b00ec53d42f7867221da156c56f0b220bda088c111015600ec1568315036629ec1baca8b005a2a0a18ac03b14c229cc174c02d14d504460558111055b299c0d98a7e822302ac02083e30e6a00ec2d1811d022206cc5348487093e3f02088ca591c8a2a0408d811084a72a2c0d98a7283cf052c0a882e8823b29ec0d98a608157010416a80ab0a0604740f38091093611f407e81c906ca246c0d98bc083cf02ac2908294800b023c68c8e1f000a065a0e4c091000a07220e2c09109360ea423e411d8a3602ae02080ab0b420f1408e872f008a1c841a086cd0e6602ac2d08041078a1cbc39086cd008a0d0408e857300761e8c35582ad17e904760eb80410e5e471462c81b3178d038e08d811c8157010401d81d701c6071405581e7036632f20f3c1b31982069c3ec8c8e81573dbc0d987d90155071601d804103ae038c0e28c3b186e069c3ec8c04838b01040e2925b1785071601d804103ae038c0f387d9038a128c3588f6f216615a20f3c041175e069c3ec8b9e81c7079c1cf825301c60ab60d98c8084a706cc64140e38366321c07188610e86094c3ec8c7884a71aac1ba822f86821fd20f3cbfb173a2fd45fb83a123aa216c3fe872f16e626fc5f540ab823602ac662811d192102ae08d807b015632520ebc2cf0081071635883450ecd054e3588de8826300ec62d8c69005a318a088c571090e1464088882f0b52153c2a685d282231fbc404889281c7475464340af8d6647d485884bc808302bc020857504a600ec2d181f7034206cc4d880b1126e164c06cc3db0eda20bc3e58566815f094c478804101b200ec70681a10366125449b80e302221f0c1cc86ad219e121414a8091015d044607186951c19038e7068495008206cc01d81a104a624e407187c323ea21943a383db0152346418a40e3808206cc49c8e0d092a00ec0d080d90caa07443938d9902a60de423180a901c61e4c34f84450bea0f5a057c537086a10f41b988a48083010470640ad832a063c29b81308083094c0eb8c0f179e036406580411832233442d87f7182208bc43c850303ce0fc40e2404184a6075c6078ba1121e2f3c01d8bed01b2032c39385bb18261ffc60885710196120c2b3882d105e1fdc3f7880910f223943048661062a0b4c02084990529010622086b10fa222341fa8451096602bc056811109be190432184a50081075e24a825301b20ab40eb879701220c5468c86330172037c031843683af094c24a8bcf00762fb45dc8d19017a111c4358c1903ae12d2223c495007619540a987271fe6209483d8446855b094c608849500762fb416183d90cda12a44358c190fbe21944108321052a024418a82ad0c662ff40d3843d0a62111225acba10b2a493c2d485511825094e0df825284e7052413942539c1a06e425a8ba509c200ec5ce8b9901b2094c5cd83b7054e0d2c1f3888b0f861f6c41089370e82159c5d480531c2d094e06580d3126e094c1da893f0d7611dc3e18e17045d) (ReplayFast.packedGroup 6 0x3c1a58c57011e346408c8e1f06ba02dc28189a707de08da15fc109206606c4430880b0d861ab424e92210d8e319432c8cb1243e1cb465c85390e123fda084c00f057e2f6c0078391175a0b9c0848c39036e1964619844118550b9e0078bad0b3237d437e847f092a126c61987ad1856308c22087df0a260fcc42d88750eee1fdc3e684d9028a11e43b78661019610fc5f44109801e166432c87ad0fbe216c3dd889d02123022167c51310e9042600786590f5a1f7c42d87f7021214dc08c8bc48213003c6158c330882308c32d83f308f204245e242bfa4421b1c24e86ad057e15e425185090a8d0afe617872d18fa05d47fb8709184d0aee24985548573003c15a82b90c0a0ad415d82b8856f0b3415b42bb8e5a12742e085350d8e06c41378fd88573003c5fc8bfb0b3e1cb48e486c7057e2fd2057ccc5197a046c05741199a32046426142b7871203f215ac00f19e20002108c21105290ab679381ab1dad0a6e45b84271175092638c824904e109be1378c810d56321a137c6ad11ad09ae13588e9065a3e7c374900084d71aa4414832d1ff61bbc7d041f1916e1b6c33481f084a30d743c6422582a221ca10fc00f0d6e35a210dc5a10796175414e824704e108461bb83051f86106c7da41f1880613f20efc00f18ad074e0078cfa837f06fc68486ad19c906fe35586b119d106f6007883482eb14e40ba41b9876a06ca0dbc599033a1bf426e41b3873a0f4c17a854b04a1022633683cb057a07f41ae8845066e0a7436c82450112134a0d3c00f15cd06860078ce683170b1c2d34185801e33ba0bcc00f1535005e6b2800f801e168c0bc801710bd05e60078e0c82e3074c14040ad819a29aa00fd0331bae216a007c72f078a003c00b82d5003e1f0404f83df213a02b489f416386d6027a007ca4123fa003a098c19d1101036630c833a815b471416a8b4f071e239c24a863109ed02ae36490fa80830dec85b403ba38a0c52019c11b0c524732016c149225d007e00f802d036e06f400b85a310be157c5ce402d8b46005c00f802d10be0b54397809f037a06dc0d38ead06b22e5a016c0ad003e005c0db8322803f005c00f80330abe22ca00fc017003e00cc1f1872f005a0b5404f81a700760d6475681b315e500ee00b8e24805b2c0c0d98b1c803f005c00f838f0f81007e00b83a5015606cc01d80ad00821654578801f005902b61678032815702ac16a8032815700ec00b8033221247f45748b13160e23bc58e837f162900ce00b8032805b086c581401f95f2120c57d4017802e06cc007801f015a02ac00780ad005a03643cd8c7a805b003c00b80d9005a328c81988651042326c0988c9d0e82196464c4131803e14dc00780ad01b2326c00b802d194640cc43288210e8e218c3f988610f6a1ab41cd82b7012215d40988c89068a069c92c9215193e074c08681a50b42129c19c8191101a32640a58389090611046ec8456826309cc00f8537001e02b415b8091002e15d43268c9919360aec70b81510322043409281a912121ea206cc1bf002d00b600780ad056e00b400f40ad802e06cc00791fd003e02b40d08017037e003c2e48c4a805b126c01640ad8262003c8fe8163001e0b3400f849b05d6024432c847d01fa02a405d80b70092037c00a8063015a460c1b380170aea06fc22289b1126e177406c4163801e0b3400f849b0122005c32c80fd01521e4c2c884d10aea24e44d88171126d007e14a801f026306cc00b401f801e007c8fe879b0342003c8fe8353001e007c3cd813123fa1f0a098c3af0cae1c9c46f8130803f003c8fe800f0cb2005c0d981bf0a4215d400790d3030a007c2c885a9105e21740bc8ca31202405c31f86a902c6312a0bcc1791895061600b81b3037e062c644800f059a06841a282d903e206cc1d7865703a21c9c0c2821f11be08942ab893903be02a4457418b802e003c0dc86590342434c0c541b9863206cc2ba86bd126e15ac0dc418b836606fc290818b03e30d4c651418b836606fc393818b213a24e464f811b055906e600781bf03661f0c64490331242405c0d081270d521512084c0cb1c3d04160798275011e020c0f8402d875e195c0e88727030a1c4434d869f0aae17d4334863307c207346cf86a30b85005e00782cd005a126c04880fd017e168c00b91fd004d005e00782cd005a126c04880fd017602dc8fe8571015211f4084823f0f3619b406a8909042e084400b8375020a23c46088bed0906086c60a853108ee1d8c4754105820a06e2108c3cb047e09ac333826f05cd06e62b881b9001e005c1ba83211132140c13982108213003c166802d0936024407e80b723fa11f406f806323060e62082c48303722e9a055c2cd08fa035414d849b012203f405d8909047e0e9c055924307860ae415a866b0cf60e34082810911f6064215ac3c3047e0ad422184cf0c5610da190c1b9175e2e741a587df0d5a2184432874311f21bec31f8e10805b0a54016800f23fa168c32c8026805b003c1d491fd059a0c8460883730f3609ac5f6802d06ea0ebc09843738ae2148424388f10b5220c43a1882d0fee30445d08be3019a21e447283f30cc2007c60a8bed116e00b45fe8375068a0ebc32b872706e623ca190c3a9037215c400782cd174e0c8441787ef10ba0f5c5ce817906c6076c5d78899154e1aa44de43d785d6)) (q (ReplayFast.packedGroup 6 0x2e32202c00f1ad10ff60078d2087eb003c66143ef801e30f21f6c00f1ad9070e00781c287d7003c5d643e9801e32d21f0c00f19250f7e0078c8487b7003c65043d7801e2a221d8c00f1ae10ebe0078d608753003c68a43a7801e2d621d2c00f1a7d0e6e0078d348733003c5c84391801e2d8a1c7c00f16010e360078b9486ff003c68b4377801e319a1bac00f1a3d0dce0078b2e86a7003c685434b801e337a19fc00f19a90cde0078d0c865b003c5ed4323801e305a190c00f18550c560078bf8860b003c61c42e7801e341a170c00f17890b5e0078d02858b003c68042bf801e122215dc00f18650ae60078d4c856f003c68242b5801e2952159c00f17d10aae0078d288523003c5c3427d801e32ea0a2c00f198d000e0078c0900062ff413e8c0b10c2051c60285832046298a001c00f180609f460587fb10c230242cf873108b6198453191e510a62f3460084650522301c0a28bff000624a2148c00f18121cc48dd892884fb003c604859f1142298a130cac3000e3c2a125c6c7056509063298cd8840b167c2e088a70b7d07ce08c81b503762eba0d9c72d213903160058009018a037a08cc00f1ae207cc08c8d6f0a5e2dc465181af1831056e16287908233328c0d98d5b21ce359c007811916e204e42cc81f31ae21cb404b815b1a5620743c0876e82b7003c2818d7109ca1b34367815b1a9107ce007921f1ae1079636b8998838b171426982a08367306465181b31ade04640d78b708367003c4688d708233003c6b8849d0b3e408c90f8c7d0aaa15b429c8d631ad6128c0078d5b1ae2025c6958599033a13446b385cf0882033424083f31c561f3a088c1db075640b4120915c82130de48b440af80ba1012035c2c707560d8c6e681e507d618b417085e68043003c0088c1700d634746948ca1000235c437e819b1ada34d40108d4705de0aaa010c00f002235941e48d29182e01ac68e823d000232841df8d710dfa34d41cd819b00421b64819885b0eee1da43b782d7026a0cfc10281d28043003c0088c170042358400784951a6a35b40578d690f2602a468c8cfa815f003c2088cfb092a09cc3ac83c9011e0d740888d19070e0b9435a8a470bd222aa010c00f0022305c0358d1d194234a40008d71082234d422587751ad20714010406b801e34a46508d351ada01ac6a382ef0ead01ae0078d6d1aca34d40008d710d5a16642c086fd03361044819885b0eee1dbc32c8d61088201ac3e685d90b9a19a436c84d709b21b141f690631fd101ae0078d65000235c42c086fd033635b469a844100d635a4361892d100d01ae00780210a6e126c08c8cfa8043003c69a8d6d000235c43568d65088203342cc8d5907fe0fcc240847910021e043b7813503a610547d74011801e008408480210022167c45080af0366025c25d806b036233120d9c1b1190502be2cf8bf7187e2eac1dc80af054e025c5f3406b83360d2c1c986fd0d5a160481983e710b6218443281b1054a0a9c3da874718ea31542b1849d1a3209843b480a919660b646fc83d9192209cc65e40218022050400780011bea0a4401081b304fa1604819885b10c206c43da874300d506ce0078765069637d41c98c41175a302437e86ad113a0b640d9873b0f790086148802103e6003c0d8808918ad07ce007808917890086007834b000200840f9824b001e37d46208bad18122fa437e82ab8d9e04fc2344021801e210c125800f0696310461c802117d107ce00783c9108637d41268001076207cc125c27d001e210c2c083e703620a9c63b41f3801e09cc1a58001072609346208be90dfa061c153823d111630ac21187d5092a162431f87690c420b5c004824b03e617845e24291801e1c720a0c01102820a442cf849d012e1cb490f902318fa22842aa85030ada0aac0d88cb71982128c01942ab86961f7c43a88670d9a1b3c0d887dd02b6222c636429182820a442cf849d0e5a487c81188a10aaa05d4281856d175e30ec61281530b32128c40387bb0ffa2274605815b0d9a424461a429182820d2c04b872d243e408c281856d0fbe21d443386cd0d9e1f740ad888b17c10a1603191508283167c0a08285114206c4643428591422fea0a0c1410362025c63e8c6b125e31fa0a0c6ff0dfa167c1c98b9d093a025c396902318fa06742cc855517be15b45f886c717ea0a4430786ab089a3fda057c34b07ce0aac2be8c37057630a2043cbd7049e2f32008c2b9056a021c00780af1b0a348c24e859f0e5a15540ba86591afa1b1c6c08d771af21ac400840af801e02bc084cc3d0362330a057c6ad021206c424e859f243e155428180ae8213487c3968c7d093a14d429c8c290d8e308461884811fed021e00782b502120504043427d8362331a0a0c10905720ad40a0849d0b3e155413e81b118d109f613e879300f602a40d8864b192909f60d88cc0828312742cf921f2046155429c905b186a1b1c61d8c250b9e1ac41f984811fc1042615c82b502120afc00790330362218440586c30e861ed442d87f70b02066c6338cbf00d6003c20886ad0cb232d415b847f093632ec656859708820fcc0a2847918ae02244218c77050a0f9a035c00f0f761ab437e834b07221d9464983e70d9e0b6492c88750dea208c3b483290bde144c0a0827d00d50ade1e4827305ce19b411f8d4b05f2009404182b685cf) (ReplayFast.packedGroup 6 0x1604182448f891e0cfa14cc1b1053104b613684110259139687f84a71159068e253887b0345138e53681b1159d133656681b114d512de2fb87e2895b167427e42078ec20da20cbc20714fa06bc532416f832e05bc0a144a5a446000221dc00d002a026a21bc6250c32008a208c01b002a037a1f9c18f02861fc407f43d7895613321e3c3cd03ed0e961f9829486670f1c6db432f867e0b5c145833685f73bd40b58e7285ef1b1c05081bf1de90b7e1b5812f0d8e121428782091de903ae07585430d8e04bc24282091e0d07560ea8e3c804710dc01182948593247414a42c58dfe069a150c4e50a9a138a14cc2a105320dda150c3db07ae00040a2844510be0fac150892f07d10a860ef8363011e00040a28581072e12541698773000a03f405280490a5602a40c78415021a322c0a3429987ae0f6c42f81df059a075c0ed8363011e1464035823909121a347c342978a4a0a52039c1570a8201cc795424798fa050a122c90b15010826104838f074e046c2084209894a0e9418a4207836a06ec52c4129859210ec14a403f8dfa110492684648053047424a847f048a00fc1e382c305321a0417c868b048a00a410381fd0412126c22a82dd06ae0b7c1508297048e065c2c690930a7624242b08129117a1a9a150c2c30d020b7c17c849505420df482a80f2853309141618029040e07f41e3866d05f20b1422a82dd06ae0a6416fc0e920f22dda14cc66d058a0d5c1e382c305f200a4103845503fa082424d861d05320b741e382c309360a841be8ccd0c6a126c167c4ad05290b1623f8495023a091401f42998e3e091e19783330a410916161802903fa04741224029823a00a425b824585be00440e94029823a125423f824700521a04167824505ed091e08e8199007d00a61e38dc9023a126c24a847f005209161ab803f800200441d88017075e1f841cd825f05f500a61228387023a000437982992282009436682c5070e1bcc123824506fa0f1c22a803f199a00a442586b90b8a147a167c11d078e1b3424d849500021a0404486d905f20a7c14e80d506fa0b3c22a835700510b3e00082c583a60cdc16282d706a606842be82ce8a4303a40c781950bca14ea28fc6230c2a410c32f8696838b24340e2444d86960aac15981b108890d2e226851f087e1cbc8e2834a8a3f0acc0d784448a371eb43ef4519859a03f407d80b7134d14560c2834b056e12640ef8b5f06a505e628a8a710a3249440bc45198e5e29c2284c0110a5e48220bac73902e90b96297819084bf097c1d7424b82a21b5417291010495123624680951a5d13e61b18dbf0b8e018483542b581961dca0d3c2b5098e0ad427c838d034e1fd41b28336856b13e42848001056a00046f381788a13000453844f989f2142400083d68a13051427cc4f902be145227cc001035e10d220dcde50ef21dba206c6ab0a124112164c2c909f2106c2068e86851302141444511920a0a7225fc12f097e471a287c1a1069a0dca282c3df035e0c52014c2dd078e45741888ccd109600a435c87868a0318b447144fda26a16f21d2c1150749137e1db84de881b13e42068e8e89f30b2420d841708163a2220dc41b08322302164c2c91d1610742098fde89ef09bc0da881a89c332740dd8ba889b313845d281bb193110ae5d381b518210d3e21590f8869315648b841d5869e0d22011c4d900460752270c1b5035e303a26fc3b9188913761008d5c89b3075473e840f1f59128622e91430b61120612783e0887b156c8a5441f8022206a204c55b21f90f563f68cec865b1734413422d8e6242720b1c59d0a5e23720a9c61f02c5050608a841e822f1aac2bc90c8810f2e64043872d0659021e08b8bcf02a62bb41968087045a2f640a08a5c845b054c576822d0659021e0a98aed065a021c116c52f065a170424e8a5c810f045c5e7815315da0cb45ec8a5d093a170429a822d010e34e45ee422d865a05d45e8849d06ae2ec470f808f05a6102411683d11cea103c20d8f910fca3e8a116ce6b081e106c7b587e51ee1054e08b81b5179d04ee2c187390b49045e19681170b06408c52e4117865a2e6404b8bc9065a045c576813b03de2f7209dcbd70d5615e4196873902ea2f4428e83bf033a167c671845b18fa2f2c3308bd517a603342cd8481088211ec3fc88011012225c3c08153111a12840d68bd9021a04d4297880d227213e208bc32d0e722f5c0af822d17ba1aac52e82d5093a0f1409d8c7d0c3e2f545ec8bd3179604bc3638159022e3c0c2408bd0845b07bc196413b865a04ec63e8bd282772f542cb84a3065a07bc5ee86ab0af21bf439c8441087a1ebc1ea8815022e04ec5e58a5d045a2f3221ec19d173104f629c813c85db0b04168834a842310f410841118a121042035c2d30222076c03587d3016e178417642938c660b4c11b402b80561d4414944c7828a0ec40d884348987388487d44bd86f62ae225dc397248d12d643f83fe8953167c429400f801e210a252c00f1b9d127e007865a8933003c2c7448f801e191a000c00f00011226007883c8287003c0a1425f801e097a243c00f106512160078d408907003c6fa42ef801e0bba234c00f0ec9119e007883e88a3003c58d444d801e2aea223c00f1a2111160078c76887f003c5a44435801e3102213c00f1811108e0078d46882b003c65f4411801e)))) (q (q (q (ReplayFast.packedGroup 6 0x48c18a82c5086a1bf416e839303720d0442f82e10a16023c1f78599049a0c844ad860f10b602a4467828c849b023c24a87731a322b8c052830708a506e61f58483026e0c8c153823d021e109c1e48123062a0b1421a86fd0726222c3ea82bb0b36033442f83570519048e087842703720acc23b83eb024605e20dcc13710be04dc19182a7076e043c213817905d604dc1918001002210d42ee84fd07cd048e17581370646004408b410f834e04dc19183eb021e045e0da838e821f04dc19183eb02f20c641c9824d022e0fbc008824f0d9e04fc182812705c2023c1b192271bc2063c2818343021e0acc15382c10a45043e1f7813f096619b41e582bb05f20e943b882a10196043a08bc123026e0c8c1a383b50a0614ac18284fd07ee045c15386cd10da0aca091c13706460d1c0bc84b3024609ec24a82e1011e0d8c68c8e1f062a02f405281b90ec60a9c0c882b3021a0f644ee811f09f909ee09b832307d60c8422f831506c60b82091c13706460d1c1f58179096609ec190818708be0acc18a82e1011e489c33683cb032a048c17c876284f705e424a800505c106e609b83230d5a06e209bc03f00e30f8c1df838f026e344c18a9109086a01c415991fd010e0aec1f1842705b21bf41dd848308360faa038c3eb07c6109c13d8315078601c442d87bb113a126213dc27b05da344a1e1c27b05da442421a407180e247f4043407187d609ec1768071071e0efe1ee82e080e301c40af827b05da0f0c1f18d73062a1ab42328321092a447c336872f06fa027c2888152851b0efc14643e3807e0b841ac911487330004263895b10c61fcc322857d08fe0e3491a851904f90e362be8323002e110422b4137884e04dc1f542098d8e08240978f0686e71cbc30f4291807e1cbc292839107c60a441cc86cf06e610fc2288157090e3cc433688d507190dce1b98537074d0dce11383728a6f14941c8829107320b641a28b5f08a10e361c68143074e184435684731e5a05e423884951e49149601f872f0a4a027a1f1c3e3028514a645c889c8a4b0d641b94523868e1b3c85786cb0541126e236846f1d7d125e24d849714e114863d683e68a13126c24b817886670d640fe833289cf1cbc0aa42f7825e0bda270ccf70d5633f2135ce2104d5126627383ee882b249433285aa873f0d8c0c242d19bf2412c203429785a20a5c118839e852f0e7c0c2809d052e050c24a8f5b08163d721cfc39f0832104c7b4868d1ed50e7e733840b073d0b4630b840305a239921cfce690d1a39aa168cf6708321a347ae42cb899a2a0a160c3a505750a2e1b1808f1a32387c16d819912620294229426fa1f221a407d425d879a009a0bac5830a6a1262098ca2b01e900fe16a82c105a204c401f8a8e82630b540bc82d103de2a7201fc175007e0b540bc82cb05a20a9463e8a8d14b62a5411e8709088204c20bac2d505a22a5a098c6450afa0e7c3008456807f0b540bc859f04ba0b540bc873910fa05d424b82cb058216fc0ac90eb0ada0f940988ab714be2ad45598abd153e128c0cd85970d5600fa098c3e50286050409c81af14e629ac5348a6d094604c20a0c1bb15162a0452c814114ed097616a81790e72125c3f341bb950a044e20a849d0b3e1cb45d4825d18ca06ec64e885305aa1cdc1e28cb10c3e330465c80b108823204137828b0e92044c384813d162d097620a91e5193a314c1e6825d09c22c5a12ec2d3082a127468c8e1f014a18ec64e825d0a12001412881bb18ca269c0eb4509882a0b4c31d8c9d06c61cb4284425d812e10520ddc415093a34e420a809718e60a9c1db8ba9049a06ec63e8cb083772a146608581072e31944ad864504ba02c40dd88650976183c58b874718e606a417983471902323c0cc8c52873f0e7c8df451f836202c430784448a3b0f3442f451983620aea259c2d3096509764ad864501620972259c2d51349119e23381d287430e8c1d0808688af02c4322845684d31a8c13442ad9826306449385790a06128c2598807055a1cb419142ad89a215e437e83231822128422083a51c5e24b20a3c5db028d09462978010830b06141288175048b06140c68499031a060412881850e72138c2e084912412161c1f283610b061b1c81a845b23fa43dc1228417037e0ab2289c7ed240d122e245872289c7481c2ac87ed237200c224cc59f19fd10862718a8487533bf40d28e9c850f0a1c20e8ba8850f1074271425184a20a1a1a9cefb1d350a1e53a828714b50cfe19f81b115a90cfe27186ab14e50cde6688fbc84a3063490f8185830a0d6c128809114e109460c2835b04a207c60c2835b06ae06040c681d303e2004212cc1b107c1077e8fe83a92066021a0c2c9a502f20b8400083370b020d840d086ad012247f419f8499030a06040c6834121722b1442d82e70f76077c44e83530b42483425391b904b10a562108294883b147414a441988320a5220bc5130529104e2098294881f103c14a440b88160a521eac41d05290af620b8294806715fc019419d8b3206720d1c52b0345071615e81c4858f14bc1ea406b86ba01aa10dc66d043504c62cd8130818b03146ff429381260a4a008c3cd0021056e05d815a80771cbc01d4241858e0902121c8a1000107962d081e4833b0674121450f8e5a16c2051c015014501361cd8423080a013419144fd8af2) (ReplayFast.packedGroup 6 0x12cc16982cd0a7214bc24e82c300d2037429a853906ae0b7402880f50c2a06dc19640f586ae0b7448a863506f236440bf833480d30b3403484370046083c10e8130803b007467884b280a31a3c3449056803b050c00e8033096614bc29a8503059a014407a801106c605740b78645010e334c0a381b10225051e2be84a3028d05be07a8c5903622f1a0aec1430066007402880f502ba30b40d88cb682bb0b340a184b3006614d4297801d00a203d44d4801106c6078c1a082a51226313c1e987d710ba33240d88c2681eb0b54166811905a6332c3228cf280a312cc29785350a72140c16a805101ea057460a82ad181d057616682d501ea04641d082d305aa04642c0815d19ee128c35588c482bb0b5467c40f5868200441b181b1178e0ee415280f50ce2309a07ac3b9054a15e425d4051896614bc29a8341037601441b180f502ba2eac5d7824f173d057662c857b054a12ec16184de81eb0b546254051896614d40dd82d5059a094408c8ba1193231743ba8c7a8067487c259401d85a612cc0a1801d00a203c469c84b30066487a033cd910626388431a40338966039c078853501da140c16182d5059a1f240338011083e1b1c67a8ecb177203d40898c5d193231ec64f84a3006503d60668cd680cf156c2ac8189030638d42a9903d014d01460a184b3003a019c29c849d00a2037601184b3093a01be166840110d204c2028c4b30286019c29c801d217a0b34259814301ea063c25b868f0cfe019c29c85350d120b0c106849d00a201bc06e90fb0612461c71040dd861e0bc2037c0ab0206454c0df40519e6e01bc06e805105d605742c380ab0e1d03762f88fb880df3d0473c405180a207643c2878b01ba1d4c0378e591cc63a1418e8e6e82bb1b1c0df8fbc81eb12cc161849d003a0b34892893101e9040e7d7840f1cfd019e00e84b3028606540b7810302ba019c24e920902531a3c094401d8286007425941f589161c820f1c3950726021a0decfcd1f82106474141b786f2422a0d6c113035e06d460941998e1205c6554842a827f36448ae863506f2088c845413790ae22da087c48f03a500a6091885f02f20004087802900fa131c013851f03ee2694035808f06ba00444448225116e168412586650f11048e42f8179005211dc00881991349043e538802910be043c476847700220b741ab86f308aa125409b410f8cb201f4014800110be003c1e484c7036207dc2c08445054e0f9c1ef8357049a2692062c63103c500a653880290736217c00083b100fa40cc4328747018a008445b909d0bba1a042028df9015234640e940c58112074a014c0c50f361f8442f835705ba1bcc464807d09660f24014866d05f2115408788630fe6048c09bc4b307b209cc0a4823a82471f8400083b1075e097c3228017071a116438485070809043e00083b11202474c4ad863f080a0ebc1398620817f00041d88659075e11043af84a3080a141c05f40c590be03141ab83c9049a074a062c85f07b60aac46483ed0b320d5c03e8001076216041d186fd03360ebc00b80cd088206dc2028127018a0eac44d86a9202e216c3bb87f70f9a1dbc28384d70e1211e2062c07d00020ec41d1885f11920fb41ed83af002e11040db8405055603342cc83570fc2256c42d85070fee02fe38483a508f102ee0d8807d826e217c05d8123021e021c03e806b05c102ee09b885f026e0c8c091801100fa00040878087116e1684332866904960b840e6808f06ba222203ec3eb026e0c8c1dc8123000210d4259810f010e109c1a381b5071e02fc03e8315002206b416c85a1056608fc1e5866d0baa0a7436681f506521ef442e86590a3501f609b812301760c8c21382bb07d606d41c782e1011e0d1c259810f010e01f40ed85c906c613e41598281093e08e4066868d1d7902fe09b81230646109c15d83eb036a0e3c170808f068e12cc0878087017e0c5403e836309f20acc0668eb0817f04dc19183eb0772048c0008435072e109c1a383d30fae1ecc08780870d5a14840b8825281770b8405d81370646048c0008435084e0fac0da838f068e0ee4259810f010e03147878f59027e0d8c1f78315037a1684356852122023ddc05f865d21bd031609b83230246109c15d83eb036a0e3c170808f068e12cc0878087018a0acc06681ad06c613e476041ad8576043c0438123026e0c8c0008435072e109c1f5859b036a0e3c1dc83470cb20c8422087ad019a0b8404780bb09061bf418a801105b21f7c4ee885b021a1fdc3b4819104fe14c424f847a818b04dc191812307d606d41c782e1021e021c03e888f002102ee0918001026e0c8c21a82bb07d6166c09a81b5071e0ee4259810f010e19643d682e1011e02ec0a7814b071203cc06581ad0ef2217406240bb817604dc1918123084e0aec1f581b5071e0d1c087808707de004472986cf074a01f40eb836304263e3a0adcd191c3e056c05b80490ec606e603e8010818b048c0008137064610d41cb84b3021e021c3ef8707062a18fc1d5879b018a09dc208878e8177048c09b832307d606d41c784b3021e021c048849708fa03f405d80b700921d8c3cd8010824704dc538411786ae0b740c785ed011e0de4105410f826e0c8c1f58117026e048c18a810f084e29c40dc82b303320b820dcc3eb090612cc09b8323054e08f408784270792)) (q (ReplayFast.packedGroup 6 0x11fc072807081ab028c24e80d5034e1254023801d08fe01c43978015078a03a41ba9077088e110406680ef10b6007430f81de81df1ddc3fb8e0308f60ff433090c281d315f400e895b035e218c04f81430fe60d9422b8441056d0356051849d0002011c00e847f00e203a406a80e58afe05141bb80e504f903a62bf81a705720dfc072c4412369035624e801d00e249a424a80488147127424a801d00e21cbc1f48049238a0b5a024c1af0285005624e801d0cda0054024833302450126051837d0e060122051c0150cda0f2c023849d0002125400e829d00921cbc04f842f0442174409940658bca14ac0c8922703ce0c32024c047093a012200ac01d079619b424e8047002a0a74032862309ce01260fb8495093a0e64013401586fa1c0c0244009802a002405140c9803a0f2c33682f90bca047c09280a380ee044a032c01d079619b424e8443023a048a024c49d1349011e023849d23fa2692023c01d1162127442f849d02361274047801d008e19f402485091072075c33686650042168429584a704e2207a024c047093a046c3368065004200a42d0852b094e0322023c49d23fa011c00e802900921d2c10b879b0796032c07480e510be0bbc05190c300220e6c1ed842308e60fb2051c5090d161a3413a82150205012624e811b23fa011c00e80a310be00842d0852b04f2483436b86d10296053c2f383890212090408290c304920122051c49d23fa046c42f8065803a023c1b181270b8e1a1c3054047893a142400e9103014603bc0328237084a1d6c023844c80cb03bc051850922060074032875503b61a1c85e81fb2185019605180d500ca142409b83fe81ab03cc0518509093a0da406a815507fe12d486186d10bce062c11481fa82ab22d401040d5834e440c000801d053e187406980d502ba43cc2f2852b0f62132a079c0a30a122d3c8f3815481df028c28490f9237221fa051c509003a1a2c05180ef21f246e40d040a38d16142400e81bb003a03cc28491030eb600743468755046e08d40ee81f9092a20e424e8265016e028c346868b0a12440c24e8001003a067401485030236168410384a70ec613ec13890df0c79028e72984010042028c0a1854102d1067628491030d16127400e8217089a06740ddc0e510d223640d0c1091a9d06762849103042e127408d801d1c46217c295802082ef165c1d282a1088220620a3c5090caa230c875412b8a72091a08dc11102f1044e00e866d07960be4484877081cf039c7e64111808a069c00e811102560dc40bb811b0dfa01f427e81b110be044c20283ed0846051c1d78201056a119a0bbc111003a3c34014412b82561434088412b822226941b1885e8223069c37f8045025605dc39791c5022105de09581a700520572095c1a70dfe01140958111890a14f4088820882570114008812b0fea074a095c341008a04ac39789bf00761452095c02906cd0246048808f03e10446095811102ed046e0dd83db09020fd2089c1b1084610141f6801708820672075c2a91f0d01361e68028808b069c03e804501d629c401485a110be01344d280ed8f3600741b1808f09f2076c2e38e1f0cfa1a1c34680ed0e45013608980eb009a1aac022885f14e21f8408d91d310c2218c43287430fe61d1c0e389a503420d8c00e85811c3e03f400280a9014a140c21986fb021a189c0c781e10ec5071e42f808f1349068623f8495071a0eba08dc04d01d61f8408d82ab047a044c355802908460f6c2c083a303361bf438283bd10b61ddc3b4831b02df1dbc00b411b822603ac02686ab008a217c2578a71003a00a42c085a11a8619b42ea83cb05f21b342a991d310c21d0c08d834102de119a08dc7a30dea140c10f8627092e0842026c0eb10be0114538801d005216042d084690362013424482f502360ddc1538445134a350c33685d507960be41b1808f02df07fc0e3411b94e21e6c14c411381d629c408981b1080903ae02283c5007e0dca026c6ab0375011637f804d02f201f42d083c50e5e1c84193804501d60b7c28486330126008c2758210808b1684133866911ce0114397848523fa471417381a102360cba022c72f007e1b1c24281c901d605e424a91c5008a091448f806e809b00a4026415d85de1bfc242807d09fa05740b784050846046c16c8a7105a2101c05487b70f32203c10f84b8809b0bbc03e84fd02ba01340b7c16f036206ea0b7c11b13ba09620aec39b03620f7a0a3c40508460fb4367840c826300fc7cc41298d562a2a08bce6d02d63bc2081ce6d1ef641747c040f5831a45ba078c01d01f903b61bc91da81cf3a0c2098fb281bb0a5c7af40ab86c60042034c72922a5014634e8285004500ce00e80931b2d0076169801d02be0b54021402d99ee33e45dc879319c10076259872d096612a401984b3093a12cc3968143003a0b4c016806900a212cc29a8539004602ac3449153037e01ba053cfb3081e3a0a037c1031f7901a625985390a5e01bc028c18500ee060c16180510792082a028c4b301da039c1c382e30aa6029c2ad9022805b0b4c00e8143059a014403b802d030606241618116805b01dc07880ed01ce12cc1668349081201a42a98455005901a61ab82dd014e0e2c1c1837d16ee05ec59040518286007402884b3093a12cc2e0812906ae06540a68151204e01ba028c143003a) (ReplayFast.packedGroup 6 0x2fe3968004817b1ca400240bb8e62001205cc491000902de2e08004815716fc00240978b7a0012048c5b9000902062db800480fb16cc00240738b0e0012032c5850009018690f8004809b00741a7828501f500ee2cf80048053185c88190f3053d009e00284930f71008604b8004803f3c7c7e884db1f59006621c82c8802f1e54002400f878a054a004c01d010208d2002c02902f2000400e800500121cbc117800f002e2d3c34e8291090e055c0398f170c660daa00bc00f000a00a40bc8009045e01f40d3866d069647f400c823d002e0e4400f83a6802f01f42c081af0a0a478c1f0400f82f21434004c85f000b01f403281790002044401481a7001e007432c803b07b6108c00283d9019200241cd8061206614a41f6400982f20004088801d00ca00141ec84ab0cb20324004800f0076005c0148423034e1b0409083ed05fe04d436783a5082e0a8440a885d202e1aa43ae400582f2019432c800f00761f8401484230222069c155823d0042007c1cd8127000a074a00fc3a303361bf400f402182f20004088801d012203ec07e841103da017c031804d004e0082026c00f015500ee0bc8001022200a400e872f007631848e2809f0682024407d80fd082207b428a814f009901960bc8001003a0194397803b23fa027c048846a80cb019401481a70b0205e4088800f07b6108c177839b077a0b644ee9033021a216c3bb87bb113a0fb42d0852b016e04d419586cd0baa05bc15540b782f2064c048819080cb003c0bc8c610052108c0cd80650f360aac05b83ed0b4203b40e940b787b605e400b80cd0b36380c3be87810e8a02fc055c36303a50196007817918c20ebc014842307b6069c00087e112b6216c3bb806507da380c0658e1f03a501960bc8c61001e0444093852b244e074a030c4ab110500a60148179003a1cbc4df809f06b20ba2007c3cd0052147400780e502f2023c00083cd022200740ad8d191c3e034c05b84f901be0084026c063004f168444f400f82f2003c013851d079a01344d2801102f20004145404d801e0f2c3368d4f0da207940bc81110a3a14ac253801d05f20f3416289a5011e0134055821b038a134c03085e50992157403240ab82f200043188210809b14ac0939226804f0f3428e800f004e02ac02689a4815714740bc81110b12003c1628011094e14ac06484c8809b05e40008111091a023c00e81270d82187402686b900461a143318500809b0d8c0bc8111024e1624476801d062e245c6a583d70049009e1e680290cda0f2c0bc80010222147400e888f019e1a7400889a50156185436e81270d4626f448b8218801f069c01380b90a3a0f34007810f06c605e40888127009a0012007c1a7001e009e03e83cd03ee147c013400f8a3a05e400081110172069c026800f01761222002c179011e0004002818f0ee614ac892400f824e003c05e40e5879a269205ec07d0b020bd425d86a90c7e180c6ed40b982f2000428e81a7022201341e6801d004211342d0852b01ca068c19c86d10dae12c423180b9017a1d8c48f920c81cb0f34177825d030e0f1a071c001003a014407d40d9803a185c48f40d38002387c06982db0bca023c0dc815b079d02ce00e826e815b485c6d8869e808b00fc884403182a200c402280ad01b20652056c0310165011601880b305360112018d09d008a05442ce852f0b6a038c05686071b8e483401880371192159408340e3a13a011434680e30a5e0b22071c52f02a206440ca83570bba381c89c88b681b70f547e940d986b600a206ac52f016714ac08d40b18c6a452406c40ad86ba0612022c1510db60b1c2ee8044811b029c7e0408782f2116c8fe90f70162021a03dc35b02610126540807b157e072c5658a6902f2338c024407b950201ec56581b114d101ee03d814314d206bc540407b82f201ec09d8ade80f729a40bc807b158e48c4570839d23aa218440586c3045a0f9203dc2d9068a01ec5708ac514d101ee0bc816307ca01ec534408791fa021c0568aac810f02341f280b3155629dc0bc8087045a2a8a043c57902f2021c0d78a4519c6038c55040b382f2023493083e4811b221c5528179011a2a8467187a0811b05e40468a45010e02b4556903310c2202c361813b155502b60f78178811b05e404681ef155902361a68517011a05e444288bf010d02360bc86a90d5a251455640478a5e138a00ac047012e0052038c1d1039d011e00a84910e5a0004284847f008e116c0f78885007e0f148fe866121ee19dc366861f00e2160c8dd817501660f940a18503035e04e45348a5f14d602b40bb40718922000401f80db08fe01c40d781430b962b0c36380d501ca1bac058808c81cb2b740668ab281ab3ad412b8edc80e329a452f8a6b015a29cc0438a6d0aee166c22086450f49011e00080150922028c0ba8071008d028e0cb814280e313340668a5f03622aba023c001002a036c3968509008e06c40da8a3f00e214bc1438ed880e3000400a84cd01b61cb428485cf07ca0e9476740478a12005400084cd01b6011c2e783e5074a3b0a023c00114ca06bc5258509002a108406d852f083a3b1a00ac179000312740d38015093a011c00081f6802b1274000849508fe00541d7895b10c61fcc1c64015802a1274038851f00f901c6000849d092a009a000c0d5093a028c0008047003a))) (q (q (ReplayFast.packedGroup 6 0x222054ce83135a3f4a053c1150111026678c80f31e3502466c48e1b07aa386203cc0ed019a0242035c0330a7d002e0358183067a01e401a800b003a0084409408983323be203cc73f00d74434011403381a6033c019809d00d6017c06780e5024501ae01d80e5019e032c05f81050cfa05442d588f480bf036c011405b81523df202ac0990285010602e8078807b000407440338002068a017c31106260eac181402d80b600bc30c813e803f000400e80c901aa034c053801f005a01b43fa80330312023c2f188f5008200f40a8867b01d500f601e8613020d010600e8f8500820f447b240418fea007401e85ff0c2618547eb8fb11e9a01547b282830f4d00f631a90fb0bee00f46c8806a8067029c3fa80c900020354016806d01a6007c00e80f101f600cc02f80a507a201040cb86150e161b7435191490076040c05f81091a8601bc06b881b046626240ed80c6808302d4083402d8082023c0c1801f014e03540648001003a1fd4059817d015200b40448e6119ea06ac2378f18805b029c3fa8041011e007c06980d50192000400e817d015202240818e6119ea1c246af84dd1a89007e016801f011e010200fc01f023e155c03e816280830354064801d0002057200fc02d01aa038c2e6802d014e032406980d50312060c0578001003a06640be80890152007c66880bf1f65007e3fa8001003a01042fc86990d3e1c6400f8cf880831fd4000801d1f9e02c42fd86990d3e1c6405e80411136206a058cf3b062601a2054cf8119a23dea044c5eb07a233447c0402d814e1fd406980c9005a06240c1808f016217d46c885f7007a05d4035c81b1dfe3cf47c1806985e6338201ec073017a1c92016c0c90002035403680d3014e1fd400e80f101f600cc02f80a507a200b40c7810d007a022406f820305460cec147838504b601a425280bd0e9e0562034c62d000201b400e803300be0f4407880a901f61fd418c815f023221bc37e806f10360bac0358ae310920d44515892707420ecc35087c50f8e112c0cd85810f061eac40281a903860ac415782bf0ed608f43bb87690ede04040cf403d816217cc2fa806f00d21382016c00101a6032406a806d003a00cc053805f07a203c407d80a501521fd40bf814d0292009401e8117005a45741d68066822f0004078814d003a03ec0528149004a00f411981fd134d041e3668150814f03240c6800101aa038c03680bf014d038e05f80e2816b19ec0534079800200742168f9d0d39017e736840f1ef500ce732840f1eb500360d3812b003a000407d800d019a033c064803300be1fd40688165022e3b54788405f800203c41b7836b020e02ec1e081372426056c03c816b0d8e06fc77f4033803a000406686330d320134011400d819e0074006810701761b1c09981bf1cfd003606780c9025e06b4095800101e20324006803d0066034408b400d835a0004078801d01f6029409580c9001a03fc05a87f102660a4c13189a6801b06b400080f1003a03ec052812b019e017c012800d0d8e13dc0d7400d828e00320d7c2fb02da39420d6c01d01920dbc05f8132834f10c4000801d017e1a7a0d1c0cb020902ce00080b283333bf46688ef681d303a40c241979d02103c7d8419383e61aac0d640db81020b3a00dce8301b63f32006c00d003612940634185816e034c06780c10269025e04b8faf19a23f3a0becf5d1ec233447ad415d84de008a079ccd11e3d02660cc84d8812f3fbc19b8fe0812b1c2402440478346011a036c01d085a1f9407d404b832e3552002cf8107e2069a001c0050006012c06a923d012e0e7c076806100da02540928030812f03b406a806d012a04940be408b830e3f32036c09501aa03b4253815d02f61b82025c0d50096129c0ae817b09a9012e001923d0006025406a8061030e3eaa002c1910006025407680d500c218c41158231247a0494346911901e60554002905902f60c4c018c6c7030e2b0c7e4400381aa00c4001818a80630354076805900ba012c2ac80bf012d000e0c280d5013200dc0c9800300623dec27a8f7f0dca3e12018cf7b22323e02001c0d5030a026401b8193006a022c018847f00da06bc26784f52232000c3788f4906a606c47e540039fa20a541d48f4b0fd20c7c00141b1863e2eda0d7c0d500c200d401b8ef7222e3a6204cc0d500c2142404c41a3835e0af40d141af9f6e102c7d641a79efe363c7bd41a3808e363c7d441a18bf241620cec4a702b9064606a818b817e02da094c33f025210820c3c41d084105f620191b904d5011e7da8fab19a23f0a002c047000901ee03d800480d301a40024131826200120bcc1b3000905de1728004825704ac0024147828e00120bac251000905be2718004827b04f400241698a2600120b1c41500090576818800482b7453c0024159a47e00120aac4ad000905462878004829712fc00241458942001209dcf79000904e60ac8004826f10f40024135840a0012099c9230009049646380048247173c002412190fa001208fd023000904760be800481830304002411b910a0012089c853000904468f58004821f1b7c00241099a720012083c30b000904163e48004820731f400240f3a3760012077c45b000903b62ce800481d316b400240e58a4e0012069c5350009033e2998004819b14b400240cb8b060012064c5390009) (ReplayFast.packedGroup 6 0x6e0008011011a01840078033001a090c0088001098601bc00180bb0206064c0a1401180020364007c0610082000400e800f01f6008c26084eb02a1003e05f800a801b018400180ed007a003a003c007001a3e240108f92801b126c0148f8a8017000405b800500220034013802b00163ecc766804f08de0afc40190ad0036134427783fb0c1a3f6a015c0270e12001a013c0011f81003600184ed0019002e000818500221a0c001853f026e009c0a184ef1d4200ac0b6800b21423c02015c0111f6633447e980591f0e00dc11881a51779004600a80030022050c032813b02690046016802b0006027405b8f2102c2059c7c382310022017488e8f008023000c04c804301820042016c02b005a017489c8001003a446434e402d800600347d980ed00020304030800300563c8409d813702261574039814302c2059c01680891f0e47cc6ca814b22460d7c0c98fd8805b01840168057006f3c047c38231224500b6000801d01f200d4003802d08de3b32016c001018201840018f051f2e365407a402b802a3a0c7e0802d1e4202a404680032206420485e845d1e9e13440608fdb064a00ac6ca8f00805b00540de400b868200e401b8003003a027c042800b03aa034401681b722b9010e00a8003108e011a006c00d001d006e001801b001d0106001806a8063000c04d402f84620dba008cd952235001e00d802f007e005c05f80150006001c077811b008a0f1429f88e708ba42740a982270c6200c43638011012d00c600a802f002e000c00d80070a7e03bc473811b08ba089c318812f1a7a2d4c0538bf2805f040c00181710285007e00a8108803702fc00a8184802f02fc05b8015800202e40018049014600540438a5880231ac43568d7a801f14fc030400d80020612002c01b000a001c00680bf007604842848003001e18bc31586330ce6058c1b780d102a21c8c1bc8017003e019403c8010803f000c05f803b02420014003800f0c5e058c319836f025e142400f80b6805311c475d402188da11d475e401f819a10c40ab83f2802f02fc03980708023055c36382f7037e005c789400f801e000c28480bf000e007434e80cd009a008c0498042801f007405f85090d3a19a401d8005000e0484001811d0222050c376821102f2024c1b487f105ed001600280070042142400180110c66006c00e8093003e00a4007820720c2008a007c0050022006c04986330a12033405f8103001d00a6049801d0c66008428484290045007e05f803b02c60d54062401b800e0062007c01d0d3a008c0078a2b22a1004600180070085003e00e805101ed001e00780bf00760484006811b008a06841e280ef007e142400180b70272040c90881310c3e04ac1f290d5025e1c2c1988ac3000e05cc0a0400f817e00ec090800d023601140d080ef078a00fc2848003016e044c0fc80cd0c3e04ac86a812f0e1607ac0df80a11dfd003605f803b00060044317863302c6006c00e800f001a0044284801b003a22a40024017965a205c582400d800602fc01d80110c5e058c31981d506da006c0908021003e005c1c08379025a09b42088c71000a18cc001800d0862349432c80ff0285007e010826d002218ac00d801d003e02fc284869b0c5e177c03f8269007618cc090802100060014006812d2015006e001804b017e00ec008862f02c6000c319803f001d0066001804a8023040c28480bf0d3e007401f800301450016284818a800704f400880030246000c002800107ca00545418417074a02fc7f340058022062a001c0d501da04940148041027a0354030801b0d8e00bc018801900060e7c630800507a22b3c20e80bf1f9900c6020801b0d8e388409e80d5080641f40a781e8805f010400d86c718c2064402080d5027a018401781870d2500be030808a803700bc05f813d0052035400d402f8082035409e802f017601840c381291f9100be06a813d008201840b781810262022a014c191008204f406a806101da1a3433e8029223205bc092815502f6060443781310e460e0401780308053035409e81910d1a039c06a813d00c2064434686910cfa1a1c05c80412106464401480c302d205dc0ca82291c0e0d841b1827515220372020c0d5033a049c06584a7098a04f4076804109ca014c279404181aa04f4076805b024a010202dc19d00c213542308018808303540ce81270196129c26287b1027a03b4201907d01220844009887b0172437c22484f0803f02fc284869f0d3618bc1fc4011803e004402080c900bd010606a80c90245004606a80c9002201ec91e88f5023500460648011017e03541f290bd0081007e06a80110192063409883e5003e02041a7804185960e947d9401f817e007c0c681310022032408180950595007e06a8011031a0f94064814502623f8c1d282ca8023000408480110192035403680bf0082034c000801d0206020c04780770312060c0c6801f020a15642ae8e3500ce01d4261806900b501d601d891700ea00bc1bd838103e901d634f869d0c7202bc03a85fb0cd207347df86a5062101a626185fd20b21b9c7df40678002007418980670d3e13fc1c484bd04a9004605f80d300020074036818d0262020c0478189003e035436380ad1e6e107c0088f0300d23e52057c05b0dc6025a036c0d500020324071806d017e023204cc09902c2)) (q (ReplayFast.packedGroup 3 0x1488f811b00821b6c89f40078032000600280610002002c03e811e8003003400380610002007407e80fb014a018c260800f04de443488184e9046a08dc14480250022002434c401185fa0c04085400f801a0074000918901f5003605f800100160232003c061001e00cc00680030486130c00d800b0176001c18186590286064c02a810e800f01840078011003600840708007001600d4018801300061a1421d8033001a090c26180230206031a011c003003a32940e04007801602ec33d8003000200bc068800680430184007801b001602ec34280030066003412184c30002118c0a184d903263f547de844f1d3d) (ReplayFast.packedGroup 1 0xec00080070176001491c801f002a02ac06588f7000615741af813702960982002c017000e00fc05d809f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27926 : (runProg 6 (evenMask 217) (s27926,get4 s27926 0) p27926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h64 h78 h79 h80 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s27926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7840,(R u1 Z3 1)⟩,⟨Z969,Z4548,Z969,Z969⟩,⟨(R Z1813 u103 103),(R Z5129 u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6470,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z177,(R Z3990 u8 8),Z177,Z177⟩,⟨Z1154,(R (R Z4775 u8 8) u79 79),Z1154,Z1154⟩,⟨Z2031,(R Z5240 u79 79),Z2031,Z2031⟩,⟨(R u120 Z2874 120),(R (R Z6846 u34 34) u98 98),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4136 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R Z4916 u78 78),Z1347,Z1347⟩,⟨Z2241,(R Z5377 u20 20),Z2241,Z2241⟩,⟨(R Z3179 u64 64),(R (R (R Z7256 u34 34) u64 64) u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,(R Z4266 u20 20),Z599,Z599⟩,⟨(R u93 Z1489 93),Z5024,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z5841,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3467,(R (R Z7691 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R Z4627 u103 103),Z1024,Z1024⟩,⟨(R Z1841 u34 34),(R Z5151 u78 78),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u113 Z2615 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4030 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,(R Z4800 u8 8),Z1198,Z1198⟩,⟨Z2083,(R Z5263 u79 79),Z2083,Z2083⟩,⟨Z2893,(R (R (R Z7000 u34 34) u64 64) u98 98),Z2893,Z2893⟩⟩,⟨⟨Z495,(R Z4156 u78 78),Z495,Z495⟩,⟨Z1374,(R Z4938 u20 20),Z1374,Z1374⟩,⟨(R u60 Z2259 60),Z5494,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7361 u34 34) u64 64) u98 98),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4328,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5062 u78 78) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6098 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3540,Z7721,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z4734 u8 8) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z5185 u78 78),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2744,(R Z6651 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R Z294 u78 78),Z4070,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1236 120),(R Z4831 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2175,(R Z5296 u79 79),Z2175,Z2175⟩,⟨Z2992,(R Z7127 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z532,(R (R Z4190 u20 20) u79 79),Z532,Z532⟩,⟨Z1413,Z4968,Z1413,Z1413⟩,⟨(R Z2293 u124 124),Z5645,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,Z7571,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),Z4426,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),(R (R Z5081 u20 20) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2486 u80 80),(R Z6167 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3578,(R (R (R Z7747 u34 34) u64 64) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,(R (R Z4755 u8 8) u78 78),Z1120,Z1120⟩,⟨(R Z1972 u98 98),(R Z5213 u79 79),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,Z6809,Z2787,Z2787⟩⟩,⟨⟨Z380,Z4098,Z380,Z380⟩,⟨(R u93 Z1287 93),(R Z4874 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z5341 u20 20),Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7171 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4219 u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1451,Z4993,Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z7646 u34 34) u98 98),Z3382,Z3382⟩⟩,⟨⟨Z923,Z4516,Z923,Z923⟩,⟨(R Z1657 u80 80),(R Z5103 u78 78),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z6362 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,Z7773,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z4563,Z980,Z980⟩,⟨Z1818,(R Z5133 u78 78),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z6490 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z181,(R Z3998 u8 8),Z181,Z181⟩,⟨Z1165,(R (R Z4779 u8 8) u79 79),Z1165,Z1165⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5247 u79 79),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2879 120),Z6850,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4142 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z4923 u79 79),Z1352,Z1352⟩,⟨(R u60 Z2245 60),(R Z5401 u20 20),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3183,Z7284,Z3183,Z3183⟩⟩,⟨⟨Z606,(R (R Z4282 u20 20) u103 103),Z606,Z606⟩,⟨(R u93 Z1494 93),(R Z5034 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R (R Z5990 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z4651,Z1030,Z1030⟩,⟨Z1852,(R Z5159 u78 78),Z1852,Z1852⟩,⟨(R (R Z2651 u20 20) u56 56),Z6570,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z247,(R Z4044 u8 8),Z247,Z247⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4805 u8 8) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),(R Z5270 u79 79),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7035 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z505,(R Z4162 u78 78),Z505,Z505⟩,⟨Z1382,(R Z4942 u20 20),Z1382,Z1382⟩,⟨Z2270,Z5537,Z2270,Z2270⟩,⟨(R u127 Z3293 127),Z7381,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z696,(R Z4338 u103 103),Z696,Z696⟩,⟨(R u93 Z1530 93),(R (R Z5066 u78 78) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u64 64),Z6122,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3546,(R (R Z7733 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),(R Z4738 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),(R (R Z5196 u20 20) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2763 120),(R Z6747 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4075,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1241,(R Z4849 u8 8),Z1241,Z1241⟩,⟨Z2185,(R Z5313 u20 20),Z2185,Z2185⟩,⟨(R Z2996 u124 124),(R (R Z7131 u34 34) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z541,(R Z4195 u79 79),Z541,Z541⟩,⟨(R u60 Z1423 60),Z4974,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),Z5661,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R (R Z7590 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4442,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5088 u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2497 49),Z6206,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3589,(R (R Z7751 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4759 u8 8) u78 78),Z1138,Z1138⟩,⟨(R Z1976 u98 98),(R Z5220 u79 79),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6821,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,⟨Z1304,(R (R Z4904 u78 78) u79 79),Z1304,Z1304⟩,⟨Z2217,(R Z5350 u20 20),Z2217,Z2217⟩,⟨(R u60 Z3062 60),Z7212,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4227 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1462 u124 124),(R Z5004 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z7652,Z3427,Z3427⟩⟩,⟨⟨Z928,(R Z4524 u103 103),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5110 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6398 u64 64),Z2522,Z2522⟩,⟨Z3654,Z7794,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z4584,Z986,Z986⟩,⟨Z1826,(R (R Z5140 u78 78) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z6530 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,(R Z4007 u8 8),Z185,Z185⟩,⟨Z1174,(R (R Z4788 u8 8) u20 20),Z1174,Z1174⟩,⟨(R u120 Z2070 120),(R Z5252 u79 79),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2885 120),(R Z6882 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z469,(R Z4146 u78 78),Z469,Z469⟩,⟨Z1356,(R Z4927 u79 79),Z1356,Z1356⟩,⟨Z2249,Z5426,Z2249,Z2249⟩,⟨(R Z3206 u125 125),(R (R Z7343 u34 34) u98 98),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4294 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z5042,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6050,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R Z7704 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z4666,Z1035,Z1035⟩,⟨Z1864,(R (R Z5166 u78 78) u103 103),Z1864,Z1864⟩,⟨(R u120 Z2667 120),(R Z6598 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z267,(R Z4054 u79 79),Z267,Z267⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4816 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2136,(R Z5278 u79 79),Z2136,Z2136⟩,⟨(R u60 Z2962 60),Z7107,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4167 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨Z2277,Z5598,Z2277,Z2277⟩,⟨(R u127 Z3300 127),(R Z7397 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u16 Z780 16),Z4352,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1552 u78 78),(R (R Z5073 u20 20) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2472,Z6134,Z2472,Z2472⟩,⟨Z3563,(R (R Z7739 u34 34) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,(R Z4744 u8 8),Z1102,Z1102⟩,⟨(R Z1945 u34 34),(R (R (R Z5200 u20 20) u79 79) u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u120 Z2772 120),Z6761,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4080,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u120 Z1245 120),(R Z4853 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2189,(R (R Z5319 u20 20) u103 103),Z2189,Z2189⟩,⟨(R u127 Z3037 127),Z7149,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z548,(R Z4203 u79 79),Z548,Z548⟩,⟨(R Z1434 u20 20),Z4982,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2306 45),Z5708,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4463,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5092 u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2508 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R (R Z7757 u34 34) u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3978 u8 8) u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1142,(R (R Z4763 u8 8) u78 78),Z1142,Z1142⟩,⟨Z1987,(R (R Z5227 u79 79) u103 103),Z1987,Z1987⟩,⟨(R u127 Z2831 127),Z6832,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z398,(R (R Z4122 u78 78) u79 79),Z398,Z398⟩,⟨Z1315,(R Z4908 u78 78),Z1315,Z1315⟩,⟨Z2229,(R Z5363 u20 20),Z2229,Z2229⟩,⟨(R u60 Z3072 60),(R (R Z7238 u34 34) u98 98),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z579,(R Z4236 u79 79),Z579,Z579⟩,⟨(R u29 Z1469 29),Z5010,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z5745,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,(R Z7677 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z933,Z4530,Z933,Z933⟩,⟨Z1765,(R Z5118 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6418,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,(R Z7807 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z4599,Z1019,Z1019⟩,⟨Z1836,(R Z5146 u78 78),Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,(R (R Z4019 u8 8) u103 103),Z190,Z190⟩,⟨Z1193,(R (R Z4793 u8 8) u20 20),Z1193,Z1193⟩,⟨Z2074,(R Z5259 u79 79),Z2074,Z2074⟩,⟨(R u120 Z2889 120),(R (R Z6992 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z476,(R Z4151 u78 78),Z476,Z476⟩,⟨Z1360,(R Z4931 u79 79),Z1360,Z1360⟩,⟨Z2253,Z5454,Z2253,Z2253⟩,⟨(R u127 Z3242 127),(R (R Z7353 u34 34) u98 98),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5058 u78 78) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6070,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,Z7712,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z4687,Z1041,Z1041⟩,⟨(R Z1868 u98 98),(R Z5173 u78 78),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2708 113),(R Z6626 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R Z4060 u20 20),Z277,Z277⟩,⟨Z1232,(R Z4820 u8 8),Z1232,Z1232⟩,⟨(R Z2160 u34 34),(R (R Z5285 u79 79) u103 103),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2982,(R (R Z7118 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z519,(R Z4172 u78 78),Z519,Z519⟩,⟨Z1409,Z4959,Z1409,Z1409⟩,⟨Z2286,Z5610,Z2286,Z2286⟩,⟨(R u120 Z3310 120),(R (R Z7524 u34 34) u98 98),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 Z787 16),Z4386,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1556 29),(R (R Z5077 u20 20) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2482,Z6154,Z2482,Z2482⟩,⟨Z3570,(R (R Z7743 u34 34) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R (R Z4751 u8 8) u78 78) u79 79),Z1114,Z1114⟩,⟨(R Z1949 u34 34),(R (R Z5206 u20 20) u79 79),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2776 120),Z6771,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4088,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 Z1255 29),(R Z4862 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,(R Z5330 u20 20),Z2205,Z2205⟩,⟨(R u127 Z3043 127),(R Z7157 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z562,(R Z4212 u79 79),Z562,Z562⟩,⟨Z1444,Z4986,Z1444,Z1444⟩,⟨(R u109 Z2314 109),Z5712,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R Z7642 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z907 u20 20),Z4494,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1653 u80 80),(R Z5096 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6270,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,(R (R (R Z7767 u34 34) u64 64) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,(R (R Z3983 u8 8) u79 79),Z173,Z173⟩,⟨Z1147,(R (R Z4770 u8 8) u79 79),Z1147,Z1147⟩,⟨Z1999,(R Z5235 u79 79),Z1999,Z1999⟩,⟨(R u120 Z2870 120),(R (R Z6840 u34 34) u98 98),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4128 u20 20) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,(R Z4912 u78 78),Z1329,Z1329⟩,⟨Z2237,(R Z5367 u20 20),Z2237,Z2237⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7249 u34 34) u98 98),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4256 u20 20),Z585,Z585⟩,⟨(R u93 Z1484 93),Z5019,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z5805,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R Z7687 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z959 u20 20),Z4535,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R Z5122 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,Z7820,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7847 u64 64),(R u1 Z8 1)⟩,⟨Z970,Z4556,Z970,Z970⟩,⟨(R Z1814 u103 103),(R (R Z5130 u78 78) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6478,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z178,(R Z3991 u8 8),Z178,Z178⟩,⟨Z1155,(R (R (R Z4776 u8 8) u79 79) u103 103),Z1155,Z1155⟩,⟨Z2032,(R Z5241 u79 79),Z2032,Z2032⟩,⟨(R u120 Z2876 120),(R (R (R Z6847 u34 34) u64 64) u98 98),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4138 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z4919 u78 78),Z1348,Z1348⟩,⟨Z2242,(R Z5385 u20 20),Z2242,Z2242⟩,⟨(R Z3180 u64 64),Z7269,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z600,(R Z4270 u20 20),Z600,Z600⟩,⟨(R u93 Z1490 93),Z5027,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5845,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3471,(R (R Z7694 u34 34) u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z4631 u103 103),Z1025,Z1025⟩,⟨Z1849,(R Z5152 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z218,(R Z4031 u8 8),Z218,Z218⟩,⟨Z1199,(R Z4801 u8 8),Z1199,Z1199⟩,⟨(R u45 Z2084 45),(R Z5266 u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7011,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R (R Z4158 u78 78) u103 103),Z499,Z499⟩,⟨Z1376,(R Z4939 u20 20),Z1376,Z1376⟩,⟨(R u60 Z2261 60),Z5497,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7362,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4332,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5063 u78 78) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6106,Z2435,Z2435⟩,⟨Z3542,(R Z7722 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z4735 u8 8) u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R Z5193 u20 20) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,Z6658,Z2753,Z2753⟩⟩,⟨⟨(R Z295 u78 78),Z4071,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1237 120),(R Z4836 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2178,(R Z5298 u79 79),Z2178,Z2178⟩,⟨(R Z2993 u124 124),(R (R Z7128 u34 34) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z533,(R (R Z4191 u20 20) u79 79),Z533,Z533⟩,⟨Z1414,Z4970,Z1414,Z1414⟩,⟨(R Z2294 u124 124),Z5653,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3333,(R Z7577 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4432,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5082 u20 20) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2487 u80 80),Z6178,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3579,(R (R Z7748 u34 34) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,(R (R Z4756 u8 8) u78 78),Z1121,Z1121⟩,⟨(R Z1973 u98 98),(R (R Z5214 u79 79) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2810 u56 56),Z6810,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z382,Z4099,Z382,Z382⟩,⟨(R u93 Z1292 93),(R Z4887 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2213,(R Z5342 u20 20),Z2213,Z2213⟩,⟨(R u60 Z3056 60),Z7177,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z567,(R Z4220 u79 79),Z567,Z567⟩,⟨Z1453,Z4997,Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z5723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R (R Z7649 u34 34) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z924,Z4520,Z924,Z924⟩,⟨(R Z1658 u80 80),(R Z5104 u78 78),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),Z6366,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R Z7775 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z4567,Z983,Z983⟩,⟨Z1823,(R Z5136 u78 78),Z1823,Z1823⟩,⟨(R u49 Z2588 49),(R Z6491 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,(R Z4000 u8 8),Z182,Z182⟩,⟨Z1167,(R (R Z4782 u8 8) u79 79),Z1167,Z1167⟩,⟨Z2067,(R Z5248 u79 79),Z2067,Z2067⟩,⟨(R u120 Z2880 120),Z6856,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z455,(R Z4143 u78 78),Z455,Z455⟩,⟨Z1353,(R Z4924 u79 79),Z1353,Z1353⟩,⟨Z2246,(R Z5403 u20 20),Z2246,Z2246⟩,⟨Z3195,(R Z7291 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z607,(R (R Z4284 u20 20) u103 103),Z607,Z607⟩,⟨(R u93 Z1496 93),Z5036,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6030,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z7701,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z4652,Z1031,Z1031⟩,⟨Z1853,(R Z5160 u78 78),Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z6571,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z256,(R Z4050 u78 78),Z256,Z256⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4806 u8 8),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R Z5271 u79 79),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z7065,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4163 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(R Z4943 u20 20),Z1383,Z1383⟩,⟨Z2272,Z5540,Z2272,Z2272⟩,⟨(R u127 Z3294 127),(R Z7382 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4339 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1531 93),(R (R Z5067 u78 78) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2466,Z6126,Z2466,Z2466⟩,⟨Z3547,(R (R Z7734 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,(R Z4740 u8 8),Z1091,Z1091⟩,⟨Z1924,(R (R Z5197 u20 20) u79 79),Z1924,Z1924⟩,⟨(R u120 Z2764 120),Z6748,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨(R u120 Z1242 120),(R Z4850 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2186 u98 98),(R Z5316 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2998 u124 124),(R (R Z7134 u34 34) u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z542,(R Z4196 u79 79),Z542,Z542⟩,⟨(R u60 Z1426 60),Z4979,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2301 45),Z5667,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R (R Z7591 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5089 u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R (R Z7752 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,(R Z3974 u8 8),Z139,Z139⟩,⟨Z1139,(R (R (R Z4760 u8 8) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1978,(R Z5222 u79 79),Z1978,Z1978⟩,⟨(R u120 Z2820 120),(R Z6828 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z389,Z4114,Z389,Z389⟩,⟨Z1307,(R (R Z4905 u20 20) u78 78),Z1307,Z1307⟩,⟨Z2223,(R Z5352 u20 20),Z2223,Z2223⟩,⟨(R u60 Z3066 60),(R Z7214 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4231 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1463 u124 124),Z5005,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5736,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3451,(R Z7659 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z929,Z4526,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6402,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R Z7795 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R Z4591 u103 103),Z988,Z988⟩,⟨Z1827,(R Z5141 u78 78),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z6531 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,(R Z4008 u8 8),Z186,Z186⟩,⟨Z1180,(R (R Z4789 u8 8) u20 20),Z1180,Z1180⟩,⟨Z2071,(R Z5253 u79 79),Z2071,Z2071⟩,⟨(R u120 Z2886 120),Z6914,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z471,(R Z4147 u78 78),Z471,Z471⟩,⟨Z1357,(R Z4928 u79 79),Z1357,Z1357⟩,⟨(R u60 Z2250 60),Z5434,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3207 u125 125),Z7350,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4296 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),Z5045,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6054,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,Z7708,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z4667,Z1036,Z1036⟩,⟨(R Z1865 u98 98),(R (R Z5167 u78 78) u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2673 120),(R Z6599 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4055 u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1228,(R Z4817 u8 8),Z1228,Z1228⟩,⟨(R Z2157 u34 34),(R Z5279 u79 79),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,Z7111,Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),(R Z4168 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1406,Z4956,Z1406,Z1406⟩,⟨Z2279,Z5601,Z2279,Z2279⟩,⟨(R u120 Z3304 120),Z7509,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 Z781 16),Z4362,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1553,(R (R Z5074 u20 20) u78 78),Z1553,Z1553⟩,⟨Z2473,Z6138,Z2473,Z2473⟩,⟨Z3564,(R (R (R Z7740 u34 34) u64 64) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,(R Z4745 u8 8),Z1107,Z1107⟩,⟨(R Z1946 u34 34),(R (R Z5201 u20 20) u79 79),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2773 120),Z6766,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z329,Z4082,Z329,Z329⟩,⟨(R u120 Z1246 120),(R Z4854 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2197,(R Z5321 u20 20),Z2197,Z2197⟩,⟨(R u127 Z3038 127),(R Z7151 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4207 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1440,(R Z4983 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2308 45),(R Z5709 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨(R Z1628 u64 64),(R Z5093 u78 78),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R (R (R Z7758 u34 34) u64 64) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z3979 u8 8) u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1143,(R (R Z4766 u8 8) u78 78),Z1143,Z1143⟩,⟨Z1990,(R Z5228 u79 79),Z1990,Z1990⟩,⟨(R u120 Z2867 120),Z6836,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4123 u78 78) u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,(R Z4909 u78 78),Z1321,Z1321⟩,⟨Z2232,(R Z5364 u20 20),Z2232,Z2232⟩,⟨(R (R u60 Z3073 60) u64 64),Z7241,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4246 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1470 29),Z5012,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z5769,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R Z7684 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z934,Z4531,Z934,Z934⟩,⟨Z1770,(R (R Z5119 u78 78) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,(R Z7811 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,Z4602,Z1021,Z1021⟩,⟨Z1837,(R Z5148 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z191,(R (R Z4020 u8 8) u103 103),Z191,Z191⟩,⟨Z1195,(R (R Z4794 u8 8) u20 20),Z1195,Z1195⟩,⟨(R u120 Z2075 120),(R (R Z5260 u79 79) u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2890 120),(R (R Z6994 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z478,(R Z4152 u78 78),Z478,Z478⟩,⟨Z1363,(R Z4932 u79 79),Z1363,Z1363⟩,⟨(R u60 Z2254 60),Z5455,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3243 127),(R (R Z7354 u34 34) u98 98),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5059 u78 78) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z6078,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3533,Z7715,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1869,(R Z5176 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R Z6627 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4062,Z285,Z285⟩,⟨Z1233,(R Z4821 u8 8),Z1233,Z1233⟩,⟨(R Z2161 u34 34),(R (R Z5287 u79 79) u103 103),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2989,Z7119,Z2989,Z2989⟩⟩,⟨⟨Z522,(R Z4182 u78 78),Z522,Z522⟩,⟨Z1410,Z4960,Z1410,Z1410⟩,⟨(R Z2289 u124 124),Z5620,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3317,(R (R Z7525 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z789 16),Z4388,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1564 29),(R (R Z5078 u20 20) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z6158,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,(R (R Z7744 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,(R (R (R Z4752 u8 8) u20 20) u78 78),Z1116,Z1116⟩,⟨(R Z1950 u34 34),(R Z5209 u79 79),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2778,Z6772,Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4092 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1278,(R Z4866 u8 8),Z1278,Z1278⟩,⟨Z2209,(R Z5331 u20 20),Z2209,Z2209⟩,⟨(R u127 Z3044 127),(R Z7162 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4214 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1445,Z4989,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z5715,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R (R Z7643 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z920,Z4495,Z920,Z920⟩,⟨Z1654,(R Z5097 u78 78),Z1654,Z1654⟩,⟨(R u113 Z2513 113),Z6278,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R (R (R Z7768 u34 34) u64 64) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z174,(R (R Z3984 u8 8) u79 79),Z174,Z174⟩,⟨Z1148,(R (R Z4771 u8 8) u79 79),Z1148,Z1148⟩,⟨Z2001,(R Z5236 u79 79),Z2001,Z2001⟩,⟨(R u120 Z2871 120),(R (R Z6841 u34 34) u98 98),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4130 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,(R (R Z4913 u78 78) u103 103),Z1330,Z1330⟩,⟨Z2238,(R Z5368 u20 20),Z2238,Z2238⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7250 u34 34) u98 98),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z593,(R Z4258 u20 20),Z593,Z593⟩,⟨(R u93 Z1485 93),(R Z5021 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R Z5821 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,(R (R Z7688 u34 34) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R Z960 u20 20),Z4536,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1791,(R Z5125 u78 78),Z1791,Z1791⟩,⟨(R u113 Z2555 113),Z6458,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3683,Z7821,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7849,(R u1 Z12 1)⟩,⟨Z971,(R Z4559 u103 103),Z971,Z971⟩,⟨Z1815,(R Z5131 u78 78),Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6482,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z179,(R Z3992 u8 8),Z179,Z179⟩,⟨Z1158,(R (R Z4777 u8 8) u79 79),Z1158,Z1158⟩,⟨Z2035,(R Z5242 u79 79),Z2035,Z2035⟩,⟨(R u120 Z2877 120),Z6848,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4139 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z4921 u20 20) u79 79),Z1349,Z1349⟩,⟨Z2243,(R (R Z5392 u20 20) u103 103),Z2243,Z2243⟩,⟨(R Z3181 u64 64),(R Z7271 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z601,(R Z4272 u20 20),Z601,Z601⟩,⟨(R u93 Z1491 93),(R Z5029 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z5855,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R (R Z7695 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R Z4643 u103 103),Z1027,Z1027⟩,⟨Z1850,(R Z5155 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R (R Z6566 u34 34) u64 64) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4032 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R Z4802 u8 8),Z1201,Z1201⟩,⟨(R u45 Z2089 45),(R Z5268 u79 79),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),(R Z7015 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,(R (R Z4159 u78 78) u103 103),Z500,Z500⟩,⟨Z1380,(R Z4940 u20 20),Z1380,Z1380⟩,⟨(R u60 Z2262 60),Z5527,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7374,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4334,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),(R (R Z5064 u78 78) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u16 Z2448 16),Z6114,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3543,Z7730,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4736 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R Z5194 u20 20) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6666,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u78 78),Z4072,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1239,(R Z4839 u8 8),Z1239,Z1239⟩,⟨(R Z2183 u98 98),(R Z5301 u79 79),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u124 124),(R (R Z7129 u34 34) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z534,(R (R Z4192 u20 20) u79 79),Z534,Z534⟩,⟨(R u60 Z1417 60),(R Z4971 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z5654,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R (R Z7588 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4439 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5083 u20 20) u78 78),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2493 49),(R (R Z6194 u34 34) u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3581,(R (R Z7749 u34 34) u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R (R Z4757 u8 8) u78 78),Z1127,Z1127⟩,⟨Z1974,(R Z5215 u79 79),Z1974,Z1974⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z6819 u34 34) u98 98),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z383,Z4102,Z383,Z383⟩,⟨(R u93 Z1293 93),(R Z4889 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,(R Z5345 u20 20),Z2214,Z2214⟩,⟨(R u60 Z3060 60),Z7181,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4223 u79 79) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1456,Z5002,Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R Z5727 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R (R Z7650 u34 34) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z4522 u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5105 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6382,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7776,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z4571,Z984,Z984⟩,⟨Z1824,(R Z5138 u78 78),Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R (R Z6494 u34 34) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z183,(R Z4004 u8 8),Z183,Z183⟩,⟨Z1169,(R (R Z4784 u8 8) u20 20),Z1169,Z1169⟩,⟨(R u120 Z2068 120),(R Z5249 u79 79),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2883 120),Z6857,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z459,(R Z4144 u78 78),Z459,Z459⟩,⟨Z1354,(R Z4925 u79 79),Z1354,Z1354⟩,⟨Z2247,(R Z5410 u20 20),Z2247,Z2247⟩,⟨Z3202,Z7323,Z3202,Z3202⟩⟩,⟨⟨Z611,(R Z4286 u20 20),Z611,Z611⟩,⟨(R (R u93 Z1499 93) u125 125),Z5037,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,Z7702,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z4655,Z1032,Z1032⟩,⟨Z1854,(R Z5163 u78 78),Z1854,Z1854⟩,⟨(R u120 Z2661 120),Z6586,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z257,(R Z4051 u78 78),Z257,Z257⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4811 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2121 109),(R Z5272 u79 79),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z7100,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4164 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1394,(R Z4946 u20 20),Z1394,Z1394⟩,⟨Z2273,Z5587,Z2273,Z2273⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7392,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z750,(R Z4340 u103 103),Z750,Z750⟩,⟨(R u93 Z1533 93),(R (R Z5068 u78 78) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2467,Z6127,Z2467,Z2467⟩,⟨Z3550,(R (R Z7735 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z4741 u8 8),Z1095,Z1095⟩,⟨Z1928,(R (R Z5198 u20 20) u79 79),Z1928,Z1928⟩,⟨Z2769,Z6753,Z2769,Z2769⟩⟩,⟨⟨Z320,Z4078,Z320,Z320⟩,⟨(R u120 Z1243 120),(R (R Z4851 u8 8) u103 103),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2187 u98 98),(R Z5317 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2999,(R (R (R Z7136 u34 34) u64 64) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4199 u79 79),Z546,Z546⟩,⟨(R u60 Z1429 60),Z4980,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),(R Z5682 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7595 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5090 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,(R (R (R Z7753 u34 34) u64 64) u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,(R Z3975 u8 8),Z141,Z141⟩,⟨Z1140,(R (R Z4761 u8 8) u78 78),Z1140,Z1140⟩,⟨Z1983,(R Z5223 u79 79),Z1983,Z1983⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z6829 u34 34) u98 98),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z391,Z4115,Z391,Z391⟩,⟨Z1309,(R Z4906 u78 78),Z1309,Z1309⟩,⟨Z2224,(R Z5353 u20 20),Z2224,Z2224⟩,⟨(R u60 Z3067 60),Z7235,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4234 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1464 u124 124),Z5006,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3452,(R Z7666 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z930,Z4527,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6410 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,Z7797,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z4592 u103 103),Z1017,Z1017⟩,⟨Z1828,(R Z5142 u78 78),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,(R Z4015 u8 8),Z187,Z187⟩,⟨Z1181,(R (R Z4790 u8 8) u20 20),Z1181,Z1181⟩,⟨(R u120 Z2072 120),(R Z5256 u79 79),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2887 120),Z6956,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z472,(R Z4148 u78 78),Z472,Z472⟩,⟨Z1358,(R (R Z4929 u79 79) u103 103),Z1358,Z1358⟩,⟨Z2251,Z5438,Z2251,Z2251⟩,⟨(R Z3208 u125 125),Z7351,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4306 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z5049,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z6062 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z7709,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z4675,Z1038,Z1038⟩,⟨(R Z1866 u98 98),(R (R Z5170 u78 78) u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2678 u124 124),Z6606,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4056 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1229,(R (R Z4818 u8 8) u103 103),Z1229,Z1229⟩,⟨(R Z2158 u34 34),(R Z5280 u79 79),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2978,Z7115,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4170 u78 78),Z512,Z512⟩,⟨Z1407,Z4957,Z1407,Z1407⟩,⟨Z2281,Z5603,Z2281,Z2281⟩,⟨(R u120 Z3305 120),(R (R Z7522 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 Z783 16),Z4379,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1554 29),(R (R Z5075 u20 20) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,Z6142,Z2475,Z2475⟩,⟨Z3566,(R (R Z7741 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R Z4746 u8 8),Z1108,Z1108⟩,⟨(R Z1947 u34 34),(R (R Z5202 u20 20) u79 79),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u120 Z2774 120),Z6768,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨(R u120 Z1247 120),(R Z4857 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2198,(R Z5322 u20 20),Z2198,Z2198⟩,⟨Z3041,Z7154,Z3041,Z3041⟩⟩,⟨⟨(R Z560 u79 79),(R Z4210 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1441,Z4984,Z1441,Z1441⟩,⟨(R u45 Z2312 45),Z5710,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,Z7630,Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),Z4471,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1643,(R (R Z5094 u78 78) u103 103),Z1643,Z1643⟩,⟨(R u113 Z2510 113),Z6262,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,(R (R Z7760 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z3980 u8 8) u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1144,(R (R (R Z4768 u8 8) u20 20) u79 79),Z1144,Z1144⟩,⟨Z1996,(R Z5229 u79 79),Z1996,Z1996⟩,⟨(R u120 Z2868 120),(R Z6838 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4124 u78 78) u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R Z4910 u78 78),Z1322,Z1322⟩,⟨Z2235,(R (R Z5365 u20 20) u103 103),Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z7245,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4247 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1477 29),Z5014,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z5774,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,Z7685,Z3458,Z3458⟩⟩,⟨⟨Z936,Z4532,Z936,Z936⟩,⟨Z1772,(R Z5120 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,(R Z7814 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1838,(R (R Z5149 u78 78) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z192,(R Z4024 u8 8),Z192,Z192⟩,⟨Z1196,(R (R Z4797 u8 8) u20 20),Z1196,Z1196⟩,⟨(R u120 Z2076 120),(R Z5261 u79 79),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2891 120),(R (R Z6995 u34 34) u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z488,(R Z4154 u78 78),Z488,Z488⟩,⟨Z1368,(R Z4935 u79 79),Z1368,Z1368⟩,⟨(R u60 Z2256 60),Z5459,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7355 u34 34) u98 98),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5060 u78 78) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6082,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7716,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z4703,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u98 98),(R Z5178 u78 78),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2731 u125 125),Z6630,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z286,Z4064,Z286,Z286⟩,⟨(R u120 Z1234 120),(R Z4824 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2162 u34 34),(R Z5292 u79 79),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2990,Z7120,Z2990,Z2990⟩⟩,⟨⟨Z524,(R Z4183 u78 78),Z524,Z524⟩,⟨Z1411,Z4961,Z1411,Z1411⟩,⟨(R Z2291 u124 124),(R Z5625 u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3319,(R (R Z7528 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z790 16),(R Z4390 u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1565 29),(R (R Z5079 u20 20) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),Z6162,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,(R (R Z7745 u34 34) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1118,(R (R Z4753 u8 8) u78 78),Z1118,Z1118⟩,⟨Z1966,(R Z5211 u79 79),Z1966,Z1966⟩,⟨Z2779,Z6776,Z2779,Z2779⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4094,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z4868 u8 8) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,(R (R Z5332 u20 20) u103 103),Z2210,Z2210⟩,⟨(R Z3049 u124 124),Z7164,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4215 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1447,Z4991,Z1447,Z1447⟩,⟨(R u109 Z2317 109),Z5718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R (R Z7644 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z921,Z4514,Z921,Z921⟩,⟨(R Z1655 u80 80),(R Z5100 u78 78),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),(R Z6291 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7769,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z175,(R (R Z3986 u8 8) u20 20),Z175,Z175⟩,⟨Z1149,(R (R Z4773 u8 8) u79 79),Z1149,Z1149⟩,⟨Z2003,(R Z5237 u79 79),Z2003,Z2003⟩,⟨(R u120 Z2872 120),(R (R Z6842 u34 34) u98 98),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4132 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1335,(R Z4914 u78 78),Z1335,Z1335⟩,⟨Z2239,(R Z5371 u20 20),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7251 u34 34) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,(R Z4260 u20 20),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5022,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z5826 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R (R Z7689 u34 34) u98 98),Z3464,Z3464⟩⟩,⟨⟨Z967,Z4546,Z967,Z967⟩,⟨Z1800,(R Z5127 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6462,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,Z7830,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R Z7850 u64 64),(R u1 Z18 1)⟩,⟨Z979,(R Z4560 u103 103),Z979,Z979⟩,⟨(R Z1817 u103 103),(R Z5132 u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z180,(R Z3994 u8 8),Z180,Z180⟩,⟨Z1160,(R (R Z4778 u8 8) u79 79),Z1160,Z1160⟩,⟨Z2041,(R Z5245 u79 79),Z2041,Z2041⟩,⟨(R u120 Z2878 120),Z6849,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4140 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R Z4922 u79 79),Z1351,Z1351⟩,⟨Z2244,(R Z5398 u20 20),Z2244,Z2244⟩,⟨(R Z3182 u64 64),Z7275,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z605,(R Z4280 u20 20),Z605,Z605⟩,⟨(R u93 Z1493 93),(R Z5031 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z5915 u34 34) u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,(R (R (R Z7696 u34 34) u64 64) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1029,(R Z4644 u103 103),Z1029,Z1029⟩,⟨Z1851,(R Z5158 u78 78),Z1851,Z1851⟩,⟨Z2628,(R (R (R Z6567 u34 34) u64 64) u98 98),Z2628,Z2628⟩⟩,⟨⟨Z244,(R Z4042 u8 8),Z244,Z244⟩,⟨Z1203,(R Z4804 u8 8),Z1203,Z1203⟩,⟨(R u109 Z2110 109),(R (R Z5269 u79 79) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2942 u125 125),Z7028,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z501,(R (R Z4160 u78 78) u103 103),Z501,Z501⟩,⟨Z1381,(R Z4941 u20 20),Z1381,Z1381⟩,⟨Z2269,Z5532,Z2269,Z2269⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7380,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u16 Z684 16),Z4336,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2453 16),Z6118,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3545,(R Z7731 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R Z4737 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R (R Z5195 u20 20) u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2762 120),(R Z6670 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4074,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1240 120),(R Z4840 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2184 u98 98),(R Z5305 u79 79),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2995 u124 124),(R (R Z7130 u34 34) u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z536,(R Z4194 u79 79),Z536,Z536⟩,⟨(R u60 Z1420 60),Z4972,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z5658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R (R Z7589 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4440 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5086 u20 20) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6198,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3583,(R (R Z7750 u34 34) u98 98),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,(R (R Z4758 u8 8) u78 78),Z1134,Z1134⟩,⟨(R Z1975 u98 98),(R Z5217 u79 79),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2817 120),Z6820,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z385,Z4103,Z385,Z385⟩,⟨(R u93 Z1299 93),(R Z4896 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,(R Z5347 u20 20),Z2215,Z2215⟩,⟨(R u60 Z3061 60),Z7185,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4224 u79 79) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1461 u124 124),Z5003,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),(R Z5730 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,(R (R (R Z7651 u34 34) u64 64) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z927,(R Z4523 u103 103),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5109 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,(R Z7781 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4583,Z985,Z985⟩,⟨Z1825,(R Z5139 u78 78),Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6498,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z184,(R Z4006 u8 8),Z184,Z184⟩,⟨Z1172,(R (R Z4785 u8 8) u20 20),Z1172,Z1172⟩,⟨Z2069,(R Z5251 u79 79),Z2069,Z2069⟩,⟨(R u120 Z2884 120),Z6863,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z465,(R Z4145 u78 78),Z465,Z465⟩,⟨Z1355,(R Z4926 u79 79),Z1355,Z1355⟩,⟨(R u60 Z2248 60),(R Z5423 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3205 u125 125),(R Z7342 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4290 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5040,Z1500,Z1500⟩,⟨Z2382,Z6046,Z2382,Z2382⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,Z4656,Z1034,Z1034⟩,⟨Z1862,(R (R Z5165 u78 78) u103 103),Z1862,Z1862⟩,⟨(R u120 Z2666 120),(R Z6597 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z266,(R Z4052 u78 78),Z266,Z266⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4815 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R Z5275 u79 79),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),(R Z7106 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4166 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1395,(R Z4947 u20 20),Z1395,Z1395⟩,⟨Z2275,Z5593,Z2275,Z2275⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7395,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u16 Z778 16),Z4350,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1535 93),(R (R Z5071 u78 78) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,(R (R Z6130 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3553,(R (R Z7738 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,(R Z4742 u8 8),Z1096,Z1096⟩,⟨Z1940,(R (R Z5199 u20 20) u79 79),Z1940,Z1940⟩,⟨(R u120 Z2771 120),Z6757,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4079,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1244,(R Z4852 u8 8),Z1244,Z1244⟩,⟨(R Z2188 u98 98),(R Z5318 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3009 60),(R Z7144 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z547,(R Z4202 u79 79),Z547,Z547⟩,⟨(R u60 Z1432 60),Z4981,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),Z5693,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,(R (R (R Z7596 u34 34) u64 64) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1620 16),(R Z5091 u78 78),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2507 113),Z6246,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,(R (R Z7756 u34 34) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z3976 u8 8),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1141,(R (R Z4762 u8 8) u78 78),Z1141,Z1141⟩,⟨Z1984,(R Z5224 u79 79),Z1984,Z1984⟩,⟨(R u127 Z2828 127),Z6831,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z392,Z4116,Z392,Z392⟩,⟨Z1310,(R Z4907 u78 78),Z1310,Z1310⟩,⟨Z2225,(R Z5358 u20 20),Z2225,Z2225⟩,⟨(R u60 Z3068 60),(R Z7237 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4235 u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1465 u124 124),Z5007,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2330 45),Z5741,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,Z7669,Z3454,Z3454⟩⟩,⟨⟨Z932,Z4528,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,Z7805,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z4595,Z1018,Z1018⟩,⟨Z1835,(R Z5143 u78 78),Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,(R Z4016 u8 8),Z189,Z189⟩,⟨Z1186,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1186,Z1186⟩,⟨(R u120 Z2073 120),(R Z5258 u79 79),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2888 120),Z6979,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z475,(R Z4150 u78 78),Z475,Z475⟩,⟨Z1359,(R Z4930 u79 79),Z1359,Z1359⟩,⟨(R u60 Z2252 60),Z5449,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3209 u125 125),(R Z7352 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4308 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5057 u20 20) u78 78) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),Z6066,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3528,(R Z7711 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,Z4676,Z1040,Z1040⟩,⟨(R Z1867 u98 98),(R Z5172 u78 78),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2682 49),(R Z6625 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4058 u20 20),Z276,Z276⟩,⟨Z1230,(R Z4819 u8 8),Z1230,Z1230⟩,⟨Z2159,(R Z5283 u79 79),Z2159,Z2159⟩,⟨Z2979,(R Z7117 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z518,(R Z4171 u78 78),Z518,Z518⟩,⟨Z1408,(R Z4958 u103 103),Z1408,Z1408⟩,⟨Z2283,Z5606,Z2283,Z2283⟩,⟨Z3306,(R (R Z7523 u34 34) u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z784 16),Z4380,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1555 29),(R (R Z5076 u20 20) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,Z6146,Z2478,Z2478⟩,⟨Z3569,(R (R Z7742 u34 34) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R Z4749 u8 8),Z1111,Z1111⟩,⟨Z1948,(R (R Z5203 u20 20) u79 79),Z1948,Z1948⟩,⟨(R u120 Z2775 120),Z6770,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4087,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1254,(R (R Z4860 u8 8) u103 103),Z1254,Z1254⟩,⟨Z2204,(R Z5329 u20 20),Z2204,Z2204⟩,⟨(R u127 Z3042 127),Z7155,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4211 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1442,Z4985,Z1442,Z1442⟩,⟨(R u109 Z2313 109),Z5711,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3361,(R Z7631 u64 64),Z3361,Z3361⟩⟩,⟨⟨(R Z906 u20 20),Z4472,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1645,(R Z5095 u78 78),Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6266,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,(R (R Z7764 u34 34) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z172,(R (R Z3982 u8 8) u79 79),Z172,Z172⟩,⟨Z1145,(R (R Z4769 u8 8) u79 79),Z1145,Z1145⟩,⟨Z1998,(R Z5230 u79 79),Z1998,Z1998⟩,⟨(R u120 Z2869 120),(R (R Z6839 u34 34) u98 98),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z402,(R (R Z4126 u20 20) u78 78),Z402,Z402⟩,⟨Z1327,(R Z4911 u78 78),Z1327,Z1327⟩,⟨Z2236,(R Z5366 u20 20),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7248 u34 34) u98 98),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4254 u20 20),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1483 29),Z5016,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z5777,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7686 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z957 u20 20),Z4534,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,(R Z5121 u78 78),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R Z7816 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4615,Z1023,Z1023⟩,⟨(R Z1840 u34 34),(R Z5150 u78 78),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2614 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z193,(R Z4027 u8 8),Z193,Z193⟩,⟨Z1197,(R Z4799 u8 8),Z1197,Z1197⟩,⟨(R Z2078 u103 103),(R Z5262 u79 79),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2892 120),(R (R Z6998 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z489,(R Z4155 u78 78),Z489,Z489⟩,⟨Z1369,(R Z4937 u20 20),Z1369,Z1369⟩,⟨(R u60 Z2258 60),(R Z5483 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7356 u34 34) u98 98),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4322,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5061 u78 78) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6086,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3538,Z7720,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z4733 u8 8) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5181 u78 78),Z1871,Z1871⟩,⟨Z2734,(R Z6649 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z289,Z4066,Z289,Z289⟩,⟨Z1235,(R Z4829 u8 8),Z1235,Z1235⟩,⟨Z2166,(R Z5293 u79 79),Z2166,Z2166⟩,⟨Z2991,Z7124,Z2991,Z2991⟩⟩,⟨⟨Z531,(R Z4184 u78 78),Z531,Z531⟩,⟨Z1412,Z4964,Z1412,Z1412⟩,⟨(R Z2292 u124 124),Z5633,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3320,(R Z7565 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z793 16),(R Z4392 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5080 u20 20) u78 78) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),(R Z6166 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,(R (R Z7746 u34 34) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,(R (R Z4754 u8 8) u78 78),Z1119,Z1119⟩,⟨(R Z1971 u98 98),(R Z5212 u79 79),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2785,(R Z6805 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4095,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1286 93),(R Z4869 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z5335 u20 20),Z2211,Z2211⟩,⟨(R u60 Z3054 60),(R Z7169 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z565,(R Z4216 u79 79),Z565,Z565⟩,⟨Z1450,Z4992,Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z5719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,(R (R Z7645 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z922,Z4515,Z922,Z922⟩,⟨(R Z1656 u80 80),(R Z5102 u78 78),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,Z7770,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z176,(R (R Z3988 u8 8) u20 20),Z176,Z176⟩,⟨Z1152,(R (R Z4774 u8 8) u79 79),Z1152,Z1152⟩,⟨Z2030,(R Z5238 u79 79),Z2030,Z2030⟩,⟨(R u120 Z2873 120),(R (R Z6845 u34 34) u98 98),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4134 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R Z4915 u78 78),Z1342,Z1342⟩,⟨Z2240,(R Z5376 u20 20),Z2240,Z2240⟩,⟨Z3158,(R (R Z7254 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z595,(R Z4262 u20 20),Z595,Z595⟩,⟨(R u93 Z1487 93),Z5023,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z5838,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,(R (R Z7690 u34 34) u98 98),Z3465,Z3465⟩⟩,⟨⟨Z968,Z4547,Z968,Z968⟩,⟨(R Z1812 u103 103),(R Z5128 u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z6466,Z2575,Z2575⟩,⟨Z3686,(R Z7831 u64 64),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27926 ok27926)
