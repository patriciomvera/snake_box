import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 936857583271673864) (lf 57349)) (node (lf 8117414155484147122316) (lf 1008906383028650038) (lf 828753594659766310) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 864791195288076342) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 108862054187022) (lf 16980353229) (lf 16980353229))) (node (node (lf 1188989885655097350) (lf 3473749) (lf 9002749776382260445198) (lf 1188989885655097350)) (node (lf 127005875364007) (lf 15033172003) (lf 8707908145663846449220) (lf 127005875364007)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 13288824864) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 9003074038853966594068) (lf 14161191059)) (node (lf 1071961176664260774) (lf 8265006119719660945432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 123157516910646) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 135248185573424) (lf 1990771) (lf 1990771))) (node (node (lf 7895918115861830975622) (lf 100066833752118) (lf 882806686598234144) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 107762542403652) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054572732) (lf 1130534362850115672) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3260721) (lf 7231790286609372577804) (lf 1597579)) (node (lf 18144022470681) (lf 1008911876090257472) (lf 8707908129171172032550) (lf 18144022470681)) (node (lf 12953575583) (lf 1376328) (lf 12953575583) (lf 12953575583)) (node (lf 6510288929) (lf 1130494775867523092) (lf 6510288929) (lf 6510288929))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 891795199523733524) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 85772107743256) (lf 1108015263993741420) (lf 828755251310133384)) (node (lf 1679437) (lf 138550143057966) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 828752501791981604) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 864776894858919964) (lf 9076536757075279380502) (lf 117108257235091)) (node (lf 12282388627) (lf 138548666662936) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 12885540928) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664461525) (lf 108864805756996) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188949) (lf 878300894926897196) (lf 129755660517408) (lf 31338296188949)) (node (lf 106115288719529) (lf 6715398556030482104350) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905638552) (lf 108862054137864) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 1130538762238869612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 9002758782482003574796) (lf 10000343173)) (node (lf 1368227) (lf 589891) (lf 1108015258624950320) (lf 1368227)) (node (lf 12953551032) (lf 7527082324569524437036) (lf 12953551032) (lf 12953551032)) (node (lf 106994141370981130044981282) (lf 1071941933398343700) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 3449251) (lf 1098959680723746836) (lf 112711552966797)) (node (lf 26941055131661) (lf 1008898685709058072) (lf 9076897092324469669996) (lf 26941055131661)) (node (lf 130306155323589) (lf 12080185396) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 108862792491046) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309074) (lf 1134992876326379548) (lf 1107994370051588118) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 954855490448949276) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 1008922871206674504) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 1107993270875504708) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 11543273516) (lf 891803996690628644) (lf 101715094462601)) (node (lf 1007667) (lf 7896071241543333707806) (lf 1007667) (lf 1007667)) (node (lf 1810643) (lf 698139315498287116) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 675614713043927048) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 9002677718788222386190) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 138546787237955) (lf 936857587298205764) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 774708756306296856) (lf 891820488291549204) (lf 783713206178758790)) (node (lf 130304812884109) (lf 6715425574329711493144) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 7527136373262611120182) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 101163324604464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421443301523) (lf 918841536971112478) (lf 1098968476816801824) (lf 87421443301523)) (node (lf 65424767508503) (lf 7527136358968959959068) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 963886874261880910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 972891879123910736) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286299) (lf 98966985834548) (lf 1062958374717325348) (lf 1286299)) (node (lf 2056363) (lf 123155906297886) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1062934733606715404) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 891802895299936264) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1098987169857306632) (lf 77978150488493595035746308)) (node (lf 52228882882575) (lf 12214362166) (lf 7969822193439333613606) (lf 52228882882575)) (node (lf 12684992669) (lf 918839888374759488) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 972862741193359374) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325703) (lf 3408215) (lf 936857583674327054) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 16912769148) (lf 1062963874557165648) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 918829986596061230) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 114357464334368) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 13087473688) (lf 82466593570838) (lf 29139004465171)) (node (lf 8781505959233624260750) (lf 954846689523990552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 954868679756546112) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 108864000450616) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 112163273637964) (lf 1062950674377408544) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 138548935098396) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 698139315229851656) (lf 5973385289) (lf 5973385289)) (node (lf 1024065) (lf 1062977065811017832) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1089541) (lf 3391797) (lf 76969035431948) (lf 1089541)) (node (lf 53328528793625) (lf 12886237248) (lf 936849882931986480) (lf 53328528793625)) (node (lf 1581121) (lf 1376334) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 828743703551475732) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 9002686729286012026900) (lf 9887797112474035109892)) (node (lf 1044936279962468488) (lf 7084261376612771282968) (lf 8707836094666878156880) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 936838892849070116) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 918820090991370268) (lf 108861717872662) (lf 86321931657349)) (node (lf 29140480991253) (lf 7084261378811794538524) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 116561118134336) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 1130517868833275972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846101) (lf 94568939323436) (lf 1062963868517138464) (lf 48932092846101)) (node (lf 106115288703129) (lf 7084360459103108497438) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866671256) (lf 972862740790706184) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227913) (lf 1130538762373087342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781478918390379118604) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 954875276826345539) (lf 9076680890955053170744) (lf 10773132750418740527108)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750407) (lf 3416479) (lf 8707601874500905631764) (lf 25840603750407)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 12080234548) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944442740780) (lf 972868789379727398) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1237015) (lf 92369916772382) (lf 8707836062781040951318) (lf 1237015)) (node (lf 134702591025317) (lf 783712101901647900) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 1135024762163740744) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986913369) (lf 118760544624728) (lf 7986913369) (lf 7986913369))) (node (node (lf 119307280490633) (lf 95668450951214) (lf 936838887815643172) (lf 119307280490633)) (node (lf 1548467) (lf 954849988058873886) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 738675560435449868) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 7969669054559328321544) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 78068547059726) (lf 13355786375)) (node (lf 10846928735012479320070) (lf 1008922871206674499) (lf 1071965576119566404) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 7084360467899201519662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1130534358420930582) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026907785) (lf 810737553325326360) (lf 936857584076980244) (lf 14026907785)) (node (lf 1062952877763674252) (lf 810731501045317656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791076940) (lf 963870381587365942) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040943791) (lf 13288824880) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 1008893184392585246) (lf 972868784883023904) (lf 100615985504407)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 15033172046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 1062963871671484496) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286173) (lf 954862087988478004) (lf 7969930278730879074340) (lf 1286173)) (node (lf 4362575925) (lf 918828893258481708) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1107970729880502284) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 891803994811580424) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 8707800026287440527368) (lf 1335429)) (node (lf 86441664369572614550798350) (lf 918839888039215168) (lf 936857585284939814) (lf 86441664369572614550798350)) (node (lf 4362592311) (lf 1135012670488936512) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815))) (node (node (lf 11342651529) (lf 3539287) (lf 1098987170259959822) (lf 11342651529)) (node (lf 128104447402149) (lf 756690509505986584) (lf 1044953874094162008) (lf 128104447402149)) (node (lf 12101460473106039078920) (lf 1135002771931070510) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449927719) (lf 129752774836256) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 107213659275292) (lf 936831191234117654) (lf 46732801155093)) (node (lf 167130062790702) (lf 112160387203096) (lf 167130062790702) (lf 167130062790702)) (node (lf 102762089264516544363790356) (lf 12885491776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679221) (lf 1130522266074546232) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759301653) (lf 138549740724348) (lf 936856480001851424) (lf 31337759301653)) (node (lf 35737953542169) (lf 864783498035593246) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 738675560167014408) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 1130537662458789992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 972854491231813644) (lf 4630585349)) (node (lf 53330676293661) (lf 10939383880) (lf 114362497499184) (lf 53330676293661)) (node (lf 4362543137) (lf 1135024765116842070) (lf 4362543137) (lf 4362543137)) (node (lf 123709958095056) (lf 936833944576983060) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13758472331) (lf 3195245) (lf 828743699054985236) (lf 13758472331)) (node (lf 11745468587) (lf 7822131139562495524888) (lf 9076897076931306881104) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 7822284277342989189172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 1062939682415673380) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108257235077) (lf 954852741669879836) (lf 891820488425766934) (lf 117108257235077)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 94568939372588) (lf 1044953867785797664) (lf 48932092846089)) (node (lf 864792845495992472) (lf 98966650126366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 1062934733338279944) (lf 1007709) (lf 1007709)) (node (lf 3490059) (lf 8707502788712033533960) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 1098987170125742092) (lf 13221798021)) (node (lf 99517413531813) (lf 1008918479804039244) (lf 1062958376059502648) (lf 99517413531813)) (node (lf 1728707) (lf 918828887084433452) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 828744803063103510) (lf 1892547) (lf 1892547))) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 108861583654932) (lf 9961593105864873598982)) (node (lf 90671650296583557193433100) (lf 8264916047727113371672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 116560312827956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 1062940781927301158) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447000599) (lf 878296495940796446) (lf 9076861016248450646038) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 810733699665920028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 16912449608) (lf 135804653084887) (lf 135804653084887)) (node (lf 974905) (lf 129755660902508) (lf 974905) (lf 974905))) (node (node (lf 972861642219094152) (lf 1008901980485607470) (lf 891820489365291044) (lf 972861642219094152)) (node (lf 1564851) (lf 9298077834343338311710) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 828747552983023628) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 74770012176392) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 1107963581577822222) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 14228414548) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 126458200121538) (lf 98967723868206) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 90168208162848) (lf 7852564517) (lf 7852564517))) (node (node (lf 13959807116) (lf 878307490654584856) (lf 1107994369917370388) (lf 13959807116)) (node (lf 26941189316623) (lf 7527091320773662916632) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 9298077847537477845046) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 118757658394672) (lf 16040960209) (lf 16040960209))) (node (node (lf 118209782161559) (lf 10940039198) (lf 107756703318048) (lf 118209782161559)) (node (lf 101717107859607) (lf 1008892084880998428) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 117661971955796) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 1130537660848177232) (lf 2056435) (lf 2056435))) (node (node (lf 85837127537679366701088780) (lf 1135006073083625524) (lf 9002947946860493013028) (lf 85837127537679366701088780)) (node (lf 4094074909) (lf 95668786544686) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 85221680873486) (lf 8389369885) (lf 8389369885)) (node (lf 3178785) (lf 1107960283043069960) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 9003074032256896827400) (lf 1335431)) (node (lf 999886538786652302) (lf 954868685058244672) (lf 8707800042780114944038) (lf 999886538786652302)) (node (lf 4228309023) (lf 116559507521608) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130538755930636302) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3490139) (lf 8781623034677966864398) (lf 9597722763)) (node (lf 101716168319113) (lf 702645109585575960) (lf 1108004268877463640) (lf 101716168319113)) (node (lf 7181279307) (lf 8265096203806836424750) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 135250333057056) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 810737553593761820) (lf 6789140491931134230550) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 116558433779736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530437) (lf 112163071557696) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 1130534360702631992) (lf 7852433461) (lf 7852433461))) (node (node (lf 48930482233367) (lf 783720904101576748) (lf 1107993268392067104) (lf 48930482233367)) (node (lf 11511056563710617616408) (lf 6641602572536254922782) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311441764505) (lf 828747552714588168) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 1130537662727225452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 7674584201973245181964) (lf 2483200005)) (node (lf 303139) (lf 123151745351747) (lf 134153707094064) (lf 303139)) (node (lf 106115624304824) (lf 6641611587432091074604) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 1130522263658627092) (lf 876645) (lf 876645))) (node (node (lf 11611119757) (lf 3285391) (lf 972858889278324756) (lf 11611119757)) (node (lf 15772016811) (lf 783718704340123672) (lf 9076897081329353392216) (lf 15772016811)) (node (lf 130305886871749) (lf 918833285130944564) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 91269867372582) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 1008895937198424092) (lf 936857584211197974) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 774711505353801756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 1135019264605519944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259798) (lf 1071964473856475204) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84628054252200188107194376) (lf 1008900880973979692) (lf 1108013059601661984) (lf 84628054252200188107194376)) (node (lf 1007677) (lf 100066161770526) (lf 1007677) (lf 1007677)) (node (lf 1007699) (lf 1130537656016338952) (lf 1007699) (lf 1007699)) (node (lf 3293453) (lf 891794099206782984) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 9003056020057410568204) (lf 1543577607)) (node (lf 125905424130181) (lf 13690830915) (lf 9002947957855609290808) (lf 125905424130181)) (node (lf 46734143692805) (lf 8265060173910305767468) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 108862054252566) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 878287699444989976) (lf 891813891221684244) (lf 11745222791)) (node (lf 130303739125925) (lf 7084333434206809341976) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423588720623630) (lf 9298167918430513791028) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980484269) (lf 1130537658029604902) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517438318590189256710) (lf 878307491057238046) (lf 882795691481792544) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 98966515908636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 9298122895628379537484) (lf 135804116164807) (lf 135804116164807)) (node (lf 958553) (lf 134153707413620) (lf 958553) (lf 958553))) (node (node (lf 1269787) (lf 819754099167117364) (lf 9002893903664964468772) (lf 1269787)) (node (lf 1466539) (lf 9298113863140357341214) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 936833944040112140) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 972852292208558088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188963496369373188) (lf 3342675) (lf 891802895702589454) (lf 1188963496369373188)) (node (lf 100616656707719) (lf 14362001475) (lf 8560262135479863541828) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 8264961095818015064110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 101165472088096) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 954852741401444376) (lf 8707836061681529323540) (lf 1543675923)) (node (lf 34637770711055) (lf 864774696171208728) (lf 34637770711055) (lf 34637770711055)) (node (lf 102158438002440724053245970) (lf 8265096208204882935862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130857723298000) (lf 129752774836272) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 100615985488007) (lf 107213927809068) (lf 129749620228128) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7822338307344378200092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 9298167937122211463254) (lf 6510288983) (lf 6510288983)) (node (lf 114852565098911132447113276) (lf 1130531064315183192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 846763051944411276) (lf 13087703092) (lf 9003056033251550101540) (lf 846763051944411276)) (node (lf 8389107741) (lf 98967321378868) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 85221681004558) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 7674728314962298044424) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 972886380290703368) (lf 90117)) (node (lf 1302559) (lf 1008906378532118582) (lf 972868784883105830) (lf 1302559)) (node (lf 12685058221) (lf 100066833006646) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 138001998004238) (lf 14832738461) (lf 14832738461))) (node (node (lf 1188989885655097348) (lf 3490133) (lf 9076536752677232869390) (lf 1188989885655097348)) (node (lf 6715398561535624495238) (lf 15033720928) (lf 9076861041537218084932) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 8265006131814288850990) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 13288562720) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 1134996726496591896) (lf 9076861015148939018260) (lf 14161207443)) (node (lf 1071952929991475342) (lf 9298023787849274884120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 138550679928886) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 138005219033136) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 105564391891008) (lf 108863999639584) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 698134917183275016) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548160517701820) (lf 1130537661385048152) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3309873) (lf 891794099475218444) (lf 1335443)) (node (lf 35736342749213) (lf 1008913531800387648) (lf 9076861025044543668262) (lf 35736342749213)) (node (lf 12819292335) (lf 13691584588) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 85222083657748) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3514795) (lf 7674521155976508391444) (lf 1155085)) (node (lf 1044936279962468516) (lf 756691609017630744) (lf 1108016363505369198) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 882795697320525860) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 878307490923020316) (lf 747680004737122326) (lf 99516339626131)) (node (lf 16308953267) (lf 756691609286066204) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 7896161332227578953792) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 108864805494852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48930482233365) (lf 819749701120606252) (lf 134153707094048) (lf 48930482233365)) (node (lf 106115288719513) (lf 783713201815928862) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638552) (lf 138001997955080) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 1099009161364930670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 828739301008605196) (lf 11074084997)) (node (lf 1400995) (lf 1597512) (lf 891820490707468344) (lf 1400995)) (node (lf 1597507) (lf 98967589650476) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 1107966880112705556) (lf 7527046286980775231620)) (node (lf 59926672416811) (lf 11275534360) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 7822338320538517733428) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 138001998200870) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230218758660702340) (lf 10940022812) (lf 8707800033984021921814) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 11275567132) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856315822162) (lf 1135023662652096584) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1112522164304265398) (lf 1130538759554515012) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 13087637548) (lf 7674593222366639472676) (lf 119307280507017)) (node (lf 1007659) (lf 8265006123018195828766) (lf 1007659) (lf 1007659)) (node (lf 1810635) (lf 698140415009931276) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 6051207670890045292552) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 675618011578810382) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 639043) (lf 972886384317235268) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 117659287601196) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722761) (lf 878296495538143256) (lf 7969876226739257507860) (lf 9597722761)) (node (lf 846771849111306380) (lf 7084360455804573614104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 7822284278442500816950) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 138001057775664) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 89620801503262) (lf 1107975676205760544) (lf 100615582834835)) (node (lf 30239992635415) (lf 864776895597117468) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1008922871206674510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 860249) (lf 1130522267685158992) (lf 860249) (lf 860249))) (node (node (lf 1302683) (lf 107214463893556) (lf 1071965573972082724) (lf 1302683)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 1071941932861472780) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 7674584199774221926408) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1107994369112064008) (lf 1106053)) (node (lf 86440483642843358226989070) (lf 13087719478) (lf 9076626837863919976486) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 954868685393788992) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1130522263255973902) (lf 6510338127) (lf 6510338127))) (node (node (lf 10268778629) (lf 3424599) (lf 972886380693356558) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 1071971073811923024) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 95662746697774) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 118755510911008) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 734173611149213724) (lf 828744798566613014) (lf 29139004497941)) (node (lf 35737416622125) (lf 1008889885857742872) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 963875879145504832) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 138001998348344) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 116559508168788) (lf 1098979471933243424) (lf 1253401)) (node (lf 3825655861) (lf 774711505488019486) (lf 3825655861) (lf 3825655861)) (node (lf 48933972287513) (lf 698140414741495816) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389402689) (lf 1130533264412213352) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 872488965) (lf 3424565) (lf 828739301008474124) (lf 872488965)) (node (lf 53330676293663) (lf 12885450816) (lf 1107986671322202160) (lf 53330676293663)) (node (lf 4362575921) (lf 1008922876038611028) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 882790749048438804) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 738671705165398036) (lf 9887797121270128132100)) (node (lf 1044936279962452104) (lf 711652308840333336) (lf 8707908152260916215888) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 864790089333997620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 1130517866685792292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 918841536836894748) (lf 1107967979624464406) (lf 99516339658901)) (node (lf 64324987412517) (lf 711654507863588892) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 8265105220901695832128) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 972885282054144068) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31338296188937) (lf 107213927022636) (lf 1071971067906097184) (lf 31338296188937)) (node (lf 101716973658265) (lf 810734799177547806) (lf 101716973658265) (lf 101716973658265)) (node (lf 778333) (lf 1130522262853320712) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 1130538762775740532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 972886380559138828) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 954875284275494988) (lf 936857586492899384) (lf 10773348927599370608674)) (node (lf 1614019) (lf 864785691287486508) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 747682760361295894) (lf 1876131) (lf 1876131))) (node (node (lf 43433863667727) (lf 3441021) (lf 9002749779680795328532) (lf 43433863667727)) (node (lf 59926672416805) (lf 774702703623634968) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 7896161325630509187124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484331) (lf 1130522264866586662) (lf 16980484331) (lf 16980484331))) (node (node (lf 17044108140563) (lf 107213659291678) (lf 9076770944255903072278) (lf 17044108140563)) (node (lf 134702591025301) (lf 9297942725255005323292) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856315822102) (lf 14362001480) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 7986913337) (lf 138003206422616) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 918829986595848227) (lf 1098968476816900132) (lf 119309428007061)) (node (lf 1548459) (lf 963857187447832606) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 747682759690207244) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 8707538817509052563464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 828740400520101902) (lf 10134610055)) (node (lf 10847144912193109418018) (lf 1008922877850550356) (lf 1098987173883838532) (lf 10847144912193109418018)) (node (lf 1026937276495052932) (lf 810743595270570030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1130537656955863062) (lf 7315693637) (lf 7315693637))) (node (node (lf 9530605704) (lf 878300893584719896) (lf 972886381096009748) (lf 9530605704)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791076936) (lf 1008906378532159542) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040911023) (lf 16845946928) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 1008913529518686238) (lf 1071947978161569824) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 105563585773596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 16912449614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 1071971070926241872) (lf 1024123) (lf 1024123))) (node (node (lf 18143888187405) (lf 963869287243235380) (lf 8560226089090658467876) (lf 18143888187405)) (node (lf 4362575917) (lf 11544100908) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 698139315632504846) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 8707610875103090622472) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 8781587002582412951560) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 918839882200670272) (lf 972886382303969318) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 12886278208) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1071941932995690510) (lf 6375989279) (lf 6375989279))) (node (node (lf 756688309476966532) (lf 3359067) (lf 1107994369514717198) (lf 756688309476966532)) (node (lf 101716168335497) (lf 6420169582758764707864) (lf 1062968272603676760) (lf 101716168335497)) (node (lf 12101532535098123517960) (lf 112161863598126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798631) (lf 129750627352608) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 972859988789952534) (lf 29139004465157)) (node (lf 167130062790700) (lf 10201186328) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762974726248130400632852) (lf 918839882334961728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 1130531062167699512) (lf 8389566549) (lf 8389566549))) (node (node (lf 48929945346069) (lf 1376419) (lf 972885277557686304) (lf 48929945346069)) (node (lf 4362543157) (lf 92369580523550) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 747682759421771784) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 1130538761970434152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1062926485121400844) (lf 1409392645)) (node (lf 53330676293657) (lf 13086867528) (lf 118760544075824) (lf 53330676293657)) (node (lf 4362477601) (lf 14362673238) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062288) (lf 936830094608564244) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10537246853) (lf 3244397) (lf 882786895388737556) (lf 10537246853)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 9003056061838852423768) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 954848888547205148) (lf 8707745990788493377558) (lf 117110136316053)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 138551351017536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 1130531062973005892) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 107213927071788) (lf 1062968266563715104) (lf 84628054252200188107210772)) (node (lf 833265998702641304) (lf 819741998432305182) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761883) (lf 1130533257969762312) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 5534689829625983565832) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 1107994369380499468) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 1135019264605519939) (lf 1071965575314260024) (lf 95119098552453)) (node (lf 1613893) (lf 1008900880974020652) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1130504671606538262) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 3383707) (lf 1044916484390125588) (lf 10671480971)) (node (lf 90673421238059478307651620) (lf 94568200896536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1071947981182058534) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 9076897045045469675542) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 7527082315773431414812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 13690847308) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815065) (lf 138004548599916) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850667668) (lf 11677319203) (lf 7674728330355460833316) (lf 972878684850667668)) (node (lf 1564843) (lf 112160789856286) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 828737101985218568) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 738668407435853838) (lf 13355901063)) (node (lf 100617059377319) (lf 14227767363) (lf 8707800059272789360708) (lf 100617059377319)) (node (lf 117661100425350) (lf 7084369475098456277038) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 91269867290656) (lf 6778560549) (lf 6778560549))) (node (node (lf 13959807112) (lf 107212584845336) (lf 7969930269934786052116) (lf 13959807112)) (node (lf 61026184060967) (lf 819738700300075032) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712333) (lf 112162400469046) (lf 1712333) (lf 1712333)) (node (lf 16040927441) (lf 138003205521456) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985488019) (lf 10603749406) (lf 13287948320) (lf 100615985488019)) (node (lf 135802102669479) (lf 1134992876326420508) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 9298167936022699835476) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 1107999867945271376) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663781805736280084) (lf 1135006070465912884) (lf 9076734923155465437220) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 1008901985317683246) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 738675560569667598) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 891813890416377864) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 9076861008551869251592) (lf 1597575)) (node (lf 999903581552459926) (lf 954868679756505152) (lf 8707836071577133973542) (lf 999903581552459926)) (node (lf 4228243487) (lf 117659019165768) (lf 4228243487) (lf 4228243487)) (node (lf 123160269340830) (lf 698140415546802196) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 11476770955) (lf 3318163) (lf 9076861011850404134926) (lf 11476770955)) (node (lf 128105521160357) (lf 7526974227183351070744) (lf 1062977068696698984) (lf 128105521160357)) (node (lf 15772262603) (lf 116559910174766) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 138005219033120) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371454885892) (lf 878300893853155356) (lf 891802896239460374) (lf 83418980840616371454885892)) (node (lf 12282405043) (lf 8265105198911463276568) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 954868679756595264) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 1130537659237564472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 783720897659125804) (lf 114362497499168) (lf 31337759301641)) (node (lf 106115288719541) (lf 7527046288075924013086) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1130504670667014152) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 1108015258624950299) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 8707601870102859120652) (lf 4630683653)) (node (lf 319523) (lf 123158389325896) (lf 135253218738224) (lf 319523)) (node (lf 106115624304824) (lf 783720897994670124) (lf 106115624304824) (lf 106115624304824)) (node (lf 827459) (lf 1044920335634071572) (lf 827459) (lf 827459))) (node (node (lf 13758603405) (lf 3309935) (lf 1044916484389994516) (lf 13758603405)) (node (lf 8633859947400709554314) (lf 810740302104395800) (lf 9076861061328427384936) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 954862082686779444) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1130504672680280102) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 1008892084880957468) (lf 972886381230227478) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 783718704608559132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 13690830920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 1130534361507938372) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 1135001675037114412) (lf 1108015258624950304) (lf 84122774184073)) (node (lf 516147) (lf 864777994706092062) (lf 516147) (lf 516147)) (node (lf 679963) (lf 1107970729612066824) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 7969660047360073564168) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9003074034455920082956) (lf 2617319431)) (node (lf 99517413499013) (lf 13691805772) (lf 9076734934150581715000) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 138001998069782) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 734173610880778264) (lf 7674674278363839266836) (lf 11745353871)) (node (lf 130303739125901) (lf 783709902878392344) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 123157382692916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 1107976778201088038) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546404981246148614) (lf 86866250981406) (lf 108862657298464) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 117661435084876) (lf 118211661586583) (lf 118211661586583)) (node (lf 958521) (lf 138005085470836) (lf 958521) (lf 958521))) (node (node (lf 237595) (lf 864790095440904244) (lf 936857585150722084) (lf 237595)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 972862741059141644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 1062924286098145288) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 7674584203072756809742) (lf 9740205143286557491204)) (node (lf 127005875314855) (lf 14362894422) (lf 8707836088069808390212) (lf 127005875314855)) (node (lf 48933703852101) (lf 9297978763947629002798) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 101163324604448) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422740499) (lf 963859940656201752) (lf 8707908119275567382548) (lf 3422740499)) (node (lf 61026049777679) (lf 864774696573861912) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 116560447045686) (lf 14430150867) (lf 14430150867)) (node (lf 15973843152) (lf 130852286480432) (lf 15973843152) (lf 15973843152))) (node (node (lf 118208171532423) (lf 95668787241006) (lf 130849266073632) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 112160655638556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 123159664394326) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664527037) (lf 1062968269717995608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990878240020267148) (lf 864791194952532022) (lf 9003074047650059616292) (lf 990878240020267148)) (node (lf 12953559221) (lf 954862088324022324) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1130504671069667342) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 7969876220142187741192) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1044943974328762376) (lf 155653)) (node (lf 18144022421519) (lf 1135007169977540662) (lf 1107976775717486630) (lf 18144022421519)) (node (lf 12685058205) (lf 12215189558) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 936833944174329870) (lf 16980353181) (lf 16980353181))) (node (node (lf 10268778631) (lf 3539285) (lf 7969741115451901263886) (lf 10268778631)) (node (lf 8486322024707362447522) (lf 15033172035) (lf 972891882009591888) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 9298023799943902789678) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 16845946912) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 9076897043945958047764) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 105563317338136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 918839882200711232) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 882806692436803640) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 107215269986368) (lf 936849882931986464) (lf 7896026202252887867526)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 698136016694919176) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 1108004263844298840) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3162419) (lf 8707529812508821061644) (lf 1597587)) (node (lf 53328528793629) (lf 1135012667535679552) (lf 882806686598234160) (lf 53328528793629)) (node (lf 12819292319) (lf 116559507521614) (lf 12819292319) (lf 12819292319)) (node (lf 106389051217826615441096736) (lf 137998641790996) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 42334217805837) (lf 3342691) (lf 7969669061156398088212) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 6346391613663047041048) (lf 1108019662040252532) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 7527091336166825705524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 108862658273316) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 85766739353628) (lf 6789149499130388987926) (lf 117108525670547)) (node (lf 16308920467) (lf 6420178592157042720796) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 8265096213702441074752) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 138001998446660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 864785690951942188) (lf 135253218738208) (lf 31337759285257)) (node (lf 101717107875993) (lf 9297942726354516951070) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311374647448) (lf 936833943771676680) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 1130537662861443182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 1098955282677366796) (lf 13221568645)) (node (lf 1466531) (lf 112161125417036) (lf 7674728341350577111096) (lf 1466531)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1098963531162615828) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3219847) (lf 891802896105242644) (lf 1171471)) (node (lf 24741897609229) (lf 6420241640352802766872) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 112162266251316) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590572) (lf 936839992360697894) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 9002947939163911618582) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 7527046286976412385308) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617996333166656897046) (lf 14227767368) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 974965) (lf 114362498113616) (lf 974965) (lf 974965))) (node (node (lf 119309428007063) (lf 864786796906020910) (lf 9002758795676143108132) (lf 119309428007063)) (node (lf 94905178124558540946620442) (lf 105563719991326) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 85221546655756) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 675614714117668872) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 6051207674188580175886) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1597518) (lf 1044943978355294276) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 123156845821996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852597349) (lf 1062934734277804054) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026924173) (lf 783715955561054232) (lf 8707745989688981749780) (lf 14026924173)) (node (lf 1062952877763674276) (lf 810731500642664472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 107762541953072) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118207768879251) (lf 954849988058832926) (lf 91262686642208) (lf 118207768879251)) (node (lf 65424633258023) (lf 7822284264148849655836) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 14227767374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 860217) (lf 1044949473161969744) (lf 860217) (lf 860217))) (node (node (lf 1269907) (lf 918833290969448500) (lf 1098987171736354852) (lf 1269907)) (node (lf 9224227824150015983770) (lf 783720904437121068) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 1098963530625744908) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 8707601867903835865096) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7969930263337716285448) (lf 1138821)) (node (lf 86441664234464075638292494) (lf 105564055601216) (lf 891820489499508774) (lf 86441664234464075638292494)) (node (lf 16980091037) (lf 963875884648546368) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079))) (node (node (lf 11342520453) (lf 3473751) (lf 1044943974731415566) (lf 11342520453)) (node (lf 101716168335525) (lf 16913031292) (lf 1098992671576195152) (lf 101716168335525)) (node (lf 57730333745161) (lf 954858784151896110) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 127553751547936) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 882787994900365334) (lf 46731190542357)) (node (lf 1369129474381430828) (lf 1134990677303164952) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 1008911876090298432) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 936849887965347896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619768341) (lf 117659019796566) (lf 1107986671322202144) (lf 18143619768341)) (node (lf 4362543159) (lf 783718704742776862) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 1130485978969063432) (lf 5973385241) (lf 5973385241)) (node (lf 794689) (lf 1071984265065775208) (lf 794689) (lf 794689)))) (node (node (node (lf 1409359877) (lf 3473717) (lf 882782497342226444) (lf 1409359877)) (node (lf 35736342732825) (lf 13087801408) (lf 108864805044272) (lf 35736342732825)) (node (lf 35737953509409) (lf 1135023665605214292) (lf 35737953509409) (lf 35737953509409)) (node (lf 1013431976714764496) (lf 108862054236180) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10537246859) (lf 3309929) (lf 747678904554356756) (lf 10537246859)) (node (lf 3154485291) (lf 7526983234382605828120) (lf 9003074071839315427408) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 7527136372163099492404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 972867689868099620) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525703317) (lf 89620667285532) (lf 891813891355901974) (lf 117108525703317)) (node (lf 31339638464533) (lf 7526983236581629083676) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9298122889031309770816) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 972885279906660420) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48930482233353) (lf 918828892922937388) (lf 1098992666072973344) (lf 48930482233353)) (node (lf 106115288604825) (lf 7822230222052832739358) (lf 106115288604825) (lf 106115288604825)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 6789032397843495747592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 1044943974597197836) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1008918477656555596) (lf 972886383511928888) (lf 10773348923200854310916)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 85222217875478) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3473789) (lf 9002758786880050085908) (lf 9961448981879698046982)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 8265096207105371308084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 1044926383417786406) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 8707908120375079010326) (lf 30238650343447)) (node (lf 134702322458773) (lf 95667980976156) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 1135030259721961544) (lf 119311441748167) (lf 119311441748167)) (node (lf 974953) (lf 127556637646952) (lf 974953) (lf 974953))) (node (node (lf 119309428007049) (lf 918829986596020270) (lf 891813892295426084) (lf 119309428007049)) (node (lf 1548443) (lf 1134993975838048286) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 85221546786828) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 9002686722688942260232) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 882783596853854222) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1135023665269669972) (lf 1107994373138595908) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7527082325669036064814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605))) (node (node (lf 114358739894408) (lf 819744752580083736) (lf 1044943975134068756) (lf 114358739894408)) (node (lf 1062952877763625100) (lf 98966247473176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791060552) (lf 12214403126) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 114359611818032) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 1134996726899245086) (lf 1107976775717404704) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 918820090991411228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 1130534362313244752) (lf 1007723) (lf 1007723))) (node (node (lf 51129505521685) (lf 1008905283517022260) (lf 8707800041680603316260) (lf 51129505521685)) (node (lf 4362575901) (lf 95668786495534) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 698140415144149006) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 108860778348552) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 8560262102494514708488) (lf 1138823)) (node (lf 105014031999119) (lf 918841539252813888) (lf 1044943976342028326) (lf 105014031999119)) (node (lf 4362592287) (lf 112161460944968) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3391835) (lf 8560262105793049591822) (lf 1006739467)) (node (lf 128105521160359) (lf 6715317487938654404632) (lf 1071975471858434136) (lf 128105521160359)) (node (lf 1663051) (lf 1135002771931119662) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 130852286480416) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 1062931982679539734) (lf 46732801187861)) (node (lf 1466419) (lf 7896161310237346398232) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 7822338327135587500096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 1062950677531951160) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143619768329) (lf 1597608) (lf 1062957271447273504) (lf 18143619768329)) (node (lf 3825639449) (lf 11275583518) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 1130494775062216712) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 1071986464089030764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1107962482066194444) (lf 2483134469)) (node (lf 10625756967207516225560) (lf 116561319460936) (lf 127556637229104) (lf 10625756967207516225560)) (node (lf 96716463925156082222497824) (lf 15033761888) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709823844560) (lf 1130517865612050452) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11610988677) (lf 3309933) (lf 108861583523860) (lf 11610988677)) (node (lf 15772000427) (lf 86871619387416) (lf 9076843038133824847960) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 9298023803242437673012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1098968479434702884) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 954870333855924252) (lf 9002893895968383074326) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 9297870667660967264284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 954875276826345544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 1062957274601717828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84628054252196339615170568) (lf 954857684640227372) (lf 1108004263508508704) (lf 84628054252196339615170568)) (node (lf 864792845495894168) (lf 8264961087021922041886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 666607513789169672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8707836057283482812428) (lf 1105927)) (node (lf 99517145063557) (lf 1135019269370642508) (lf 1098987173078532152) (lf 99517145063557)) (node (lf 46734412161093) (lf 11543314476) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 882790749182656534) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 107212852977692) (lf 1062930883168043028) (lf 11745222795)) (node (lf 90673421238059478307651596) (lf 6641611576436974796824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 1130534359494672422) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984199) (lf 864780749256523806) (lf 90163174998048) (lf 47832446984199)) (node (lf 9002839869819446395028) (lf 7822230220953321111580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9298113888429124780108) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815033) (lf 130855172530286) (lf 7986815033) (lf 7986815033))) (node (node (lf 7969822186296669536392) (lf 11678277678) (lf 7969876235535350530084) (lf 7969822186296669536392)) (node (lf 1564827) (lf 1008893184392675358) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 108862054170636) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 108860778217480) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 6789140487533087719438) (lf 13356032135)) (node (lf 96218610196615) (lf 14228676692) (lf 8781587035567761784900) (lf 96218610196615)) (node (lf 126457193447558) (lf 819750794525327406) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906709733) (lf 137999849668640) (lf 15906709733) (lf 15906709733))) (node (node (lf 13959790728) (lf 918817891968114712) (lf 8707800032884510294036) (lf 13959790728)) (node (lf 61026184060943) (lf 8264961083723387158552) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843409) (lf 1008906378532208694) (lf 1843409) (lf 1843409)) (node (lf 15906709713) (lf 127553751547952) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171532435) (lf 13087522846) (lf 114354578391072) (lf 118208171532435)) (node (lf 135802102669463) (lf 10469572636) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 123159530176596) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 12080930868) (lf 8560262117887677497380) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 11678318638) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7969822176946659196936) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 9002650696090946486284) (lf 1204363)) (node (lf 999903581552459918) (lf 963875884313002048) (lf 8781623047872106397734) (lf 999903581552459918)) (node (lf 12953575607) (lf 123156577386568) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 738675560972320788) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3375457) (lf 675621310113693716) (lf 13624254603)) (node (lf 128104447385737) (lf 8264843990133075312664) (lf 1099005865715728488) (lf 128104447385737)) (node (lf 13758980235) (lf 117659421818926) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 819744752848519196) (lf 7674584207470803320854) (lf 86321931657363)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 963875879145553984) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1107986671658254392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346057) (lf 878297596391964716) (lf 118760544075808) (lf 48929945346057)) (node (lf 101717107974313) (lf 94568603549726) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493337) (lf 882790748243132424) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 1108015261108060268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3227961) (lf 9002749775282748817420) (lf 4630814725)) (node (lf 417827) (lf 138551552344136) (lf 1098992666072973360) (lf 417827)) (node (lf 12953567420) (lf 7527055302971760164908) (lf 12953567420) (lf 12953567420)) (node (lf 876647) (lf 1130531059751780372) (lf 876647) (lf 876647))) (node (node (lf 13758734477) (lf 3482023) (lf 1062930883167911956) (lf 13758734477)) (node (lf 1417261) (lf 864783497632940056) (lf 9076897090125446414440) (lf 1417261)) (node (lf 130305886871693) (lf 1008905279020531764) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 882796796832153638) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 1044943975268286486) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 810740302372831260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 123151745400904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928128694) (lf 1098986071620747332) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 1135001672419401772) (lf 1108016358136594464) (lf 101715094462613)) (node (lf 1007679) (lf 7527136360068471586846) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1130538755527983112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244303) (lf 8707529810309797806088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3408201) (lf 9076861010750892507148) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 116561319460942) (lf 9076770962947600744504) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 936833944711200790) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 878288798956634136) (lf 7969822183543728963604) (lf 96217938911371)) (node (lf 130304812884133) (lf 783709903281045528) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 138550545711156) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1130538757541249062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546408279848181766) (lf 107212987498526) (lf 936838887815544864) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 123158993305676) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597337) (lf 135253219041398) (lf 7852597337) (lf 7852597337))) (node (node (lf 253979) (lf 864790088998453300) (lf 972886382169751588) (lf 253979)) (node (lf 2056371) (lf 8265105202209998159902) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1044920335097200652) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1098953083653980168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3391829) (lf 7969732108252646506510) (lf 1188989884648439812)) (node (lf 127004935774343) (lf 1135030262339436640) (lf 9002983993249698086980) (lf 127004935774343)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 107762541953056) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 9003056024455457079316) (lf 10134659219)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 8265105215404137693238) (lf 16309199059) (lf 16309199059)) (node (lf 15973810384) (lf 134150821412912) (lf 15973810384) (lf 15973810384))) (node (node (lf 118209782210711) (lf 107214062026798) (lf 134148203610144) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 10469621788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 138552827412566) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054703836) (lf 1130533263338471512) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990895282651873428) (lf 107214598111286) (lf 9076861023945032040484) (lf 990895282651873428)) (node (lf 12953559213) (lf 1135006073419169844) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 882790748645785614) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 8560172030501967134728) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 1062958372838277128) (lf 155659)) (node (lf 34636696838159) (lf 12215148598) (lf 891813892429643814) (lf 34636696838159)) (node (lf 16980091061) (lf 105564391145536) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1130517865209397262) (lf 1826911) (lf 1826911))) (node (node (lf 11342520455) (lf 3359063) (lf 972855590743572494) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 15033983072) (lf 1044949476047650896) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 105564793733166) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 114359611818016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 10201096216) (lf 747680004065984534) (lf 1220629)) (node (lf 1071961176664227982) (lf 83568118792216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 105558351347776) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1130511270958104632) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 112161461657676) (lf 972878680487821344) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 123155772080156) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 1130481580922486792) (lf 53332287332377) (lf 53332287332377)) (node (lf 1024097) (lf 1130538760896692312) (lf 1024097) (lf 1024097)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 738667307118886924) (lf 7158066364012550996100)) (node (lf 35736342749209) (lf 1135014321366990912) (lf 108863999639600) (lf 35736342749209)) (node (lf 12819226783) (lf 123156577386574) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 828747553519894548) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887652997285959254020) (lf 3178857) (lf 8707538824106122330132) (lf 9887652997285959254020)) (node (lf 8560118005452542083208) (lf 6420178589958019465240) (lf 8560262142076933308496) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 138001998184484) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 107212853280796) (lf 828744798566744086) (lf 117110136283283)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 9298113881832055013440) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 936856485035114564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 878307491996762156) (lf 972891874627551264) (lf 48929945329673)) (node (lf 106115288703145) (lf 95668115193886) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687640) (lf 1130517864806744072) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 1108016360619688046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 891813890684813324) (lf 10000375941)) (node (lf 1351717) (lf 112163272900684) (lf 9002893914660080746552) (lf 1351717)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 82471626735638) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3375485) (lf 7674584206371291693076) (lf 25840603750411)) (node (lf 33538393350181) (lf 6715389545532692463640) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 1135006070466002996) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 1130517866820010022) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 8560262110191096102934) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1008923970718318664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 138002669551696) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 878307492130979886) (lf 108862657396772) (lf 101715094446217)) (node (lf 1564861) (lf 86866653675550) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 76974068596748) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 891795198718427144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 738668406630514702) (lf 11208302727)) (node (lf 1368103) (lf 963886881576763476) (lf 1062958376864809028) (lf 1368103)) (node (lf 954875284410613892) (lf 138550008840236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258181) (lf 1071941933532561430) (lf 7047258181) (lf 7047258181))) (node (node (lf 14026924169) (lf 878297595049787416) (lf 9002893894868871446548) (lf 14026924169)) (node (lf 1062944631225090188) (lf 7527082313574408159256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252525640) (lf 105565330604086) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1648378493358686254) (lf 138001863180336) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 87421443301511) (lf 1008895937332641822) (lf 936839987327189024) (lf 87421443301511)) (node (lf 34638307581975) (lf 7896071240443822080028) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 14362001486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 729145) (lf 1130531063778312272) (lf 729145) (lf 729145))) (node (node (lf 1269899) (lf 918841538447507508) (lf 1107994370991112228) (lf 1269899)) (node (lf 1548349) (lf 864785697729937452) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1130537656284774412) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 9002749773083725561864) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 8560226073697495678984) (lf 1204357)) (node (lf 86441664369572614550798358) (lf 107215269199936) (lf 8707745999584586399782) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 1008911880922333248) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1130531059349127182) (lf 6376054863) (lf 6376054863))) (node (node (lf 92919001325701) (lf 3490135) (lf 1062958373240930318) (lf 92919001325701)) (node (lf 92919941079177) (lf 5829873772398985314328) (lf 1107999870830952528) (lf 92919941079177)) (node (lf 12101532535098593321028) (lf 1008901980485648430) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274535) (lf 138004279394336) (lf 7047274535) (lf 7047274535))) (node (node (lf 46730922074117) (lf 92369916755996) (lf 108861717741590) (lf 46730922074117)) (node (lf 167129056133164) (lf 10201137176) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762974726248130400632900) (lf 1135012667535720512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1130517868027969592) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 123156577935456) (lf 108864805044256) (lf 13745439023113)) (node (lf 3825655833) (lf 810740302507048990) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 85221278220296) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 1130534363923857512) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 936825693675978764) (lf 2483101701)) (node (lf 53328528777241) (lf 112163272884296) (lf 1107993268392067120) (lf 53328528777241)) (node (lf 4362543153) (lf 14228455508) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095064) (lf 138001998053396) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11610988683) (lf 3342697) (lf 81367081943060) (lf 11610988683)) (node (lf 7181033515) (lf 711652309242986520) (lf 9076861048134287851600) (lf 7181033515)) (node (lf 100344827885064449117683724) (lf 864790089736650804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638241449) (lf 1044925283906158628) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516071190661) (lf 85767142006812) (lf 9076626829067826954262) (lf 99516071190661)) (node (lf 64325255864357) (lf 711654508266242076) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 117660629778496) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041811574325428) (lf 1130522266879852612) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48932092911641) (lf 918841537910636588) (lf 1107999865461932064) (lf 48932092911641)) (node (lf 864792845495992488) (lf 9297969747952281223198) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761931) (lf 1130531058946473992) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 8707493781512778776584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1062958373106712588) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 1008918473160097859) (lf 1044943977549987896) (lf 10773348927598900822020)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 82471626866710) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105863866925062) (lf 3506557) (lf 828743699055116308) (lf 9961593105863866925062)) (node (lf 59926403915789) (lf 7895981166252251250712) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 9298113875234985246772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 774706001822973982) (lf 9003056025554968707094) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 7084360458003596869660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 15033172040) (lf 122610110881991) (lf 122610110881991)) (node (lf 974937) (lf 138004280164456) (lf 974937) (lf 974937))) (node (node (lf 828746454143238280) (lf 918841538044854318) (lf 7674674287159932289060) (lf 828746454143238280)) (node (lf 2056381) (lf 10603790366) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 76974068727820) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 738665108095631368) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 972855590743441422) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 1135023662652096579) (lf 7969930296323065118788) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 9297969756748374245422) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 90170355646496) (lf 7852564549) (lf 7852564549))) (node (node (lf 114358739894408) (lf 864780748853870616) (lf 1098987170662613012) (lf 114358739894408)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 7822338321638029361206) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 138002668585008) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879239) (lf 1134993975838007326) (lf 101158828245024) (lf 118207768879239)) (node (lf 135802102669491) (lf 954848888547246108) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 9298122900026426048596) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 1098992668690514000) (lf 2072827) (lf 2072827))) (node (node (lf 85835946946058649289785356) (lf 1008905279020490804) (lf 8781587017975575740452) (lf 85835946946058649289785356)) (node (lf 4094074925) (lf 918829992770109486) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130485979371716622) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1098953083654111240) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 8707908112678497615880) (lf 1204359)) (node (lf 855771350710796430) (lf 107215269249088) (lf 1107994371125329958) (lf 855771350710796430)) (node (lf 4228309039) (lf 11274928200) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1107970730014720014) (lf 15101321375) (lf 15101321375))) (node (node (lf 80396297311661228071944203) (lf 3440987) (lf 8707836058382994440206) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 7084252369413516525592) (lf 1098997069622706264) (lf 128104447402121)) (node (lf 5302231115) (lf 11677581358) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 130850138996768) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980732527781374738436) (lf 878297595318222876) (lf 1107967979624333334) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 8265096191712208519192) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 7896125303430559924288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 1071957876786708536) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188951) (lf 783720896249823267) (lf 1098986069003108384) (lf 31338296188951)) (node (lf 4362543129) (lf 6420241643651337650206) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 85221278351368) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 1099008061853302892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 891802895568371724) (lf 4630618117)) (node (lf 10625756967207516209176) (lf 123156241842248) (lf 129755660517424) (lf 10625756967207516209176)) (node (lf 106115624304824) (lf 16912810108) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 972862741596012564) (lf 843877) (lf 843877))) (node (node (lf 13758472325) (lf 3162479) (lf 936830091722489876) (lf 13758472325)) (node (lf 11745452171) (lf 774711505085366296) (lf 9076861052532334362712) (lf 11745452171)) (node (lf 114912724082885) (lf 105565196386356) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1107975678689460260) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 963859940924637212) (lf 9076680872263355498518) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1008918473160097864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 1130533261996294212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252200188107210760) (lf 1008900885470511148) (lf 1099005860212703264) (lf 84628054252200188107210760)) (node (lf 864792845361676440) (lf 9297978755151535980574) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778315) (lf 1130534357481406472) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 6789068426640514777096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 8707908114877520871436) (lf 1006706695)) (node (lf 125906229469349) (lf 13691543628) (lf 1107994372333289528) (lf 125906229469349)) (node (lf 42336097181701) (lf 7822338316140471222316) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 882787998591647766) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 734172511369134104) (lf 1098959680723877908) (lf 10671480967)) (node (lf 90673421238057828838834188) (lf 6715398552731947221016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 117659824472116) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484301) (lf 1098969578946330662) (lf 16980484301) (lf 16980484301))) (node (node (lf 84022336846697872777953286) (lf 864777994370547742) (lf 828752495148040224) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 9297969746852769595420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 116561923440716) (lf 135804250415255) (lf 135804250415255)) (node (lf 958569) (lf 138004682817646) (lf 958569) (lf 958569))) (node (node (lf 972878684850667656) (lf 11677491246) (lf 8560172045895129923620) (lf 972878684850667656)) (node (lf 2056383) (lf 10603839518) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 138001997987852) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 936823494652723208) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3342673) (lf 7231862345302922264590) (lf 1122313)) (node (lf 127005338443943) (lf 1008923977362178134) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 819750794927980590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 10402267168) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 918841536568459288) (lf 9002947938064399990804) (lf 1204243)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 12214452278) (lf 5839167571) (lf 5839167571)) (node (lf 15973843176) (lf 138004279394352) (lf 15973843176) (lf 15973843176))) (node (node (lf 118209782145171) (lf 94569275613228) (lf 118753161773088) (lf 118209782145171)) (node (lf 135801968320663) (lf 918820091125661724) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 138552693194836) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566573) (lf 1044953871208480856) (lf 8389566573) (lf 8389566573))) (node (node (lf 85837127663780156267462668) (lf 12080144436) (lf 8707908128071660404772) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 864790095776448564) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 3277089) (lf 891820487486242824) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 666609712812425228) (lf 1335435)) (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 9076770953051996094502) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 138549740404808) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 747682760227078164) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3408225) (lf 7231799298206673846292) (lf 13624270987)) (node (lf 128105521160329) (lf 9297861658262689251352) (lf 1108013064970485864) (lf 128105521160329)) (node (lf 1053954476615417994) (lf 123156980039726) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 90170355744804) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 864780749122306076) (lf 9002749780780306956310) (lf 99516071190675)) (node (lf 16308936883) (lf 123155503644696) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1008911876090347584) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 1130538758749208632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619751945) (lf 810742501865848876) (lf 127556637229088) (lf 18143619751945)) (node (lf 101717107974297) (lf 6641611579735509680158) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687700) (lf 1130511267736879112) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 1108015258960576620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 6789149493632830849036) (lf 9463472261)) (node (lf 1351843) (lf 1335368) (lf 1071975465952673840) (lf 1351843)) (node (lf 12953567416) (lf 810742495758942252) (lf 12953567416) (lf 12953567416)) (node (lf 843843) (lf 1062934734143586324) (lf 843843) (lf 843843))) (node (node (lf 112710479093893) (lf 3252619) (lf 1071938082556870676) (lf 112710479093893)) (node (lf 26941055131685) (lf 92369177870360) (lf 9076870070726705397868) (lf 26941055131685)) (node (lf 121510062301381) (lf 1135006070465953844) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 1134996726765027356) (lf 1062958373777801238) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 864783497901375516) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 639048) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1130537660042870852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507029) (lf 11544059948) (lf 1108019656671526944) (lf 119307280507029)) (node (lf 417835) (lf 864777995108745246) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 698136016963354636) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 9002677715489687502856) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 666610812324053006) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 123151745400899) (lf 9076861034940148318264) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 11543363628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1130517865746268182) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 92369916723224) (lf 9002839851673342902292) (lf 96217938911367)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 864791188845625398) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 101165472088112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546408279781031942) (lf 918821190502998046) (lf 1062939679260966944) (lf 84023517546408279781031942)) (node (lf 65424767508519) (lf 864776895194464284) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 138552156323916) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 138005219688566) (lf 7852597305) (lf 7852597305))) (node (node (lf 221195) (lf 878307492533633076) (lf 1044943976207810596) (lf 221195)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1130531059214909452) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 1107960283042938888) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 8560027918612425900046) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 1135030259721961539) (lf 9076770969544670511172) (lf 100617059360903)) (node (lf 44535120437257) (lf 864786790799114286) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 107760394469408) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 1008889885857701912) (lf 9076843000750429503508) (lf 12013707411)) (node (lf 855780147877691534) (lf 7896071238244798824472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 117659958689846) (lf 14295916691) (lf 14295916691)) (node (lf 15839592656) (lf 138005084799024) (lf 15839592656) (lf 15839592656))) (node (node (lf 6715326495144419672198) (lf 98967322124340) (lf 135247849455648) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8265096193911231774748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 138553498501216) (lf 48934106505241) (lf 48934106505241)) (node (lf 1139548161054703804) (lf 1071975468972752984) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 990895282651873420) (lf 954863182198366262) (lf 9003083054849314373668) (lf 990895282651873420)) (node (lf 12953559197) (lf 12080971828) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 882783600545136654) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 8707745983091911983112) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p34922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x509e1798bf4a84b1acc363542381f2056aa10c69926c1507e3288653004d507622686752837012ca0d44c7898e12ec2ed45598ab2176a295c44d0d2e14aaa0dc4c908d150662e58630a82b067402c94148513090414454178cf21ac2a0ac03126f601ee9c5807aa8271d148f8539f8476016c041c693273d0206040800101055046222803108b9503e05180f4a80b112ca024741888a00c422e937b0a161d048f8834b218d50363ed87e6a8170ae41f2538ba716214a3a0c03108ba4dec28391f10cee1d02a04c23b0d260da41375407840a4572a02c04f08d550060148031005a5002a01c08100fa063c01480312803431c8e9852727ff112c33c846aa72b08ec0cd835d272a02029fec2f104d94fee0239370a7f3002c00d86830a4a11aa9fbc00b002e4fd6294834b02854fce3a691f2a7e3172c26553ef8caa1bb29f6c2f304d94fae32a8726a6f71114337850908b915a6226937a8acf159c2e48568a7d301d499453e78a1611729f2c6830a4a4df296ac44b25a94f8e0ca915ca7c30da49e553df805e00ac81c53dd91361eb29edc1c327b3019404943818d4601a423b437f86fe0f441c0415980ba08140ac53d78cee1ac29bac23926e94f56034869f0a9e11da9e5c23b27954f4e11d82f104da03349e8c8090f7b22fc3de53cf801e002c0bf53cd801606029e5c68f00c209ba9e4c44d08e14f1e11d80f903220d74137815b278b202c9e1c8b90f990d66037847486ab0d641e48354a78317cc30a862c911f01d444753bf82d618642b253bd8aa611c27eec1872162069c8c34187834a06c485c4183830e005c0c14fcf9f6a3f741998fcea77708fc024825c8e5f03f409e472b8e5e191c3954815917a2052693c7150e32349a40cc84f10314ee63438264a76f147c2ed53b588460de29d9c0fd03014ec643188c910d910ee210843a915f2124457424d847200d4167824ca75f03f40a153ad8d6a1b823a0c7050e591cf639e864f0e814e9e210843c8207078c08185da824b04949d353ab84820a2e352828a8c6b0f2c1e9843c8c6718d42df8632908f0f144278846906f230441b53a988961a0c23685ff0a624b0a9d3c5ff258507fe0f081fea74b185c31644fd89fa1c329d1c2430566009a9d0d2c7075a04f29cfc35f04dd4e7620f8436a737112c234800d093d4e6612086a10cbd4e5e11d819506d201e49cac26f27274b443d253918126018c078538f8a324df29c6c07d0ff71fec9c5c8c50f4d207e45f881ea7131aac1369387a5a2229a9c2c8c310354e0e3a38f029eeb1d1c7ba53818916368a9bfc8cb10ff230443f537d88964dee022846a8e13197c3b887090bb5116e222845aa04300d401e9020a6f308e41264b2b96be2cac1138a988e0f1dc43835377888a199c23e845a8e0f1c1c2ed5375865a19a401c824ea6e71c943c0537181fa04fa9b7c4970bc212b296bc42525ad4db60ee8419029a083a2d7c1dd0836032c10844b58e421c7432f421b83c6086a257c4af0b5e12d29b5c54726d31e6c3f447838c021e0a0a3c76f0f021e0c382867d0cbd05060a0800f028d110611f80430d0a0d2414c8262887f11041e3843ea6cf013c23347938f4e1e4600487930f2111e603984788fa723043e94479889a157c3518478a6cb19e423253638cd209329b0c44d26794d7e29485a28a57154c23b451d8a3a14ac2ed535d8d461c141ba873ea6b70c8c1f253598bf61342905c44d0d3211da904d2090ea6482a90fc7690eaa487a9abc31b06f54d560278142a6a700740c05351889a4d029a7c44b047e0144013534d89f6176a3e2c8c50f8922de46188b6a697385470985daa6931a1c028846890b3226c42c5347918a1fea9a2c7050e7d4d0e19383b0a6831554239533f8d324cda99ec55508ed4cee07f83e4900703f4026834d02851e663cc88028143079c0505339889a11ca99bc44d08e94cd634f93338d4e0c02994c44d26651f9699487e4a6671a9c23a53318d4a0a22997c24105154cb607e817ea65710240fe532991a6227209bc137024a009a098c1210262009a993c2b1060907f62ff81fca64b113423c5323889a1a9c23c530f83c24c3a990c2410d4e0a2a98fc3ff08794c7636c82e88f6f22fc3db531b880210f2986c1e126194c6642b87c791721f1a459c8bf11654c5e3828726906317d426647a18f4220c298ac5f7080e4c4e3b78782a6232314429488f8d4e0a22443c8d3110d21be3ed889e8f3b1e7443748139192204a3cdc79b111520e644788a310714c1e0f09306a61f180c986c3ff03fd4c2e42c889b10014c2641588c10fb94c1e3029302a60b214c46288a8a60710340ff53019056230446548cf8f3e233a97fc69d0e754bf61fe8436a5f70ea496252f9848609141f252f785620ba297ac41125b54bce42687db91921f6a978c25108060b8a081c103043520a64648828a5df113c22885daa5db0c5c19c52eb8ae613dc28952e9867e4b8a973c07308e94b9618d92e38562100c1f252e183b617c40f952df880a04ac96147a38f46221c2a352dd83fe07ec2028142a5b70c5c1b652d9874a075a96bc1e302d2086a96ac68308d54b4e3fc92d191862012967c0fd004d08760f1821ca59b13ec29b52cb90964b2646987e48fdb228c3f652c7874e4b161fd84368fc3100c172479f8f3e1f820fec1e1025a07f2961c1e103f9) (ReplayFast.packedGroup 6 0x1efe44d87be8f73226c3dc4863917a219a42fc8bd10bd20ae460882a904b2324412479591921e52422c8c910c5210646988409067234c41947f791721fda421c8bf10e91fd645f87f48f6b23143da431991860c623c7c8c30f1d190645286408b7b225c2de4841912616f2412c8950b7913e643c84f8878b21141e247b190860f123cac84107890c664128318812f1ec404b40098f2a00223c7c78f00111e5e3cb8008a3d30784a1951db8d3e4f228e9c59727810e06226838086b311341ac51cf847e4ee227ec77109f90936336824ca04300e481047838ede1e0a2d7c6130b5d470e2259366a23b107c97e50c780e64d4283dc44b26c93aae0399360820b0794082470d8ee21c3215dc24305750a1e1208286850b0904142449f889e127a0fcc1e103f107ee0f081fa840307841004265847e0992131c23f04c5097e11f825e84c308fc130428384820a0a233c44b08cd11b6225846c8d7b1dcc35e47818ede1e023bfc76f0efd1df63b7877c84bb08fc12e421983c6086210fc1e3043d085e0f182168f0b1dbc3c24469889611a2232c44b08c90dde03883769d5301d4990489988964d22361c4c308d1001600291da82bf058401340058ab2057c032844d000a4d048f442ed8526223a002c15f000a1da43a9875d239e47cc8f8855f26b90b9e17383cb05d9057e2ac815f00ce4ca48ed415fa23a470c361815f23a51f362de83c528022262239c481276d057e2ac91db000a3aa4a0d81cd23e63aac3a391f102be41eca1b90c7069614a407181410b521cac2fc930282bf1564002806123b6506c8f983691d564f2c239874723e2202c45c87cd039a50dc863804127ea03dca03815e9d57156403091db283647cc1b481cd000a4f2c40588b90f9a11cc0ad80f701f2431c02093f51d5511ce2ac8069089a14fc23946c3800a473c99891cf000a476c2ac941b0d85513e01d93b6a87f01a4a10c69f266d506e22685530701504e33f941aa5cb108c9725405903e0c42a00c8a310894fde1938142901f212440753f3893a13429c4c23b05e64e229f6c04527b54cc63b491e886ef09041bb9330a7cf09041b986a505094ef635193bca7c7227c43ec8c910f94f7e1938118a76f111433393e6a68b4bcc21a51d3a3a647a299ec6a506e64d12973c073264547b603a9322a3d714b49db445d888a1172137c23b04dd0a2e038824106ee0a2a2acc55923a71d8c002488f8482223a8e4c02d034e01fa8aec23b27d940e629381cb0b49222e2a185bd1116230444b4559a3b647a42ac80050aa64fca755c74723e1223e1b8888e8ab3476c2ac8eaa9fc71a3c9fe4eaba3e61a8c07988af80de4c92411c667100b1a2c35547ad87f610f2361c75523e5157622686a7267915663a6800489731ebc45786aa88eb22bc3d74005a3d6476c34c844d000a11d47f1446b838e5012002d1eb23b61a642268805000a513c02d91eb23b61a6422686c31d563aa41b491f328b247a4241819d23a619e48e4943f001601bc235846920f617ec17884b92792146e2ae8558897312ec25c903927be47b403c82cd0f5a0c3c44d882288ef01cca104005800a4722238c51b0bb500168f591db0d32113423891f308ee47a40028805a5ce4472002d44f0476016c349826f101622e43e6880511861e942a0819d000911dea27823b00b611c48f9869304de201446187a523d6476c8ae940108ee01cc88e80790316063c86393f7282511dea27823b00b611c48f9869304de47ac8ed9421223a4f8c8f59401100a230c3d2944f00b601e2238d1eb23b61a64a27805b047611dc88e945923d250fc037907b05e209a4402880b118622e43d287cd08e111de22680730abe11da238d44f00b647ac8ed8699089a06742385459a8b247aaa27d1eb23b61a64226944f23854f1e03093c6a8b717ec29b54578d3251562268474a2bb476c8f58699089a457423ac06908e94576a2a91c31fc6016c8ed91eb287e01cc88e94570cf2474c018945b23e61a4c9cb915ca8b71b0c8f5867923a6120c8f49459a3b61a6422693bca8af476ca2a91eb0d320a84358447188e214fc002c15b000a01e2a2ad1eb23b6514e34c9451889a513e03a84749163231445847bb91861eeaa12c2cd0cd612a4a12544d8eee1b22a25d385061d50ae0e2942aa86308eca185415839250160208092a80719e441f51ef900a230c3d2807890a7001c0ab483f8a4e50123d5c8d3107e0f123a0c7cd11721eaa361d1eb287e476ca25806f20f601a47f18073223a01d48e180550016006c8e4940323d206741789449282a02041b487a70f5a47cc462889b1162214c406882327fa18f431b86910e8247bc8e9846909421bbc18891ed0f121b0aa01d1c90d32500c3d6889b101a4ff434993bd23e5512e039806900ea3f8c02a806f20f6470c8e7911d03360d748e4944984760bc4040939304d1510e555944315b5511e2018356a7fb08ec9fe54458e0a1ce2a21c427042d5106198850d0231505633c867723a650548f8543fa3d64cfc8ed543d8482223a29ec1bb012514e629c85c10a7950ee1fe82e2a873185c3185437831a457208bc03701f2142c0f58116a86b112c23554338bfe07eaa18c26d06224e169c28804a85f1ac43238738a85b1a6c14b94168f93230c3e4541b8896506aa15c55706ea060aa14c34b0a521cb2041c23b0105)) (q (ReplayFast.packedGroup 6 0x4e5c8e091c7239a0bc4752911b22b608140cb9442953b2a745e5814d19d12a760a8814f17651b9e3738bd51185234e9db838126b9230e55f8c1b029e2e4a373cabf1836054460143818dce230c0028a9d20f241fc83b838127ca420c3a390808dcf0cc437388d300ce41f614b9039a6de024a469c6e700ce4c8c46183310fee00149b2804501260a4c99191c7239a446c8ad8197040a10b42d393d3087e2aa245dc3c707051f0634a86fa8f7f19e423446e78662230c83e88d30b4e16942f987f727a64c0c9db8005223647048ad8205238e0bc437384df27821a54377863127ae505c8f085cb23ca1df4265877717a11b9e102805d0b4e187400287c101a21efc45d8aaf031a431481c91d10946478433a86ef270e1b9c8f148d3a76e473498193b711860cc43fb911b22b6234c0cb820515464f4c5605303a0fa0a7c9db87f7223601748e691c122b6471c1ae82f1085a4c0a83ed3b723821fdc88d91c705e241f402e935122b541f634791de91870cc400288c326c241f454ed39720f1230e54e804500ce4c8c049829711854e3e34b86b0a70f1a243585361a6c200143fb93b711860a7c54e80450cf211a4250911b22b6471c102805d000a47049e582f10f824f0443bc6950d611f0606884e90f8221da9b0c0050fee4edc8e6911b22b6471c2168205032e01749e591c1046a0d7417887f125a209a2198c33126c207349c3809120ce41d4839842d087e301a9c3d361276e0cc43fb81cd270d4e261ff92c2a70f446c8ad91cd040a02448e3842d1726301c9b9c421042d4d869db90790fee0cc49db8091000a446c8ad93cb040a30749e98b92a6bb4d840784bd5884a085a410c31d02091f2e28593628663062c3fb800510422a740e481cd276e4d9483c911b00ba456c10291cd17aa0a5c033869b05124f5c1ad91d1218a479407c803b066214340ab81190f8a1f2a5eaca9d039a07249db91cd223641e48ad820500ba062c8628bd52381447e34b942e97ab03e41ae91c702ae0bc49e2826890430014410907900d2482c9c349638d2e5112410c0f1089600fc00293b712c607240e3915b1186473433c943508d20484048808501622084120802692c74edc078803f0fee00144b181cd27ca4d7433c9435271e16748ad8679223e00fc234844b040a024404280b101761ac43298695004e4f0408283c907a210dc10b8bbf165e08c45ea511fa232447c048874b0d621a5c890535d92c64f949db81cd239a4dcc8ef51f3864204124b1d3b701e2112c01f87f7000a456c0e988c32236081414f8679286a11a44b193892781258e2fd88c303a60a7c4b1808511860a7c01f80b126ba009a4b1c65312c64f5c8f98218a6bb13fc08283c907a20c8418e843d075d2f1e69e93d3178d47d62e5862ca3ab210c42a4a9d953a01a4905935d23aa11f48fa53d38c2e08629e8d03722b607ac86253cba3ba187c8ad53c189ae478a9dcc53125a94ede0349338a72f01a490553898d2a505a9c3d07f20fa07349f290750ebe4202753cea51d4e176a9b9c75f23c91fde3fb936f807e03c2982d30526814d9e9c39340a6cb477c23e91d0a6bb121c23d91d68fef01943fb933926ba4d9414f91cca6bb019499c87f726ba4d9604981c123994d8e9a08667007622a4988845ca6c3477c83c91c1238e1a3c7f192d1114e1aac9a0866323a2504c8f0535d80ca4ce43fb91cd05264ce48ad91c720f2477c8e0868f00be0bc49a8c43328613f8e02f8fe2a6931a3c13653418cce1aaa998c69f264941de83f847d20ed41f683e848720fd4c0e188938504d11fde3fb9302a64312949bb530380ca4ce48ad52f58cfe11a23fbc065000a4ce43fb93db25ea18cc99c8385238e4774216861f087e343297ac00511862a74a168821953a230c8e391c120f210b4178805f28621a24a0b47f780ca1fdc048882126720e148e3842d25e9208699c8820a5bb02b40134821870a471c8ee842d035e20823fbc7f7052e001403293391186070c1c291c723be10b423e91d127ca479498192dd218a0d540d08331087e2b8a981d1e5070a168429390c506aa06841988ae909c62baa97ec42d10414bd62d392dd218a0684410c43f15f11fde002806501224ce48e391c120f210b4178805f1042234c2d392dd218a06843fb52dd81fa4ecc0c2921f884a232630b821c904310b48ee861f035e1fde188881b10424b443fb8269119208d2904c5f903f5033e06793d104d9230e46191dca3e7172429b51f18d420a1a54ed1dd08f64742469c61d0b4d2326101835b030500263e38008918b2c0455982231539230e24391de9183031c3c848bf80b24e5a45ec05f27a522e60f092dc914b1a3c9c448a38cc61aaa08bc1a3022d226e90f92088d87112c361489780ae3f8a44ac05b27f9224e22693d4910708e49b141878356061a43cc76f26e521d6270936e83e7076c0f9420b83ba082a108c1dd04211de63b58778849708e4125424984720922127c239049d07d60ed81f483ef076c0fb41ef83b607ba0f8c1db03e1117e222845e90d30e1c97a421383ba084a107c1dd041d08360ee820c84e308ec1384269847609a2136c23b04d909ae11d826a909f1204a2747ef909e1fba3f1c84f0fc51f5e42787d6812f228c04b48679146220a424c8a310d11f5645187d48f2f21243cb47c190921f023d7c8490f5d) (q (ReplayFast.packedGroup 6 0x135c456909b27ba0264037808123764d3c0ca92fc91571ecc95d802901a2406c01791fd00624a0c01691030a624b0433292bf0d161aac455884309ce128444c45318d0e14c41a6846d017a0992a35c75d256d51a629391c2a8cf1a1ca2c54658cf251623d9c7b32541518e03e802b20b9517e02793b8a8b3012c36152fd81fa45428aec29125f921ce348915c8f67501492092bf01a2406c84d945f28b2497ca3280d12036490402b87a50f6601f403c946320ba0254439910315972b2c9504873a8c64174068901b28ce4a0c24188732541519ea328679009e518423491fd09420b24055546381a2406c9508acb2206011ca33928328064adc244867928c5519e95080d12036120c439d2b708ee21caa32c0d1203600a4017802d23fa440ca30c29b0cf651761a38262a8b3034480d9241257e517482e9459005200bc018802d23fa4a0c881867b28064adc0d894610f4a020424494638d864abaa30c0d12036517e968945f2446514c950545f8d222252a19c32f28655176068901b00565166068901b2482015c95f94592542454499f819b00ea01e491187a50d224b4444a5459a542513e039933ea8871284a1bc67308b54f56348802b27a950ce338824ea85f0c6c1be542d90b61ebc03e5407805601e2a02c69906b141fe83f8118a8034adc0d691baa7ef17dc98953f58d324f5a9eac2fb272301f49c9826ca6a3120c95b511b8d321ac2565c0d12036063c0d3915108ee4ada439c2ed22a11ef6353828685db06548dd40d190e64a8403480e901c64abc84d8acb05da21cc9508069007e446c92f81cd01260a7c95d92410526488c071909b1fc620243de82f1237603449a8536780ce024a439d3672236497c149922324824f548a88061053e4aec347829923fa417401a82c911061fe496893fd2136018c13682f310e54d9e9fb9367255e0bb488d925f039a46ec073909b27aa454482e924108d6024c88180430c7647f29b3c4dd05da446c92f81cd26ce01149c85367a0ba4f548a89283088a00dc25293672136025402e93f527ef01a495053f5a7aa454482e82ed2236497c0e6924108d6024c881804301f247f411c82c90f1e1ecc055536785da446c92f81cd27aa4544031846b012646ec8818043031a4d9c8fe53d5a0ba0bb49ea93ed250600dc032911b24be490423593db2206010c8fe82e7059219cc9e587fd0f6e4fd495780e7213646ec04a81eb014d4fd626e84a5099e2fa29ead11b24be0bb49208299053e0a4c8fe92bb244619a416493cb0ffa207c18782f325424afc8edc55523b5471e2528c14a237446c8e353d185ea50129e5c03505924de29e2c03b065a093a9e0c043053a4f6a9c3c06106ba09ba9a8d151264315549db51c190fe16f2841c68504c52b4618d842306f92b3e2df856485db2b3c950806905da47f40218ad104c641f6321933695a34904950806922362b3c17691fd00862b4499b86a70d3e488c95f86f905e603a45f6907d0c86098283ec40325ed2b46950806915a24d425e3c13325992b469508069159e0bb48fe80430126113495b8481090e4a0c9578687286a03a413182610266100c9db82e909f60f649d1816582ca0412567c2ed23fa0a7495d92b7053241f23dcc0650382024a275d34711521aaa176c2ed01ce4a840319421267e1be2176d24121361ee48a8806509d64abc074905d237600d416492a1267e4aec44187f90ffa4b4440f8fe30626488c21682ec89d71ee48a8909b256e13ac30f91ba89d7019427584d710e7470495044eb80ca420c95b9241090e13ac950887325a23f8c99042ed85da497a3dcc7b922364aea3dcd09b0f724abc95b91bb0c3e08140a48487254201a45e38acb89ae47023dcc1492136091c95b924101d2417417391bb05920664102863b22061ee404881c724be10b45c5937317cd1ee65528acb04324f4c30c8ad10aee2b3a31dc095059200d402e823901f207ac05387b30f721e3c400863b26f1214e02e87bb0f92214c066536f8b9218b29b3c4dd2506091c920905d05ce133c16484a515994d8614f8092a6bb142c22e5351a67e4aea990d22305da41f2982c05f05e21a3ca18530389864aba841d08325754bf634d867b25cb0a24143826325ca09828f8c68704c5478e3438260a3c3010c12e51c78eca4aea8e0d421257d446ea2b92a0a18b00f41275083a67e4a8283fc7c70ffd41f63b4925ea0f300f422e824f0a0e4fda1c0c68f0701135641a836c899f133c2e184d4a0ef0bf483ac6a1265d1ae617e91f08a474c145ea44718a4611c20abc0f90322055a16dc3a3086d026e16d86b9013541ce20e8438a0cf03f49aa506586360d3a81cc6a5050d0ae615c865ea06f0bd43724ce98a6211b204dc09b0575034602e80d0976714cc0a140d1840a0342469c4a326ed1fde2fb877c8dcf0f2c0ff4381a6ce3f8a198c5f50995065e3fb833107021b9c03388d320ca40e4149907320ea419c0cb92fc91a71b9c033833120fa1b9c03393230662001446980930052011401f804123be474481b8bd5094a025442a87b727a202a2469c7f706620e0437388d300ce4c8c1498bb2824f049c0824bb3a38e2ecc8e64bd5806e4c825d9d15b040a065c2168aab26e62be2469c0672646446a373c8d3272e1b9c83c4abf8cde1172373c3310fee0e044698abf272e1b9c88d4abf853e) (ReplayFast.packedGroup 6 0x1eec28f8203159603f4003909b00ae02a4941803100fa1ea43fa8073030a155495b8621071a08d228fc00701a2406c84d80570f660514911415d81a2406c92f91bb0356001c84d80570f66488c1ad8145a8924902066d25f000e034480d909b00ae02a4941803100fa1e943e487b3244603348a8835d272a4a8434491bb031608140ae853f279103360c5925f000e034480d909b00ae02a4941803100fa1ea43fa87a726222b2c07e81bf23764adc9bd92c105f203349a88621028a10c411b4145959607a428f81448f772b2c07e817f00e64a82066c2f9000e034480d909b00ae02a4941803100fa1e9c9a38acb064e033228fc0d1203602a49418031000e426c02b807d0f4e4c4422d93471596013402391fd20ba02949bc42f9800e034480d909b00ae02a4941803100fa1e9496887b3244618dc46040cd849e0d348fe400780fe034480d80a92506121495d869525424f2429f8483256e11dc8a887b32446426c02b82f90f4a1eec3e491bb032a08140ac8007019a0bc492042f981524a0c068901b2542120c95b8485257611dc8a880312136015c97e40a995961ecc91180d12036426c02b8f9b1f3e02a482e851f256e500c29392bb257e47f401782f700fa122c98191c285ef19a4017868f00ae1e9c3d2934725a2220c1278897269209bc18b83ef05ee0be4408c7ab10220b5295fcacb009e147c95b85270d0e50d228fcacb009e4ee43ac92c081532b2c027851f25764ee4960946b0a3e4aec565804f27724b0433287b324461a3c068901b21360254293943508ce1a1c25091fd0152201c44a92408153034480d802b0f6a4d1c0549433049e07a492f83270a5b072c0a0451fa54219e4565940300fe1a5402794350a3e14b42e5933f279201cc2b2452d959619e402794350a5a11a403f80a30de613428edc02d09064d72460d3fd248118fe024826082af1e943e492d10f4e08ec9c3835d01f218fc13488c102ad440e19682489597440c56592bb23b64902176c68705d920e641c8546a3b71ecc91180d1203600b484d805700fe3f8c40693dd00f2063c0d39151256e476c9504acb9596034480d802d2136015c03c87b32446426c3d4881f24820bc495f5479a7ba01f2a3bc671066601e43fd824ea8eb0134a3050798ce641e2a39c61904394d46068901b0062141c294935108b9214e1028852a8e31a1c02892e4a8df0134342834d04c551b64448542a8c7012c23354518cd24f2a9cdc68700a211b23d9c07f0d421eca95fc311086646ea957c81f061d3e8633484b885770aec1f247b3a8a24a82298c6550c8a1cb203fc7b300fe45447d0853120ba034480d88ad27ba500484d806b2736034480d853120ba3e8445693dd20fd2016334868b09d64f2a3d9d2bf1f421ecc95d92af23fa19a4402540180564b9e02b807ca55f500495b92e727ba22b49575401a5ce1e9496892bf01a2406ca00922300b621cc9205401a5ce4f744568fa1257e1ecc95d868b26821aac94186610cca1da402892c124be0d241468262911f0a3444752e780fe45447d080d120364b9c02a939b80b6488c04092a10aba5002973cfa101a2406c2989462a0ff00ac03e407f9f42034480d853120ba00ac02c807f27ba22b43d292d120fe47f4068901b00b23e8495f87b325761a2c97392b70d564d0433086650ed24a0c960925f00a20d24131828d248221cc91152e7a7ba22b483f91fd255f3e8495f87b325761a2c35593410cc2199494192c10a4a0bb6028943480ff0bb403f507f8f664aec33480d1203601647d0853120ba00ac95f868b097312e403e4fa18f664aec9cd91511f4247f433492e69f43034480d939b22a20164298905d0f664aec24592af2542123495b8485250600ac7d08f9d0d0e226402884b7097e50d445585272206063c03c93390f4a4b4483f539b8f664aec068901b2542123486392b6a5cf14c482e80d1203600ac02c92e725fb0bb403c52e781a2406c3d992bb090a4a0c24692b72542122c957853120ba00ac7d08f9d0f4e1e949a392d1049e41fc97392fd115612dc99b86430c9a4e6a97ec4bf0a4211948e1868322060ccc960507f8f664aec95f807500de41fa973d339254141fe91192fd213522ae2a7854d0bb514c63d992bb01a2406c298848b091a121495792a1256e4a0c02584c328b2226423386610c861a0c8fe85070a4e3aac960802f22064544199818f01f241fc127453181a2406c45587b3257614c48fe8669257e1a2c3559037915a4f7404048ab8f664aec29891fd0cd24afc3459037097222aa81bd2a101a2406c02c805b22a2488c8dd81ad256e155497348ab9156034403e901a8a6322ac068901b0a62426c02b807d0a62426c95f87b325761a2c3d293dd116e22b492093410d564a0c31c8661206e516426b92ae8a634a84037853101a2406c920946f00b651b2a37d2bf01a2406c88191bb033e02043d292d110e651b699492228a63012411f88ab2542113495f87b325761a2c068901b28da426c04c806f004e03f48a8805900fa4f7445693410d564a0c3328531258151b602488ab2482034480d8057257e1ecc95d868b05ea01f43d493dd103e22b418793410d560af49418665239e0d3496052fd85f64d22455d2bf0f664aec95080d1203600c4941802f23fa1a1ca2c92af005a440c014868b0a624b0433288ab0d56)))) (q (q (ReplayFast.packedGroup 6 0x35341c983eb077e33ac18b8339105a205443194db29be34f464780d901e554863029520a943101409592c30c0a5282a7ec2d716be08ac68494a09a7b137469e54df87d60c2ca9a54a587960f1ca524d098c0a301e206878085af2d7c16b8d05017613cc6038c4b812203d2435c06f0ad50b5e5af8c4b10d60b5c35f86c11a1e341e30294de99571a14132486b87ee0fbc6878cab10331814a9342d79a1a17845068c4b16be527ca9b8d0f0c0a103498395212a4e07f405180ad0166041c08e8cab1a12009c68384e1092e12c4432886b109220ac43f881905ae1e0438794e285af02140ee85b929fa0b5c1238c07077e337c20c8317078a0ce4156838518fe09d415043bf874a09e415042d785ae0efc19d55378f0e3432183c4e11a0d0c0e18383d3060554a609691e8a9f71014a7d4d3fa9a22f3ca948d3eaa6b0ab416a55338dae132a69fd4d11a7e3442a98c4f7108154be139837eaa4b17e43184d3f96e62f3c5ba85f909ea545ca9581dd086231546608d4b07d61844a8e840d2a4254940fe81071a7635142f3871909ee15cc289887b110a1e8419c83c11082125c69f552d8cf60992a95c5f925bd54a61118d10aa4f04aca90552596ea548e05d9306aa431034961551f83965232a8ec7891aa1546e05d81faaa33218c3f5515382a6454aa8bc6150b3618b2a8ac7150e32350aa68d49729a1544e18b94b0aa230e8c21f550f8f0e3542a86c6a50509542e38d8338aa13140c082550788020b6aa82c3ff05b5540e2009312aa0301b414154ff8b3a18caa7ec70f0f0153ee09581f8a9f30fd495f871b0fc62344a704d3d8962125c69e54f7857e0cd2a7ac37100e24cb2a78c3fb25e953465e794d116ea088458754d1961e2f3ca7883ff0bf24b0ca6894f4a99f13d4a6754f587fe17e496184f5087a18cc318841d0c2a16940c18a9d027214a439e8ced1aa233046a5871529e71ccc8a954f19a9e08a458754ef8d02097aa76d4e1119e07da92fc5f324bd53ae1d3843ea9d31a143408784a61f02ec98754e78802539636b87828b770ce4413882f0f56219c2dd8512a9c7161428954e18d8217b43bc54df881a4c4aa6ec40d03f9536e35f9312a9b30e9415054d7820e1442a6ac4970961534e30a8630a9a313d43c094cf8c6218cc30a94cd8a521692a65c4f50c611b3636a86cd0cbd532604580f496e72dcc5e754c787fa10f2a62c3a1086d2eee1d4843e96e72eec5b98d10a93b102405c81f9023a04a4042809127465272a43c40b290d530e27885f50c5952fe05a94bea98309441a754bf815e009aa47c251054151ae2e584d096e7088ca478bbb16be2dcc205946aa97b1334a5dc67f2869523e5b8948ea9731e84442548f8456088ca474b738f12521c5b954b78ba21342a5ac5f70f0152ce24b84aaa963106430881530e66084c1b694af906e1fa2a56c68308d1529613a94a4a95717e49614b7188122dc29aec24726b952a627f8104a94f09fca52c0d905fd528e3f18884a8d71e245b94b718bf246ea5afd46b16be08ac5b8548fa91e4c1ca50c7891a99527e507822b1475527605c81f905d20b8c09494989777525c5dd549b8c26032c10954998d02098aa4bc43f075a3082a4ac25106a1524e1fe92f4a92302e4983548f81722dc2a46c4f50c6547d68fa84d0826704cc1a9548b8e261c5465d548980c603825ddcbbb161d521e2fb947d8db24c4a5ddc18b044e08841148bbb28fa353aa42c0f101ea0b8c03191fd853247f2a41c6db017a0ba2a40c34b0e552eee5958bbb0bf23432a3fc073265951f65ba80b91f3d2eee5dd91bb16552eee1fe840916572cac5dd822d04462aaa5ddcaf904422eeaa3dc61725ad51ae11282231a19518620092f4a56f109c95b54498d3a1ce29dcc6a327914ece08581f2a6034c0419c538b86ae0f64172535d81460b9a9a8c13925854c0e4438860a5fb21fc287527f88aa15c493f52f5883e10f2967c57d25314b162fc9388a5830c5c3d5525f8c2a497a95fc3ef0bce029495dc11503ed4ade06d88c8a54317cc3175283875a10fa92fc5970c5d490606d8304a447218c3ef51fd8086024a8a3c6a328a9425684a91b1040a451a8e4c49f0bb523364668863096146ee05c81fea2a31f6c3e8509b809e4bd283cc41d20bb0e6c962501b84e60bfa7cfc5f926193e6e2fc81fe959701cc99c42db883a0b6a55fc673279523060dd93b28f77015c03c47b3834a4f1435cc7fb0101147e03592ce88e701b483b4367805e4e34a2843638c32086a17cd479101901fe34786690d55001e003807f254205760379420828b00b48e4938b08e5034602480f4819b143455f40a980da1ae2003c0cd000e034480d909b00ae02a4941803100fa1e949688acb0f66488c0a291fd009a518495d889724810516068901b01524a0c01880072136015c03e87a726220334565814503964adc9bd82f9037a45440c58385268e041c3d992231f363e7c9bc824f07de490415f944906c60d9c3d588270671051600380d12036426c02b80a9250600c403e87a525a21ecc91188c1019a001c068901b2136015c0549283006201f43d3934726222b2c3d992230c6e1a3c95092bb28ea47f492093cb20ba011c83c8017267d033692f800701a2406c84d80570f66488c8dd81ab019a45441ae8144819b4a8406680d12036497c8dd81ab02ba) (ReplayFast.packedGroup 6 0x30f602d8872936701640c79422916b0f341ef82e909b622d44d99549187a372433680450d6600a49bc87fd1166207c363955901ce37446df4c3d8b8e176426d804509a60f341ef82e9116a26cc3599549187a19b412687fd1166207ca1286c72ab237440738dfc9ba30bd41874c3d808a3a8c5cdc4a9011a2fa24d9d5491d662e6c6f185d903c2171c59c89b31c82013c2698f3909522fa24d9c9b31bc52e6e3368de3005209343fe88010f6e4f7442c8b9b008a013c6da8e4117cb17642e785c70baa079c0f18be50f7603849a54be5833e3a525cdcde3005217640f085c703c6134c79c84a9187a2d145cd845b08be2f946da8041011e39040868acc97cb17642e785c70baa12140558f551f1a031ca02934a916b136c1e683df05d217640f281e10b8e079c9a7804d09a622d479c8de31c8212a41668b45136707ac74a49ad8d360a1a45ac5c70bb2079c0f2934f09a6136c026804300520f341ef82e9116a26cc6e98d831b8219ac4d68dcb050e1a2434d8dd11bb926ce16689b3095231724d9c2cd13663af414386a71e4126ce1798be4916b013402181e703ca4d3c014825513660b3445a8d9d1c5640dc75e82f30d22016c187938504d940de0f381e5269e0a341488f051e620694345954b206e228aaa5c3d507b612347908f2b1d524c8c3538eab23b7154c1be48b5859a0784254866b284a30f45a28c41116a0bcc42c845b08be045470f8d890522121471d49b3809a010c0f381e5269e00a46e98d831b8219ac4d68dcb052237743458dd0935b079c0f182f30d22016c1368807101a4c449ee91db1bb603846df87bb1baa063c8638dc289b707940f384db047e5534013844d135a553c1668dd4935b0f341ef82e909b6079c0f2823f004e192413286e303c20f540f18951122a26b474892c70446269a4d6c3cd07be0ba42e385d903ce079426d934f09a608fc013954b2a99136e26d83cd07be0ba40f283d503ce26b44d995492aaa0c0412089c3004d5556aa481e503ce2674aaa8f9505e63b44120955daa9e009aaaac99d03ce078c07081e503ce556c120802708965552aa4d55d2a9237824d9c9ad09b60f341ef82e90bb207941ea85c703ce134c225802704820c04aa9955b133a55744d98de0aabb0b241668eb0aab7556c17a82f11da5556e2ec85cf0b8e17546fa82f32695554e0f381e301c126b626d83cd07be0ba42ec81e507aa171c0f381e31df2373477d8e9f135a0b3c269844b004e09041808eb9133a0bec0708df889b70f341ef82e90bb207942e381e709b63be46e6954d135a134c22580270ca6554699b8ee8935b3a7c16781e503ce26b42548ee50896009c3258468aa9b07940f3823f004e113477449b79d7a0bc46fe49b39b9636fc6e482f105962672371c1e503ce1b8a26dd55103ca079c26d82cb059a372411f936290e3079c0f180e105de4e42371c261047e192401344db879a0f7c174954d2aa226dc2e385d909a6554c4d6955909ba031437181e503c20f540f381e32aae556c11f80270c9226cc4a8891512f209943098497258e136c4d38871082a088c3f78210aab707940f3955b004e26bc4bc555b92ee26be37982a4935b07940f389ad135e009aaacd559094e128c6e955599bb212a4793555783ca07840f381e301ce556401389b3135e254448a89791356024426f955711c555660f081e31362253448989ad12ee26a404884df11c2555e1108e86aaa70f7c0f283d503ce078c17f899d2aaa009c4d8894d2aa626b2aaac1e3136626bc4a89553819637f42548dbe936f0f341ef82e903ce079422580270c964d3caa8954d0bb20f542e3846909a226dc4bb95531b961bcc15280e72a7e55546df49b783c2079c0f2844b004e244c0f1894d269e13c47378225136d5556178899caaa7079c0f2844b004e192c23484a10cda09343fe88b309de1b243c389b6aaa307940f3954f004e194c99b8f50aa9b07940f38241004e1134aa68f50aa9f11347a8554d8b8e176422584d32a9513ae2758882aa9711342258dd5059a26bc2548f20933b07940f3899d1332009aaa4c2cb1b914d8e013844d1ba937460f381e5269e374c021804d1b06370424293630d5614344568de527ba1a1404081a51ba20a3412f5547829e083243cc5fd080e21e2a38c6a700ea51c212fc34904bd551605281f4aa8709cc1d282a8aa8313842f080a503ea488ca6a553f8486090417f553d8bca4ecaa9dd307008e5482a9cc17502f6009aa9bc34d195554d6225844f099553562f094d4aa4f1b44365865ea9fb1c7c391865ea9b7109430c817d0435534632786430e59533e9838605081a4b0c023846d27521b443c254a1884a05a410b549f8c3205ac10c4d3f89b21e744464b5f8c3205ac10d4b2b884a05e410b4b0d8c1a2f1257cc58f0afa2c6a51bc47f1fe50b5e5af82d7179e089c5868bcf05ae53445958af9146e34f62fc9521299e301a586c78916190cf6165833c9a6f09cc1814d0d8c86193437086f899d7149c2664cbd84e60eda629c08701e52dce27b85750a252d7ea688d10919b17b446694e095f308a41158af8946f34341138b0a85af53445e78b731a7e527c5af82d7045653f4a508a37260e54a43954a3798a6528465e870f146e028c05d80ad016634dc65587891a9a1814206952103fa041c08e8d41004e179c60e80850f12)) (q (ReplayFast.packedGroup 6 0x323c6448c8b054a09541298c6b18760fc4aa04edf83c60b5c6c74eb7885a07ac59f4e178aa64c9262bc55326792fa6027872e916b37a475b8367100a016c02b8fa71db6558c70b452d83ca0784026813e84bf1ad49cc424d849a22d43b18ef4849b22d477a8c570a5a09340148ef11b9a01ec1ef83cd0b8e04ec76f8d97090a122c7728eed1dd2014402784c105c63a7c71184650a4a2fa4127880127ba097c32687810dc13b7e02280411dca388c23e8ee91cee07ac76f8df9011607840f18c591c9a06341028a8e9dbf039c7764c5983ca078c2aa81808a5b199c3348ee500a23a7a126cc57005200440098ef1116a3bd403d81e703c61984321867f0d0219f47728e9f1dfa31646cb8053090a14b4283813108ba216c3d7879928663b7c03e805b00b20932296cef51b2e121474f81e11f3a20041279433064e14b476f4f9da7ba01f402c8ee91d56393262ccefd1d3e3b941e685c707b617540208e230a760d5c2868333011a2fea62bc6b92aa1311e33f8c41898211a25f4c5270a4a388c1998efc968b08942764acd8f4a01f2364c9670446287a35cc1e503ce507a26dc64d0dc1093672694f51d71051637a8eec8277078c16b8e7680f70f341ef82e909b6051477c8dcd00f63b9409d8051009e388c02280290d723a7c126880127ba365c3648ee904bf3aac12f46c99d3e0b3c77486a7054a2faa35cc0511b9a013c0228d9700523a7c77c824d10024f747118ee908ee097e7cb8e4c827701146cb8ef104be123409d425f808a365c0278e231de2069c0288e9f0d72093203dc1451b9a3be426d85d90b8e1754229866b0952134c03d82cf1d3e010c0268d971c46097c77885350906142c69a425f8086365c014825f08b6216c3d7804d1c46010c6cb81e503c602040c5818f1c9a06042aa8ee884bf121409dc8b51de901ee2e385d908a6134c0a28dcd1df212a426d83cd07be0ba403d8043009a365c711813b1dbe0694566825f188209545f4425f9c4607845a284530b8e175408a8c5118ae121429a85991dea482c774413b82761a1412f829b2aca3bd209dce2308a6171c2ea8efd0a7655a203dc5c70bb2114c26981451b9a3be425484db00520f341ef82e91d3e1b246cb8053188e01ec09d834b18ae1e1462c8efc988f12a45f482ab116b4cfc774407b895219ac45a818b039606f47788e4d0906016403d845a916b12a433581e10282141c22f885b0f320932364c1e1168a010471181eb1ced05163648f5128421b2426d81451b62010c7589549116a3cd46f08f95157e2e6c3fe881f267e3e2423e8f691ba2039c7084b9b83c60bf616b8e90828b1b2426d88b51e6a00a48818f89090a05147a882fd1f2a208c1ac88a70d4e4b4461e8ed085fb554c17e8c471da1051636484db116a3cd40148de117363ac402691031f1212143338e3f1c22015ca0081450f4a4f747bd92d1115a3f8c76886ab0d1a3e747a8855326452e6e5cd8f8922074cfc7a84b9b957e20049ee8485280201f44028e1100b63e54aa982fd1da122d60148051008a013caa48eb11b6238fc45a8b9b1ef63e5c732910300f2016c7a8855d1da1440e0f281e3031606042aa8f509f2f01640c780789737069c04087bb091a38447a894051f1122d66f087a70f4a1ea49a392d1103e4de4a2891030c6e19c47c48f151f2e3d449fa82951da20c3c02d93fd05de554c70840ab812a02aa364c3cd07be0ba426d88b50d922e6ca108da09737513416681e1008a01045cd8e2b1cfa07ac0468b389737171c2ec804509a60b345cd556b90b6559e3d780808d9322d4364944da8423752364c8b509b60f341ef82e90d9200a4a1082cd1e9a51343d38807103a0c3c1779567009e38b4aa98e011fc61eec760818f034a1a849978e5906e23c22ab3c5d90b8e134c79084a92acb1214628544d8cc617640f285cf0b8e17540f39311268e0934753934f1e4212a4242845a98b701dc07a4c4780b61a3c43846c9916a136c6238c5b0d9219b49e587fd11660b3403b80ef02ba3d147ac84a72899316e37988b498b31c4c62d46c98cda4f2c3fe881f1166316416686c90f120c4aaaccf4509123d2262cc0292ab2013c25384a10cda4f2c40093dd20f614943798e311ec2069c3dd8e0502ba3d12623c8b5059a136c1e683df05d217640f285c703ce5594ab3956b269e013433d82550536134cab69559079a171c98981e1168a31042e385d518b6311c08a810b18ae2b3429a859d0f0e3162623cc4107aa0f6c713872907161c141bd8c46aadb171c2ec84d3079a07842ea87850a7655646208b4518b6315c38d81151c8955ae03b86f301de05747525567859a22d41e683df05d217642e395670de6134400284a717d1559e16688b5079a0f7c17485d903ca171c0f3934f09a6559aab4c50d18ad559e5f495598de65562ab2c8b52ac2558e0f381e305fa0382ab0c07701d5553633d911aa84b4d1c40e48b587be0f5445a8301060a0bbc26d8029284a5524aa6866d26f24abe95787fca84b0f7c1ea88b506020c141779424aabf0dc49e7542583ce07949a7955f284a55547aa555faaaa3752a12c2cd061e207445894251e4255563538358aa9b17642e785c70baa5534aaa4ea183ca078c0c581a5031e3a84724837102fd55561ac8ea6aa9b1a9c752554b88ea01f245ac8b503ce078c81bc0e101d5) (q (ReplayFast.packedGroup 6 0x2ac4a686e304823d841ef83cd05c64ca42ec85c7099a375479084a518a211f47a646e3857a26a402186e293534ca44cc49619cce374a4a6c0ab0d360d9c14b807b122b19d43584859886610bc73c40ab81562f9405583cd07be38dc1718367049a24540ae8e811332216248ac0ab049a0d9c48a8e37079a0f7c1718ef10bb2171c2668961129a371473e8e8d08fa26a24a6c94d02ba26624dbc1e103c6252446f8221121d26662ec85cf0b8e17546ea82c91d4d25360f09557008205740468e2d1c4e375242ccf61008a25e4048894c815738dc48a8367049a01ec79e89992ab61bbc5f7803505923dcca2887fd10021edc42c80ab17aa26da055c67f008a11a425080ab1c0201145f84f739c1a0bc47664bef9d3a0bc46f94999849a3cf41ea83df05fe0f3471b82e317de194c4cc82c91edf4cdc7524bef922a0f541ef82ff06ce17640f285c703ce3d84266896117de009a7b0c1e503ce112c02280269e7b0f541ef82ff122a0d9c1268dd51b9636fc1788bef17e31ae499b4bef8bb2171c02284cd011a2fc45f684df17dd3c3604680269353078c4d482d7011a471c73e49a983ca079c01381e305ae26a41648e6e9de31bbc03d4be587be0f545f24e6785923a8a71bc91503ce07949a785d90b8e133411f836700862584013496b920224f4110896a92c311341b383cd03c20f540f18dd51e42129449589611d0207ac11082231c5a23dc50a81c7086d24561b381e503ce3d14226891512a308fc0218026922b3a1c6ec8367049a0f7c0f283cd03c2079c0f182e3000a0b2471b8979012225340138951122a0884471494d83c2078c4a68913044223824bcc1e503ce25dc4bc80269c6f0784020808d1c62389e0f58b389c130c3c18882bd059210bc0028f0d00860a643714deb9bd63cac23f8f609bd7120c2448f269bd30b5c6e24de59c6e06c4713436786ce03d26c1c07d272621ca644cec508fe3af2636c05b23de21ca61ccf6b08fe3ce21b3c367139a37a21b3c36713a63d325f2c3012aa52db601580311ba5274e37a807a939b1bc403d49cb9e42120c7a4499ba8423d323dac04d2a6d15760f182d71d190d9e03d855d0de20d9a296d4211b42121460a43678aba0d9c2968da086cf0d9c2ae848b0a5a3d123c9c793090a122c79347939b4a11f46ce455d81ea0d9c126807b07be0f343c982e313a61234242855d1bb637246e98dd5005e19fc260909b08ca385c6e085251b7e379402b94770316063c644455d87be0f54015828b1c2e0c142ae8eb31e725144260909b100239049ee8be48abb385c4cd855d1d5a1ed4704499b9d461ed46fe455d9c2e0f341ed867f188e130402784650a4a0d5c2ae8e1d1bd61ed61649451284a37422aec3df07aa385c182802b0d5207842ae82c91be6025402b82f5132e029463687b50216384a4cbcb6d16751ed60528109139627343c8455d805615743da934728a237cc04a805705ea029c4cb899b187204243c8455d80561e9c40e8f971ba20c3c6f6855d2ab50a2e01585d90b9e171c2ea8ea71e423d547a482c928a219fc62384c1009e11943fe88011c5a149440f93dd1eb20c3c7cb874705de0bcc72c8f5d05163b024e9c793049a360c6da8d91059251443fe881f1ba2361470b8da08f270d9c0f281e7269e1e4c6ce84811b4236a422693bd0e9a36ea3c9c1e703ca4d3c11f824d07be0f5424684851e56374c79c8f2100561134013804d1c56385c1828dfd012a015c17a90c71caa3e5c07c89d713a61e4a70bc3df07aa079c0f180e126660d62709c7a700f137a61ef83d503ce078c99b86a7060240da647ce131c82399c44b80f9031e3b4c0ad835b265d322e7bf88231e5531ae02b80591c123aac6f64c15a8423c825b6d329054922d662c8e548a5b05740774367849a3b7c3b1807b0a5a31ac45a8b6d0d5217642e785c70baa3a9c1b3880500b6015c02c8f551d82380472c80a920ee0dc41554b6d8bb207942e381e7269e13347908f45047e07940f081e717aa129442d8a2f182a2db43d7802704aa02040268cb9021638b245acedf00f609343b1852d18d617640f281e10b8e17540f3844d116a3d846458ead047e4d3c0138f2b099a01345ea84a50a6a38dc42d8b6d1a6a0434ab34c8b86ce201402d80571efe3b24ab18e08916b1aa4296807b049a3b7c3b18c6b116a1bf232ac6550dc122d6226802b03ca079c35a869f19161e9c9ee9311115a22d411f8681269e323c32f8de917aa4d04066868d1ede1c147b94de98e9a1d5c7a087051e7922d63a68e171169323e0f281e7047e4d3c013804d1c622f547154c8b80560204a00807d0316016c02c8c591c96558c6f64c6b9bb637546358dc90cd200bc64593dd115a1aac345868d1bc622d42a993309917020403e818b00b23222635cdd5089a07940f3823f0d024d3c0138dd3005201346e08c6b01023e5c0c58c8998b2370a635c7a727ba4c4445680cd10464d046f28de30d1a1a3c35a8de91b961c149cc4b49aa964d02296cedf169201ec378824d0bb2173c2e385d50a5a375475388051ea914b603d86f11baa3d540f381e5269e078c345852d18770b5c73e452d8056199c9a088a9115a4c449ee845d0102141c0c5852d1c5a067c7404b498d5201ec378824d0d7e078c16b83df03c20f540f384f509e64cdc35c86a706020384aad8b4917da) (ReplayFast.packedGroup 6 0x3ba2620c0a900aa3bd46ee8ecd1f1a00ac6c1428b851631047a64db18056375262dc07b0de2316a620c48b1e8a12142608f2096ef199c22d428b9dd23d346ea848b090a12347a286f10515283e77a84851dc9252e348887304da22fe17d8df88f9b3b3476988231d791b0e03780ee8d2702a403795608983130444c42fd80920bf2076c06d01d90826031820885fb1a0416f82608413038c0544207807e024a0abc00b007e02a2055c20704121f3203dc07b015638440378f50815701ec0558e6500e63d42055c8bf0d260bf479a807b0016055c7b48087015651943618687054902ae03d88bf010e02aa45fc0c50d263b441ef83d503c63be417f82f116ee2e32349c07b00ea3d4217ec1e305fa252c6d8803109063d447bd807b00e6399400d800b17363b449de8e91000e1a4c45f49b18536446a0cdc2f103360d743dd939304d1252e4d8807b80f6440c7c481571ed20f7c0f283cd03c2079c0f180e91b623a4416b84851e6a4d3c02584c3141d24b6292872c82af3d440ab892d1bc2012c4a5806917e1252e4a58c40973707940f3824100ea009a0abc15709ba171c2ec84cb129624b46f080f307be0f340f081e7007e283e17280c292a319cc01e938d26f1252e77c81571d6224b46f084dd07be07941e681e705ca25440718db11d2200bc7a8806f1736009c1208ed1129637640ae8e65141e3e525cdc92d1bc2038c6d88e9103c6012c79a847f05ad25460f085c703ce004ca9a80c282af2e6c4a88ed11ba601546ed8db1091611fc2448dd91ea23e2479a8f7b1cca01bca018e111c7e00b4aa6829b1f2e055c78a4ddb9362374e4968de1009208fc0f281e72ab925466e98db100ce553c4a84dd3973607940f3847f1ea23cd403a934e988313740794b77840a3a42522c19b010124b65cd892d1b62028c6ed492d925a38440518c4092a307940f38950925b374c6d8892d09ae3e54a1f8f50925b374c6d8892d136301a47a8492d9ba636c426e85d90b8e028c26881e503c2079c4968f35094a29145bb492d81460f7c0f283cd03c2079c7b0934f125a291417580a513612dde5238b77004e3a4402081eb1c7d376e26e85d90b8e1344245847f1f123cd433c8469001601ea6ecc48b09123d447c484771ef5033e17d869109ae033a6e9c077018a028c26e80ec9b97166c9e44dc989161a3c7d04dc59b8a2efc1108afa9b8b08b41118aae9b87078c2718dbf85ae3a02620c06300f5305e037955297ab002c0704b8ba3aa116a5a4c06d01c12ce63c98b491e4d2ade7768f6b10e63b12507c19518d9274e0348e00939f12142468f2a939b305c5f680cb17252676477822112a91ef603a87bc930b02a40558d8512c301bc6d0494d85e6512c4394009801204621b3c89d0c4902ae06280ea815302ac27980a8849b00f43398bd5157d02ae03d836701521b8c055808d0499245e7908f4d09023d22126c07b01521bd44b081e703ca2534013844d00f60d9c05486e3015609341e683d5130a1bc448b8293051e10e44cc899c935310bc507499d90b2269a48bc3df03c20f5418080e72ab6245c4ce80a5139d26160f381e5129a009c03d836701521b8c055824d07be0f3415e82e3051e26142268f4c930b113437880e71d8238047aa89799fc64e146e8496183ce07949b1894d80f60d9c054824d07be0f5412086f10602039caad89d48dc719fc0228c40815702a41b3824d07be0f34055823f05c625dc37182c901ce09046e583d52a7e36fc178897a8dc7194c11f8f6e815702ac0548367049a17641ef83cd03c2173c2e385d503c61b8c021804105c625344c2896112f2372470e81eb1646039c0458df305ae08142408e491d4e3164756497986ce1b8c1e683df00860b8c4a68985008209344bc82c91b8125e64a683cd07be0d9c371804305c609340f089791ba602ac0548367049a0f7c1ea81e301ce022c6df82d7090237546ed942118b2378c1828dc305ea063455c498583c2078c5c58b390442022c55b49798592389a4a6c3670dc602ac126894d1b8a0b24a2887fd103e3a04a108e171d2a37446f8494d808639ba4a5c1e305ad1b8e0f381e5004e1924226836703c20f540f1891112961b8c131809325f626141118e808dc7113412683df079a0b8c4cc897881571b8c0558ddd049a0f7c1e6823f00220b8c75782c912f11b8e37189cd01511b8e0558ddd06ce093437189a907be0f54182894c935302a40738366929b02ac3de8f4c8dc73e341ef83d51d9a0c0417981e503c2079c59d897d004e010474681eb1c7502ae4e980a980f6253405480ab0dde3d92055c3670156090405481e503ce26a402186e2935302a46ec824d015625344d486a1050e0bbc1b3800528a21ff440f8e0893530d9c0558241015207940f3808d0dc7009c2268f4481530d9c05582411ec209340f281e701521b8c14b828f1352113478649a993523d325ead30b08b526a62ec85cf0b8e17547908bd510b61e64a288ea6931311f479040a9815625344c480a901e126261b380ab04823d846e981e3052e377423e8de8929b253437e46e3929a0d9c0558241049a07940f386e3131237647b289a9089a1ef401382ef00860014628d2af28a126a67a2898986ce02ac1208f6103ca079c4d48043004e11344c48c51094a3752628c44d1e4126262ec85c7099a26224d4c24d06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x7841ea828b00fe504c50781d9091612143c989cf1bb23c8417b800b0052011c024852d1c563a8c79c8e17060a19a46fe805705ea265c2ac807918da1e9c3d28ebd268e1f2435393231d52093c755853f06b604240ad8e548ab3062c0c788b485ef113403d81e103ce2e6c0618ebd01ca0af416f868f1bfa3a8c44a802f25a6220a0ecc07f051601eca098a0f00ee0f7c0f083d503ce078c798803108fe3d347b2844d098a07645cd80c31d9a039416f82ff1ee63a3415286f116762e347c6822118d907662418f771e9a00c41ef83d50016011c4cd8e3b1f1a385c706830500ae076403c8c6d0f4a3b343e486a726463aa4755853f06b6508c73041d98316063c62c8e6080ff1574145807700f607840f38693089a01fc0ec8029006200bc0168b9b1bb21fec061879905be15620ecc07f0d260a2c03d868d03b20bdc42a81d9089a2e6c0258c1485ef0a2c349868d089a0bdc5cd804b008e01246e442f785161a4c03f868d03b201ec0f281e705ee4d3c3cc80051ed63bb476286690f650bde75e87af00b60bdc03e47998cfe516217bcee52ab61f320ecc07b1bb2028c0ec81e103ce002c02a807500de030c43882df188e3a8c03e8d811d7a0bdc6fe468d80fe1a4c145807b03c2079c22987990d1a002c02a806f10e2131437880c3057a0b7c03e89511d3e2fbc3e648719dda225c762468d8f3201fc03d868d10ab1bc4762805b10aa1a3c42d8871112f381417c889690b71bc403d485580f61bc4776468d8f32199c229807f0d261134145807707be0f54180868d1d723bb477d805b10aa01241528e17117e2fb242ac07b098a07940f081e7004e030c11f82bd12a23a7a346c7af2ab61a3402b807d0f9b1e949ee92d1115a4d243e6468d9bea1a343d9c05b11491ebe03b80c50d1a03943458ec500b62ce23ccc28b0d2611345cd8049008e199c03f807b1bba1e6471888230de239023ccc693089a2e6c14580470092199c6ee807500fe1ebc3d387a526224d1c96887c908ba213ca108075089a2e6c02486671b06011c03b83df03c20f543cc83050f7a3aa415583a506e21ecc74f824f022a2a623d9c6a718d601d44118c8f0a7e4c8a3ccc0c50f311ebe2268b9b008e01243338ddd0d4e01d403e808100ae069c63595630f33208c346c5d90b9e171c2ea934b01ca3daa03fc6930516374c03f800b0096011c0248c17027636c4ab18dc90cce377441193411d66390434687b31f4e3c5c1b993ab05de315c42a885b103e1ebc3cc83110102093c214818b2685315e41180cd109e3e8c62b8c8a9bbb002c0f188a9115a4c449a393dd08ba01f404080590316360c70d955f18b237926c1cd831d4137260f18ea31c5619a479c868b0d5622a4456934727ba4dd40408f971e0a062caaf8e549b63137403b80f29b0704441274c17851601fc023800b1ba61a4c60b807d0102016c02c818b1c3e392c62c81a71d91305e145807f0092011c02580111ba61a4c9ee88ad182e360c02d8dc89b074f7445687a72622113403d8ebd0f9a387c35a869f019a4d0476b868d0cfa3b6c382865e982f3a8c74e8b458cce26de34786aa80ff374c349844d051601ec0f281e7173626dc25084c900fe2d1403e87a70f4a4c449688d8326ee3a8c75e823f112e009c0378db0968b07940f3805500b6009c11f8e9c80ff0a2c6e989b700f613242508693089a2e6c03b8247054a01fc5a2807c80ff01ec26484a10f4e4f7498888ad26ee01fc75e4b4583ca07840f381e300aa016c0138ebd121e25249bb88551ce6210c5a249b78d2611345cd8dd3051601dc03d81e503c2079c06182bd05be0a9460b888310024f7403e808100aa016c0c58027136e39ca60bc07b03ce078406182df089a2e6c74f8e9d00b61a3c03e87a527ba4b44456889726924d0460b4dd38d261134145807700f600a4018802f005a2e6ca0987fa982f36c41778c168ff73a8c715868105fa0b7c132834705511a4e145807b03c61a4c3fd8029006200bc6e984c91875374e0f081e701860b7ca098ea28ff737746e9807b03c2079c7a284c501ca030c70082bd05be015c752807d0ff6220a6eecdd31bba1e9c03e808100b6015c02c8e011d8239642398e8106e206ac7844ddd80f617640f085cf0b8e17540f39311268e37846ee93770942030c15e82df11063a9a6f0d41300f537760f18c3a9ba70124023804b03c6374c3d3807d0102016c02c818b1e4238b47528ec11cb2199c3d9955f1e11374e7909347262201ec333845d0a0e38b475280cd049e3d6419381110cfa020439693dd0e0a22b47ae868d2681360e25084c509923bb49bb8ee498b707840f38d828d270a2c0f281e103c61a4c1208dd31eaa1a2c62d88230cce22a4456931127ba117403e80810a0e015402c818b1cb205fc1b88f09034a4fec7164c5b80f607940f38f210896012c0138c5b00aa3e826edc2bd0185376626284c91e4d374e03d8029006200bc62dc5d903c2173c2e385d503ce3a9c62d8f209b6307840f38dfd18b637ca6c1c0291b051a4e3498ee89b0700c40178ee51d3e316e2648c4185be030a349cec105161a4c0f182d71d291a4e02d807b03c2079c43988a5129a203433382bd27ba01f401480c309923c82145c0a90d2655840368ec1015255840368c5b00f61a4c1458c411b6202a402a807d0f4a4b449a48f5505e6) (ReplayFast.packedGroup 6 0x25401980088c7318440a7820e8c3f108c80d455d82d210941bc44e7843a0b5a262c5f103e9116e30181fe87b71b7c3c143d580920b7c13242f78c1e13dc69f85448517016c9a44209809e33a20f3c06501fa06ec0c241598b2a164c2c08d4682af154c39e40ed8666093a067c00b266d01e603580e08007033c07680f300f61bd40ab8003019e01e46d4898500f636b442d8db50d1636842268b9b0f32011c6ce8d8909021f2a0abc003019e03b46c280791b5201ec6c9805f1b2626146cb87990de236746da81570dea36b20abc667090222920a2c205171903b600180cf12c201e400180cf1b5226142e785c703c603946d28d8f0c5a187c0768d9d08f60b5a09dc3ad054103b60f281e103ce078c225804b269e009c120898f1272259c15082230442287c1d688fc819f082403c807b07be07841ea81e30276055c0348067010e021417f80cf08a6245c3778e8101da556c55c8b3b04422e32067c07b00f204ec0ab80691e920f541ef807b00f204ec0ab806705fe0214043806500d2033c3718ee51bfa3af472a8e8105e2066455c40cf80f201ec0a294131e8a015403d84871c0237547608f4d012a1bbc0678f5482af055c05486b901d2504c99b81459e923d1423d8f208277055c03c81e50b9e171c0f381e3027602a4074862d05ae3a1c0a28027089a28ec6e1828a828b078c16b8e771be20f54120953f13920bc4739413b87be173c1ea85d503c601a40338065010e021417f856317da230c7268e4b05e237b2076c0691dd101e6076807900d2055c5f840ed80f2000c0768dad280a000c03d807901da36b437a8da508ee362c6cb844d07be0f541ed8d850dde36d418284d705ea4cfc9de80751b760e0c2ae8d9281db03b4001898500f6504c6ce8d9700f211340f081e70f2613140728d8502762e6c0618d93057a0b7c7f18d91100e00f49a388828277000c4c2807b282603b43c980e51b0a363c6ce86670d52365c03c83df03c20f540058029008e0124a108d891b2236d418282f5132e04ec127810b021210cc98283111b26206c35393230f923aac29f81591b1504ee0f187f90ffa4b4440f8fe30622364c216822d04463aa43de8d99074a2a9a076c0031dbd01e60018da100f201ec0f180ed027602a4a0981451b7d0a2e0f281e7146228cc013414593123d1209dc0ed02ae01e403d83df079a0f541ed81e300ce018c17f8ee91d823d147008fe305e2202409d881f13120c3c33f93e526fa504c15e89990a4e0984132829906a504ee04389cc81db01e407480a902763ba403280671d8237547408e590d1e03b209dc06313a501e603c8f4c81db025410288bc80ff00f4339937880f301e434b869b00f61bbc37a800301da36842e785c70baa0194042856b0c62169a03cc07b0dde000c03c807f01db3ba45f283df07aa0c0405481e5079a079c6d0955b007e10f4076829f10b227144e3802681db07940f3897b12fa009a03fcda101520f7c1ea80e3052e0c14143407980f619d40018da1010e1ac2001c07b03ca079c03b807900fe0bdc001813b04821bd4145844b282603b4013413b80f601e4377807b00fe0bdc001813b1396311caac413b80f60bdc0018f55027601e403b845b0516504ca0180a900aa03bc03584e7101a4f740a2802b005a3702273c8731d8105167168f971cb1000e03b8003015201bc22d80ee800701e40018055267d000e03c940500f601e4377844d00fe2e6c03d941300f2000ca2784e6800701ec0018031028a3af47938dfd019e3ce2273c44d00fe2e6c09d955b07aa0f7c17f82f700f6504c1ed845b191237ac61c8c6d277a0e0c273847f1bfa39547a084d70abb0da463b44e79cba0654743445b80f61bd403c42f780f601e437a855d05ee04ec03f807900f607940f381e3089a2e6ca0e845b004e139c3468c3b089a2e6c0f381e5004e08fc31c803100fa1e94968887302ba1a4a31cc6391d791a3611f807703c2173c2e381e300b601647628e731c9611dc764862d035a187c47e898f1272259c1508223075a287a273c44d00fe2e6c273805b00ae37d2273c44d00fe2e6c09d81e703ca116c013823f05ee01e403d941d0dde139a31cc1e103ce3a74361868d12a1116e17b807900f65074226807f173604ec0f081e700aa01cc03786ef2ab6139c17e82df0536030c25087af006201f43d387a526224b4445b845b156e18dc1368df51da618e426b86e48f5f395475e8f391e0a1a449ca44e78d26139c7938ab700620be2349c1e103ce3acc79c802f12a201f415e87a701864c44a2144e783c2079c34982bd0186128436188731012203442193dd09ce01f426b80311bf91b0e74e8ebd005e50b4a1b4693929a3a744a88ebc85ef01dc05486c3027602a402a807b00f201dc6ea802b00fa1e9496880ef00da3b0443986ef1ea90516017803103c2079c6238b6d1d461314620413b9dd21a4c09d806f1bf2113403f8b9b1d72016c03c807b0dde3bec17b8dcd012a033c0a242f7a83a0bdc7724693827601bc6fc844d00fe2e6c75c805b00f201ec3778efb27aa252c6e6880d18b651e2346c4a11bb504ee03c807b01525074772813b05ef11fc0a2407f80f601e403f82f70abb078c6df4559846208ac547452d844a2a5a17bc00b0152012c37a828b9e4211fc7a241d98ce64f1203fc00b267e01e603b807b07be)) (q (ReplayFast.packedGroup 6 0x2ce65f08221170d2ace5598b38906f106441b4cd98d0a1ca2669ccd31ae63362669c7151de12f762ff81fe95672f745594cb39d3e3b046594ccd848a008c00c818107052bae6668aeb0aea334a71bc4191c6d3c162fe93129df70fc42f592ba9df30a0c4e68071039d3bd60ed81dd166502fe3018129017d2dfe0858b7e9de31c4c6664eed81464c1a760c4291d813ba61f48338817f02fc0fd4ee5a6023b4213bc2771cc91c2635187089dbf221c2a24edb89ee11542874c5982222dca41bc7e9106e316276bc2ad07de1e52769c3ff274d316618b838918b13b461f987789d9b193c9f74ec990520ce2762c61b0bb50caea90953b02850b4e409879506560b4a760ce9f072e2baa75ec40b07c9360e3578d829d730fc47188e4a80a7118c0294eb387120db26b9c7191ae53ac620b92c096db16045b64e3b87e2076c413882f0f561e7c2d888969c234c2444b4ce587e2042c71d88968e5f2da45808e110216442c39790b0994f33946538cb299cb0e4c1c58ce48e5f4f3c3974337862e0cda282c5050e193abe38a8dcc87b7102c1ed4b7f82222dfa129d2f31c95023e129808f05553ab632286ec9c6304547184ea987fa3a52753c32106f93a9636b877c9d4710446804ea1829e06ca732c2a31cca0aa274fc393072a2c0274ec73d1c3648aa74ac41d29891c5e38887170c813a4608a8e8d8e320ce2743c6990cbd329e1c68ca682fb10940be4e818e0a534439d42d186520b4273ec301074a0f6435c4a5194a21f7273cc7d90fba1eac41594f69ce70e8421f4e67879610da732c04319551f563ea882e9a8f0afc1e2455da94205a46a3855c9cc30c841f24e5d85ca012472cc67b04c5395608a950a9c970fc42f5811503e5261620c89849c83190c3944e3f80a247c271dc7dd10560cd271bc1530c220db4a57820e9c634c2419c4dcd8be20fe46e684c49c5b0ba41728e2b8092420a713c049008e0d3a70fcd011c371ccc6bd4e17a81a1e62708cbc3160205346724e0d880e5392704c00b027d305e9b88de884ab095460b4d41880e1c942fe878495eb2bd47044c899bd2010c1a74b1788464172585cb0b0b2a16346a04b0b962e16245854af595ea3222704caf519c9381633d867706a92f760a8814d17b937a61a78de904c1380613b83029bfb1dcca05420b8f2a082a0bcc17902e6009a6fccdf500e20bfa55cc771157137d618282ff0d420a226f9c5fb269926264c48d7e9adb16346b64df189f6504c29d4ded871e1ccc92e4deb8fd229463e981b2949b293452880268c7f37a431f834e9bd30d3c3428352932f0c6c4cb4de5820e54826cbc6110aea365a3f6c7ed0789378e2d78d689bc3010409f4ddd8c021b5c3c24ddb8c32087a6ecc42125f537562f5810d0b1a145a0bec61902fa087a6e9c6a30e75151e39984f70ae6054c2a34dcd8fc6363a6a3cd4706f9372620d8be09b871ccc6e0c4f70d1718443454dbfa2a206e26d8c5eb1b6136eea90834b1a1136d62f583ed1b6304340f94c0f80c6019c17f434187b20d041724ac19582303a4cdc76f0806266c17285c706921e126d6c69d0ad536a60868b729b4b100c39186dd0efd367636c86f69b2336443f44d9987f24b826cbc4f70d15364e18d83789b231f4c0db4d8f91a21de26c5c21b00d608726c4d16520d20bec8bd4d8580ca05fa6c1c6ad0cbd36061ec82e2818317fc0604d478d4a01b41434d3f8d2e1cea674d4a316e5323e41987d8991701940c24c89871e2c0263bc87d0fa131ae033828898b7019c83a4c59829a0db262bd50d1d520a0c038856698a705ec10c4c4184a20b9a61dc6db05cd30e68c49157059e40aa60bc12f069d3056025853497e3071410d420b8fce082a467c8cf09892fbe2df946a82bf059c0af4bed82c252a206fc1e5063a4b8a06ec0df01b92f9612d812f06a92ed6a6f88150fbd2e6e0918135004d2bd61cb838d15e92b061cb8ac0971b1ad41724b6d82a206ca559cb1b02a62aca06ec0dd004d2cee08f802696732bd467e814f17690ae697c82b907c92be620a841117692ae618f83e4956f191c321873e85d70bac1ab48b391661ff2518c3e525f20ad432f499b8806266a507c04b08d9274e00e8184939f4b4c12749cd80ce0a0a4e4c2b10806000c97482e2938f096c173499b85ca0cfc1f246df8bfe1b7a4ccc4150421265e21283e493131e24698485b880a216a4c2c1530273184410740c1880604e4060820085d70f6417548179092205a123c247055525f615882e492f71ba4375865e92c31a4ca4e4951807251da0cdc05b0335252e2ef94e28a4711f4291438188fa0e02076c67101d90efe2ca8af8811302241df48c381b2314a460c4e129a922fe117953c916f1844aa348b5805a3e5a44bc3f1276513e620194948633017c9fe423d889213e20efc23d0631025e0ef80968f330fd43cc44c587f21312066c03b0199225603288c091070fdca704871881246ea42dc5ff26a1216622693bc90ab108446447fb87fe07f21eac68107a9082634182088f9b11345cd47cb80a2478a3e4c40127ed1ece02891ce8f5f10845af47998bde55123c9c5ef268a5512372c6170b3a18ba36fd2c303fe026409b46c38bd204341fc81f28d7309cc9da45d18996133c2e880a30a76041c0f74693817253ea346c0bb2a511a2e9b5820e80670f4c1e382e48013) (q (ReplayFast.packedGroup 6 0x37ec78c815d1e150bd628492d110e6020c70c8fa902ba3d7a07ec28f1d860a3c14c8ebb08f24e52066c3dd07ae0a3c14c847906f6113402187730ee217142e9823f168a197c75f868504ae3b640668e2103ce06ec07e85551765000617a847905ea000414782990a12214445188a926224b443b9889b08ba200c179884f991a3d5a401cf0b079e0f5c21b8e85085a31fa22ec3e10ee20f5c177830104d61a741ad8b450e863c942ab866708ba3d2c283884f26f638bc7ad81bb1005226e1478ec285eb0a6417a8f0b0ea71d547af42f5851e0a6417a93210ea6226a63ac6810dfd1d4e9908c750ea63c7a63ad32106be1da47c342f587ba0f5c147829906f6142442892d10ee60f8471282ff18ea0bd47f182f31dc6385217ac7731bee0bd47718ed49c4b0f741eb828f05320dec1f08e2518ea05741804e25851e0a64428877305de389476e82f31f523b8e34f86ec9c4b0a6499087538eaa1d4c78848519dc61d5478187691de6506c775450985320a743b788510a123bdc771875f1dfe1a143aa8f030ed23bcc9f28ee7262e199c283845d0a5200ec7124509914e214414c828f053a228c2848f4ea76b10b40d08aeea7571dc439c53778c861ce2646c69d0dd92d163b98771047e112c343865e8a130a741478ecf05321dcc1f085d707c617341eb85c50ba608fc22693771e662d147c9870928361a147bc85331f2214249bd80371bbe038c17f8e0f05e232325a2c29d051e0a642268f130ee61dc41eb83dd047e1cc41bd8b450cbe1a143a58f90a70b0bbc3764b459d9e0d7c1f083d70d3e2d129bbc44d1d9e3c4c3b983e10bae1dc41f185cd07ae17141ee823f0d0e1c2432f8f9306f61a7c1af8b4586023e3c1798c7491471dcc2eb83e30b9a171411f9377089a228c34387092709228e4518ebb168a3c1a451c44d0ee6175c3b883e30b9a171411f88a30e12197c34f93ab0eaa3d0a9d5c8230eaa3ea2451c6810d0a228c347875f1db1228e451875f1f314dde9bb93ab27664d0479253b38d1e3b0a9d5c7730ee208fc22586870cbe1a749c253958eaa3b729c2d385271b1da43a98f1ea70b4e147888f1f27ca1d1c78d53858ebe4e149c5c7551f0d4e169f287551f554dde7858f5710461d7c3b48f251eb64f947a54b8b8cce199479f44ed894619ac5c584eca6eb4b4c03f536b88021e02186d42506194d8e1659378a6a34de49a7d42506254d36341923ea6970ffc0fc5349821a29446d8534389e61b6c37d533d84360b5a999c6170842086a994c14d26da0e246f54e2b869238aa29ec065008214f2991c0bb099d4c2e017807ca603016c03e52f3853a0bf2974c00524b2436e19990daa5c7493492184831fe54b868f6837884a7094c21a4bdd87fe2f72704c0171c11307622a8c1ca59b07c4960c86f0c494aee200877ea4df177c3048b7327c6189291fc5f30b2e4b32901cd99281a083a8e7c897281a18e2099c31b073e04ca84cc6992791151e3088546a10f089c8e742138832084a21dc3ff08752fb60908bec8dcb17cc37240ed807203b245fc3fd274d14161f888be864b0c9428243df87be000c35f83cd05d14216017800481570774055479387ea1e4a80ad015121a08bc46e5015844a08a446c4ffba47e030a79ccffb08fa405279acf35210a426417990869e6b3ce479a9202a47f007409f521d8466236a477c22b11dd47c61fa81f4a3df18345ca4f6b878e0df27b4cf691ed5478e00a800b0185299e2bb858314cd059608f8164a3ab18343048bdea39f105431c51c78d4e197a8ddc04b08d1283e2c9858f161d13262648a0e85d70bac233517ba0d2400a8b5c643264945962038784a2a30f441e38350a23712a4817506f847e41ba881c6050f0913fe1fd939c824f13fc093509b890a49ba4cbc1e3132d350636c8d4097372e6c96150778b1e30827cec2f31f3922ce45986c497cb100c12d8be506820d3a83ac3ed03e941a68349290a0df090c1725069890a498a82ec5e10bbe345280dc2ed099d059628181649f4f540481c942e9f4705c46c94fa18cfa4fac3704f9d8d2250c2691cf9d15fa15ec6914f9d8b0e15bc57f4f9782a23e56399914a9f1b17942f085df16f10bae02882ea8683100c1a04f8987a6086a7bfc6010995195632386549ef702944664b29847e2ca27bbc4690022197a713ce270185342e2c78d0a863b02dc0134127863a049a7b9c64b0cb21b820b2c31d02c9136e32184da9edf060c0824a31880628c27b5c955044a247a7b4c22b0462242a7b2d177234e45a48d8906f0702464a59dc04716752ca612082a09553030c07a455988064e2a296c5590a5a1564554822f1651156611985588a5b08a42964f618cfe1192507c67f141d3d761e883c706ad3d660208b3b01252c562c98b149eab1f941074b158af2161458a42eb8806012c02782ea9ea315e42c28d229e9b0c7408f81049e9319ec9c74f4580d601b46c94f4180d203ca79ec2f505e245aa79cc2f505e2487279ac2fb247d3cc632786430e4d2ac62c985851561116e05d845a91df08a44774f2b8bc617842ef8d549e4f17040824f218c12150a4e9c01513a5233636083f711993c5ea068984842718440a982129e2b196c324872c9e1b02440794f09882a2f8273cc1db022a39e47254ef18bfa12d43c04ec18e323ae274fc581029e37ac31c4d73963e) (ReplayFast.packedGroup 6 0x1214a08426f84de4b44453880d27ba06c43478083053608fc44d8479089601443438b450cc6213c62386f708ba1a744db46658e8e001a331c05b0cc619943a18f99091641fca098de6909f213c24586aa909f1dcc2eb83e30b9a17147a38f710e123dd223cc083113609bc96888a703621a3c23c8485268111e63ab8f3e84df016c0d8808308f2122c242889b109e095c1378ee71e4a21cc451426f88961a3c02d826f06b61dc411f88c510e6253422e92ff136f3d6c4d4c7471ebd25363b985d707c617342e28fa51eae1c243a38fa8918b1dcc2eb83e30b9a17147758eff0e124e0a427c84f1dce2144777484f9fc621cc42788511e4a228e22e8f3a90a30be43d9484f9eda3d1c0ae8e0685f301441f083cf05f11d0e33186651f3213047b8447981061dc43b7884f03621d0c45188ad27ba11e402d808303621d0c428887305160bbc79d8f250ee63b8a451cb8b136d226e3b8876f109d1d0e0d880830e8621463b8876f0eae213c77f474380b606c4347808310e621443a18349068e3e947218665005a11d6355847526011d0e02d88730d0e112c3b985d707c617342e2823f0e863ea43848f568e87016c43987710ede1d1c3a148518362020c5a2869d0d3e1dc43b78f5f0e8e3d6c427c34919b11d0e66c8fa488f300c498041b18362020c14d80011b5e3b3c02d8ef708f23e3c439880d129a4f7415e807d006200b47998e3d068e1eca23cc083053611e40ae829b1e9d11e63b983e107ae0bfc376869f1e9d06c6041829b000236bc7678ef707c20f5c0d88f331e9e120c7bc845d06023e3c1798ecf07ae0f7486388591cc60e0c7c9836918f911763b983e107ae1a7c0ae82ff0dd906c6041829b1e9e2d14041829b1d9e00046d78ef703621a7c3d98f8f068e38f40168c6d033e3a3a17cd467188e0ba20d8cb450d3e3e3c15e805b129a3bda041c08300020aa2041c47901061a5c11f867b0d521d0a041c23f0cf61aa422e8479010600043b98771168a197c7928031036203f417c87438ea23d7a17cc7710e8506c63b882f90e721cec2ab817103623d2a401c43913510be6761805b1ebe0be49cf41b18362242222ec45d000208fc6d7867b0d52368a3a1c5570e711aa63b98771089a3a1a348c7690ebe3e0a284c1b1034a38e223ccf0b0ee61dc411f844d08ba3c4c33d8e8688bb000435482a886f71214792408387ba0f5c1bc800107c20aa4041837b0d2a1a6418084791e3e3b747818e6d1f520d7422e447987ae0f741bc8f0b07c20f5c1808eeb1d863d5c1af845d85e631f21bdc23f07ba0f5c1bc8001055219ec04187730ee2197c22683dd07ae0de47618f5f14160d7c1b48e5281fb3d2c79284831b45020e3b88d3e80030a3c14c8083000203f48a3837a85eb0bd4797847d1ec50dee1bd83dd07ae0de42e685d30ac61cf21bdd41b27660f741eb83790ee21dbc7858ec31cb61cf429f93c71c5e1d7c39d8f5b0c8614a439342f58902121c794426b9e861d5478340fd853203f404141e78a5a23140f3822704422da20f3cbc3045a2cca07ec7650e9a3c7a000c001218e0a640008479010609ac000829908f24e3404140018106000414c828f05ea03f47a584871e8d03f614783d700860a64000808301fa079c3438469079e1714a2c843703fe3a143b780910a1213c4296898885eb03f40f382ed0a4e11720f3c065079e0f5c1ee82690abe070c2ab850906f610dc9968f0b1dd63b0c7af8e2f1d0a0d7c9da40fd87ae0f7407e837b03ce0bd40e1818308ba14242afcf4708fa3c92284c5cd07ae039c10e445d80860f841e783dd0d0e11a49f283532906099217ac3dd07ae0dec1f083cf04d21a1c7858eeb1d863d7c7a5835f090e3d1c3719459086e3a147a982e91bae10b41668c4484d74e2c78842699e96120479240fda7663c2c7758ec327561a747ab82f30e7a0d6c1358809103e0c442168e8481070a740418f4e819b3bdc76783e107ae0c047c782f301f9020e14e8ef7051e3b3c14c80cd01063b3c7898e6306ba0f741eb837907c209a40ae830101f909a67678f131cc60d741ee83d706f20f8417a40cd853a0a3c76782991e260f841eb83dd08f23e4c1bd835f019a09a417ac2ff01fb3bdc78983cf07ae03f2134c0cd053a0a3c76782991e2611e47c9835f07ba0f5c1bd8ef707c20f3c0ae830101fb10dc747842d18e5033614e8ef7051e3b3c041c2f305e23e3c0ae8e0e80030a740008f4f00020a7428492d105323c4c1478ecf1dee0334731877101fa383c178805f063209a4041868906b6157c7c940fd853a0a3c14c80011dee113428492d11e263b3c3b985d707c617342e2823f02ba3e3c073869105e609ac07e835f0e123e4a07ec6810df103363b98061270e0d74439868904d24e147c740018a124b4414c877310a20004066868f1fc60bd407e8e531bde018c22e8e6d1cb61596351835888bb17342e9873106be15941358e5b05e64cc473442f59fc61a3c17a8e531bde1174736835f04d6396c179815d1cd11176a0d8e5a85eb1a3c3b980fd80c24e1c9f0826d10e63c6478f82ef19190336000828f0b9a0f5c99e8e7480030a3c14c88a311524c4400086890d1e03349d940018532142442892d10ee2000407e8fe304de0d6c17a845d0d46157e2af874288bb4b44439826d05de1dcc42742f58a124b44439829905ea)))) (q (q (ReplayFast.packedGroup 6 0x2cf40868aba80fb015c245807c849719b445893470d8a092c3ba83270e5109ae1ff92f482671c940994269844608b4551424d894a09320d8c67105924abc9e541ab836206ac8ce425da21e15048d242598a6a52b429b42578cda4d8a0d8c1b10476121c89e8205211908ee89d8205211506c689c8205211106ae8cd8487233d05162f9862c819b17dc9b540c180a200043e6947080ab0154a2d40838d1e11d2004c2f3001102062168c088013016c9c84001801200046104075983e306438d8bf880ab0134a2e40098012020444c805500ea000433d87730ee21dbc11f8da31e4a11fc7a380830d36197c9eb86f5151a3d6c3bb8f5281070024040889900aa01d40008da31e4a11fc7a386f31d863d5c1f083d70602509c775408180020f841e7808129061f2a040c4f30002175c2e284cd05fa132a03ac07500aa3d3a03ac00900aa00041e780811c7e0bb403a8da3091a3d2c29285991eb604cc39e89a880eb000402a800901021f2c44c8e3f05da030403a84c30982368c3b7848d1ea6375c7a585250a4e3d6c7178e8503d6067c3bb8a9e81030dec6d14075a7023d1a004c00900c60194033805507ae0f8417f85cd043e00047018ec31cb63bac74282f102890026021805500020f841e780930012112c324865104c2098c349807501d20ba404082690dea3d3a040c09307ae112c328807525f603a4a0a81cd1e163bac6eb8e851d6e38ba03ac3cf07ba02042af807527ae3d3a004c0010086024c1f085d7079e0f740048083035603340d88e3e8357175c1f0800100860024041801d012601541e783dd047e0204a0a81cd035652fc31f825c83570004021809300aa175c1f08009010602040e693db079e0f5c05080d5086e095c7d38d931d863c2c7758e851cb60d742168c00810703a407380a0801300040218093031601541f083cf07ae0f742e9823f004e03dc04180cd01d2039c12b83271eb204140e08163191237d41748ef90dc63d2c7618dd71c063c94717823b00be11142858008819b000402a83e1079e06ac040cf251e9611ec7a34055819a0204000804300d2024c22683e10bae08fc02a80e901ce0284013825702ca4eda12bc00107c20f3c12e82630d020ba2041d3db282a041202ac055019a02040418001008601a4049825705ea0734a0d826a84af00041f083cf035506c69f280748107000404183e1079e3ccc0d5c7cb29062262066c0cd0106015479985cd089a08fc2e287730bae0f8c34387091f26000471f81ab1ef206c43a48f9083630d243a88f128357033404180551e661a1c11f85cd089a17143b985d707c61c2417685251f221d147c940cd80aa123406682ed0e9a1734226823f0b8a1dcc2eb83e30d0e1c247c385250eae3eaa066c7711e5e03343518f42819b1d543a38f0711363cfa040c23f00aa367c34385cd089a17143b985d707c61c246de80831b5e03340408da6819b0bb42438dab0a4a1d1c6dc408180020be43e54055889a1dcc1f085d70ee20f8c2e683d70b8a0f7411f8081090a015445387090cbe1a7c066807300de01a46c683830612361c6ca8dbd1b6e0da417d8c7c819b0204242823f00aa229c240847d019a36543b9844d0b9a17142eb83e30e1236f46d5800107ae0f748638d8d07060da460240cd847e1dc43b9844d0cbe1a7c34488a700020f842eb83dd0ba6010c0498261057a03349ed9415039a041401394bf0142039c9db8ec71cbe38d4787853f278d03367b18f8101ce382c77989791d9501d6a0a81cd06a501560408481090a1a1434086430cce11141ac907d00aa01cc03a80691b1a36546d58db31b72361c347845d1b6e1acc17d80cd109e36f2066c23b0e060da4320880f04e1020604180811b5e01a483e8001010602046d780690086024c22687730bae1dc41f185cd07ae17141ee823f114e1c2432f82631d9e3e4c34f81ab1ece11ec7bc93db039a398c1be8f1306c203320d5c23b064e024c0c5844507c2175c1ee85d301ce03a47078ddf0142017c0138f5901ee041471e800927b6142c7bc4083847e19ec354408189063de4040884f1f26226c3a28f908103431c789800107ae0f7473180811d9e0de41ae8c04810350f48ed91ec8003020c9f4808101060a440008da31e9e122c24684851e8e3d2c1378f248103020c146829103563c2c7a7808104ae06c2040c6a501060a440d58f4f051a3c2c42882591eae020441142598ee61dc49cc8eeb1e160f3c1eb880283631dc43b7875f19b23d6a0d5c23f0106229c12b82590d0a1a9c35281ab10a20a3414885090362020c148828d10a208fc453868503561a94353825904ae14242e683d7267a3a3a0d8c0750d22394c02c81b11046508478c46918ebe39ac52293dd115a208ca108fa48a1317142e98eab0a661a440188f131f223de4284956b26f51a463488f1b0eba3c42284c18b275e1422352c1ab01060a34148823f1e4a3c1c79988a70d0a228a0d5c083051a0a4411f8687168a229c3528f0b0ea63d3a040c8ad27ba02040d58e84914f1dcc3b8844d238d228e3af8f3e90a3000404182911b5e0a343b28d9a84df020c14683cf07ba0bb4292852706a621420d8c0312a95020e04181b104de226c3ab8ed8909f1dc4351474387aa03d2331c7711ba509be000826f0362198c3ab8db88d471a8c2a987388cc7226c04144798cce) (ReplayFast.packedGroup 6 0x178452a47c382224ca23dbc62510de14123c7c7e50c49114622584510bf614ea3b9c41b239d1d9e2718a2e8eab042c0d947538c1a05341c7936d0fd24b243e9889d03661894086844309c22972384c5e50bc224aa381cd090c92196ca90843f285200dc52146e38bd61c6497546c788161b643bf46c5881651f2359c4f30513180414446a59c961a8ea5185128d2302ec266464188aa464231fc5fd0c7b1b64a81463b8db225f2100c40d0401175e1cd90728ba7180ca8d45cd86d2495a29ac44b08a21c942fe853a8a130c5c1c587331c6d129e3b781e10c0a4bba0ecc1d90a1222fc46c84a7127914be08b8959045a2372284c1d90a12240411688bf14451426118822f117e23c2253c2331245110e525810d11ed0836062820c87c70ffc1fd891a863308bc08692cc861b1e245464289889e112ca994117822e23c41108922822f089c11188d881fb17dc3b7844f08a2078c14440a78c2a158a04ac3d3263501fe2109472806f045c04a8037094e192407e86510632029c22686b10dea1bcc14e82970ece4734903922724a2494c165807f05e60c3208bc095006e129c053844d08961d9c9214037814e112c22680370ec6499201bc0950632029c07e8649089a006c0098481006e024c07380e9233e48d4846904d022e485417883e323be0a6492781af11e2239c88e84ff04c90f8e164830d157d045e226904d246a467c149828f249e477c0d782c911e2238c1fe843707a60b8a01bc44d014e120401b8117249d00de0538481012a03f42269235089a467c07380e9012200dc84641178ece029a04ac0a7089a02541f1848108f64a1a04ac0fd014e045c23d824b089a025208bc6510c921ac407e8091089a112c07e829f24860c64053918f035e10fc4784095853e1d9c925405d853e1ac201bc44d209a025401b86490886006c00980930f7211ac89e90ed022e017407c81eb0c761f0c8ef878f04c653ec46a44a781fa0a7c2844319814e113418c84a70a6a142429785c5885e10c48b945418a8210c421992248a83460421791708a6b150429a450981fa006c23580130f72029c3288649089a112c9eb938f09ea14e42b385088a8312042268540894f029c07e844d094e0a7c29a84810a8348d4219919e8a6b1134225922d0866463a253c44d094e14be91384332305129e2178431089a45ca18cc0a701fa113418c848108f64a1c297829f094d14be05383190902113423d92870a5e129e925843123350c66226844b014e03f41f184a7063214be009801b01fa029c3288649089a112c3dc846b27ae4e3c2b385390c661422253c3e3089a112c14f8319863210bc91643e3889a112c932848724c10c66226844b24850bf614f843e85f70b246e6407f859601fa144c6170bb508ee2138b5e83b340544b540a781fa113405381d924260a4c926829704750766226844b24c6029c07e828923ba0764926829f24664a4423e868f250a039c074908b20960bec18c41d9870a1134225926305124774339803d04ce029c07e80250026024491982a3085e0bf440e9347049e4d8c55f81d9064e4a4c82590eb027a1bd405d843f291a4a141f18a1685fb0c4c18882c905e2412c071908a85f74b4ca284289814e03f414e8299089a493411dc7652521029e32886490d62004c053800100361924328844b089a245c97285cd01fa024c13082630d26498c948921308fa1a3c942891101d2039c825919d211607ac04a90eb117a06ec11d40a78ca2192422680a70d624a42053c44d23ba112c931803d0026006c07e80930316194423e928501d2039c8259233233a422c1649451012a1fe43fe92d10f6e3f8c053921303d60a2414390eb06b60bbc0dd88532275092e32886490d6103f6225844d0a82157c32486510d62092c225844d0a82157c4e582fd01fa006c00986f30ba60bec2eb829b22ba1714217844d24264a5402d8f9c85f70bf4225844d0a82157c2e986f5049600bc25382950b8a10bc17d85350ce614bc9494535889611342a0855f094e0a542e282fb05fa174c217802f0dea092c93d866d0a5f0b2c9a7824e894f150417e844b089a157c2e986f30dea092c226844b24c6484c949929500b60b2c9ba887285f70c9c17e844b089a15042af85d30de61bd412584a7070a10bc197832d0a5e0bec94992950eea1acc29a452f8c92196c225927d21c649ec396852f0e520b2ca8193130816269a2ebc24b089a47722e9c24b0b9b113491945c584961134926424b88961134125876725c5092e2a08483089a112c17e855f0de649a491686f50896113424192670d661944324865b0d620a5414d8759241a4744935805b0596092c40388728abf41a4246848324c9150625385410b1e2a1a2a0c44d200514d6335803d059622cc9b1450b950e11d63c38a8c85fb0bf423a450994ce29dc2b88a6a8983120480244a7894e13d417e44a789ea11d62269003089a112c23a847f24c511d6226928488bf109c10e43e1821a42e217ec2fd089a112c1f0445d890a40021f1c0250036004c01084df09c629321f0cff708f6400217ec48305f90f7618d840329810dee1cf8fa286a71f7443f85108613129c8ca42fd889a112c244926085f7192432d872905f201dc226844b09064b8c3ad929685f328f43c38a3a85eb143422f428d863218f436342718222042c5a0426f97f6)) (q (ReplayFast.packedGroup 6 0x4c9cc44b5802612d20a3c013028d197e009865e804f004c01347cb85363d223b3d3370c9a127a3a9c7770a1a3552384c04d22b91c0e7ea8483231d1ace297948c8d23149c0df90668cd7149c9aa465ba9b6169232bc04508cd19460098b291b05019e03382972829192634d829718d515d602d930a8a6b3b5c426450b82ba03ca275c66b007a0b2c27544a7aa2a522c65f41038202040c1e392c288eb13ec2cb853283e304340f8444f87f20294a76444b87b20f2c1a74443859231421ebd36500090c7600980b1063909c600980b325b909be138826e861b2a8c55e82231521008669180208513004c340825e81fb003c9e640378f1a3462010cd251a5615d4580401b873e2b42009c44f07ae006ca46859d006e004c225802114ea290c1448947290e1acc06189c314b61154052902c806f113ca468289088600dc4888a87128e0c3411180fd12e9114606d94a0888700dc51643e390fe2192144c01b2a5617e42ce83d71e2a301a08bc4272481009630c845e803700dc221801b09ea52340098021004a18542d283d70d66521c2978aa8804b13d41f1401b89ea0a2400d801301261bf414f829707c61854012811707ad0f8e1f18630822f523401b85f701fa18c408b86152a42533468443e38bee0f5a012d48d0ca2009400d865b0b4a17cc318873907ae185c43c818107c60dfc46c918c889f00dc221444d90f2168a221c911150d0f8e1f18037072e0e544ef43e3806e23c41c988ea87af00dc4d342f987f207da125c0c51e7a362201bc995006d076605c82e283131074a63403783122a1c23a803703122a1c38186d929ce540c384884f0bfa41e442888bf03b2249c479844f12ba1d4c4fe4037889a092c26e8189150e10a427987cb12460f8c1eb82f9006e15b4312889f0fb611421ebc4a707c60624543824b124610a427987cb089a0f5c26e850b0c4a227c3ed844311c626ac3db89a110f22142285c189150e092c491842909e61f2c22683d709ba15b4227803710f2203a221c3f50f3207cc47b81070886042c29a8802894f11344a343e383122a1c22683d7202a108498d83e2889f15b401b87e4889b1c0c1f143d7a506192432886b107ae1ebc12584f30512195c3288649089a006c009865b0042544421f86f70e761b8438194610186038407581cd0382159a1ebc189150e0f5c23a86510cb61ce420082db087e4e9c46c81cd089e00dc16b43d7849613cc00d801300420f8c200870328c24e9c06190368497092c0c48a8729ce11d2125c189150e1d9c253850b087e062454386570c921b841258703148600dc2b68709075a0e9c48b424b84960f5a285c44d2511129e35f82890df511464a38a5b0f32270a1f1c1890a150f5e14486fc8313523400d8021031218a41eb9493117e038421f80f3039a1a421ebc1890bee1924144948d0c5217d432b84a683130f8c1eb818901fa006c0109461087e03841d6869087c7194432486b107c6185448488d90ca2196c39c84510312033407e948d0036004c16b88b301262eec2ce8f1492131c9c0c4490189163fda228c3e30c2a06242288727883a4c6a228c6510cb61ce446c844f889a46921f1c63107af06243e486bf0ede5234313800325dd062627a86310c2a50e4a4686510c92009400d865b07ae167439c87272a22062446c8a8d12ea29ec53a8a0b0e26454a1ebc6910c621854144943907ae195c32480250036004c227844b00420314070949325ea1bec37083e707f6133409e8451014624241f1894714ea17ac0fb87d9259225d453d8221116d0f8e4848901126a04441f1490192d629d2348c2890036004c21f80f326c21bf21ebc1e1291a0a2432b86490e060f5c977862716e21a44253c6e10df50f5e1ff83d708790a2632b8651051224042538775134d129e25389a8917b185c212821a894f22f44868a87051217e4a4684a7081a185496194cd0f0122f64868a87291a1674144952b1e2a34244d3428992fa22f44868a8709de0a244d349a9861a289a4d3c30d145925f64be8995a50626524bec90d150e22f427782890bea194432b86ed25ea0fec0128013027a11444acc6310c2a25362d2948c88a3192432d872908a122f64ac88bc927b0f3c21e48bd917a195c328894d127925ae0868908927b24f445e86570c92004c01080c30dc225aa4bcc71320b525ae328864901ea10fc02e86fe92b3243427a8a86929b524c376493d917a195c328840125ea1bb245eca2d127a25344868a8709ea22f24a6c90d150e13d42268433246124f652d8a4309be2992495c0e101e51f9651a858711e51f2e3e587090e061f923b3c767148e1394519476789c21d9a491c60b14c9246e1fd93a6921b2434488491794ca251c48489f90c161eda18cc587063124463c68a2c921b195c32886ed28c211d2480c26b0dd9117e06d845e91cf129425190328d23113c22586908a5f34242949520822f045c297890c91bb464488d91a891b3282c3998a7a8d23180c348443787fe10da46ac5e50f6d23169608e4a917b11348cd48b3889a112c936900b090a4a7a453d26108ba4a1a451cdb1021a36fa450c4e11182189444dc863114121be05188c090a316a401b484f88161b1c36c8f051e29203e479892713c6164c3dbc22f0f6d200e4f389a10f32246a3f2c5e30bc2289c3598a148f9b1e3c2d747cb8bc6) (q (ReplayFast.packedGroup 6 0x285a0d7c00325f207b40d7813b132506be17d843f07fe0fec32c864b0022008c32e813d035e1ca4194891911ae0f8448783a10b0e277c3709101033e40622c3c91d11ae0064011817f121605347e6819f21510ca61fd81af00460ffc008813d05f610fc1c283e70852090400c823f11be0a941d088e111d20ca42c38903147623b42f88779062e231c46588331056395447c925f030a23ec99989e711b5161e12082430032007c2c38f730dea1bbc2fa8301287224aa2c3c10b0c9619743948011003e440486a858705921b22474c64b0cba1ca40118011027a196400c801f13e2267c474822112a64ccc4ef81850dc2030c4f2923f014a25e44f448e18046004409e86590c9608fc00f8931044223844a9899f13be1b8406189e5014a40ea498c241047e0a94325865d0e5228ec8e291fb1fce472c02d86ef1f3a47fa470c64b0cba1ca411f810b219643242c38f7291bf0fec4bf899112ee238446f41af835e0bea467c0db05fd06be21f838507fe0fec1f389310742233c4f688fd035e24e453e8a01021617c418b8ee492630ffc4c7890f045e237a489ca3b045e0f820f6c6530c9610fc02e81ec919f233c1178787127d233e3c3890283db000c97c83fb07fe0f9c21f81ed119e0e1432c86530c96197439488e5038e07040e69511121e26444c085f1062e1c543bc88c7119620cc4158e55131614e4484945b0b9213ec10d898d13ce2522472c0110032024a470c221021617c438a8949089e277c4c348cf87f627d20f6c00325f20fec1ff82fb087e0e1421486590c960044011809107424e840f6891911d20884117895313da21544ef80e70dc21bfa0f6c64b0cba1ca400192f907ce196411f832903da233c51d83e10b0e042c37090c8919f090411f91fb23f2472c8e28f73260a13cc37e908102ba4792194c913137628d44d185f1062e1c5477241ed8cb2192c008801f03da28ec199832905920f842c386e10d93030c8124587844208bc0d789df0e2a25b2194c75721a507b6325865d0e52000c97c83e70ca607b4a2a923883db192c32e872904820044121801f057e0b242c380e901c6030c17f88cf06521b2446b890311da23940ed81ed0ed6105c4238d8e919f43f4866930520c11b263298019004619740858111031a247449885fb0dfe37c40c289370e7e53ca2c3c24120b6410482c8f73260a13cc80e86fd02ba414217dc3ff07f6192c32e823f0b0e1b24487897f132225dc394871505f51b261ff843f128601dc1ff83fb07ce10a432580110046197411f8385053e0eb41d093a10e521b244f8899f11d227644f08595114627a417d88cf098a1f743e981b702a21e1c3ab89eb13da165c8d848cf847e028c5178f7309e603c437e815d22b60b248b942fba2fa0bec8b046c98c961974394823f0d92233c8be90c122c2042c1648dcd1205233e120823f1476042c85790ad215642ec164901f260a038c82f46c9946a43043ab90ba8b0f0ffc1fd84290c96090400880230cba08fc2c3899f12ee244c15082a502764e8439486c911c1161e1ff83fb07ce192c12080110046197411f858705420a9409d93a10e52250c52e842914ca233c52d4a6592061b244f84a5d847e028c51786f501e9296e2f884290ef228ec4fa86c9848208fc7e7810b215e42b485e805b0dde3e7485f458787fe0fec1f3890f12fe26442f885870fc6234438a8ed08b0f26442f881f50f32028c4c384f301e904ee120823f02750f8638a893e835f27b438a8a7c835b161c1f041a39ed21b2449c4187830e068c0d681af1f6d061e0c38ff503423eea0c3c187033e43720ccc19914b606540cf90a494b706647dd818d1f9106660d181ad03323eca381c703233929562fa91f4949b02445944a4b8e1e0ce24bdc611029e25ea523cfb921d211fc8704a458bee530c27786d728d5290e0f0876f081a4be251ec99f0e2a26ea51dc8e90e2a240a51ac99f11c2042c4894a3392fe1c544c84a318c1a184c6b44a2f945a457c1649178945b0b3c1669154944f27c438c8a6c94470f1c1bc4a178e2627a250ac3171d651c963928bc6941709cc9ab4305860a097c17f49fd94a236624fcc4212635279e0a9838b0e66106496d49e38ae6370a4efc617122125864b087d89397109c06d82169387162422a85e70a2d26de33b9316935736ec21f49a787fe17e47cd89a725851b7e10e8d8b0dbd26a638c8512934f4ccc009885493432dcc16e86388adf15bc27b862527c6144a4caceed11810a26158828892fb0ac4993828985fe4bdc14482e28a6714dc5f4853292f7089c20a89759bd6083a351c6a303e525ae203878092c34b242d746a58bd60454352495d829e365a16ec87f0fd10b6616c82dd07c9251e1b0835d24090d7e895835f2245004e04c8047002524d610e8927878e07fa491c06f2671245e7f193930f75015e02b940687c308bc1f049118bea243627886308f0b058c0b6831c8d6f18347aa86248a3f012c264846d0d061e1204ec6b7013a127a009c0130a3d24260098f7691ef004c5cd48f3802628c2478c0131de123ae0098b3a82f3004c0bc415f8026057a06ec01301b90ae600982b88dbf004c36f425f8026097a366c0130d99238e009897a91b3004ca9c4131802604c2459c0132a4d214600994fc826f004c09b484f802652fa407c01312c1200e00993a28fcb) (ReplayFast.packedGroup 6 0x202481a881f28260c3c1658006849b020c7ef828b20e2093407391ae849b0a2c83880831fbe15d412689188aeb46940418fdf00d211f42ba428b81063f7c8d28069051646bc1c08575a67e46e2145c0831fbe0a2c07490348517017c0418fdf234a2afc3fc92d110e609b6a1f91bc8107020c8dc826d233200bc8d2828b280a41c2041c26d233219cc0178485010509b602d91a504da46e42ba88731fc646f40ae90708aeb00bc403934728a2095c81a9413000d09b6017805b123a15d483882f125ce1e9c3d2934725a2095c13680070c6e504c9e590348aeb46940ae85752379247648e91b50912247c8d7491da34a19e434c802f107e3aac8619117116a063c3d38c6d268e46f412b86ef000d0a2e178892704ae001c14591b90dde1bd48de91af08fe15d2145c05b090a0a2c968891c924f016c3fc880125a24f744398fe325ce46f48dc847f0de646ba48fd1a5280a515ca3280ea923b00bc566491981c640d22bac575272630f23b4c7692369244e3b4918c921f17ac08a85129217002c99c4909881a440a482c6770cea1df2481c3a30e79146610c82170b7e249a25fc469286a12fc25b85190bb523ee1a49082830b003c005818491f3010c9b3405588820a6402a48f79c7e133a186cc130f1230da134c30d11ee2c8c1348b9091ef08841138b3e87bf108c15882ff04fe1dbc20583df109e079473043df88161dbc21182b107be4d6c4be42d98dae13cc991400180020b62392c5990e49082e20c820a83e317ac0f8444f8bde113a384c0010e111b8e08a86e285eb00ec17a445d88fa117225ec22d1b6911d62f984748267101c099409d897a0272476c3f51cf10b4e1f782d28ba317ec2e848e9825e2f92175cf6105d5239620288f691c3090466648df871e2db212ac3ab04a9236e2c9918691af4bd44ea473f88161cfa468c0bd1875211e3b78ebc83b310240ec4827847e28d41d88c3889cf209c27388469197260c48782231291211e485822711ad209e4ce891e8f631afc6834783870e0c5c774473f8db241ba31dc40b0c751b261a583b08bb317dc325865d0dae13bc52284cf125a1df22eac4071259161e37883028aef0fb42f781f28a730e5c1c688ec8a6f166ca464139a59204e2273c22d0446236a1f0c39d14150d962788a5486bf1e24544434f945e40cc5169027059640a217dc60d26d90b1e18584348417054c4f142018c023a920ddc30b0f2506d60a6817e835f16044bd417f8b1a4d2209dc6050401017610581af00ba107c20e8421081e0f1c32980190046197439d89bf13aa04ec0da8bbb02fd06d612082fb074e264a09dc97103ba0ab41208245047e264c1d38b2902760d3c03b81bb120a28fc083814d071e16548929119225e39440da8365058e1f4c3d842fb85f60f841af912687c30da44a3920085f748ac4a3912a8377006401181bb02fd082e0d7805d083a53ac4c041af9326017420e8a0705f60774105876b035e017420f840f13ea26fc4ea83f3062e0ab41c588470f622344415813b11060ce44828a5702164c3c4a142fb80ba10844b8420b80ba10844b88a89041604ec4c9420b80ba107c4ea89bf055a27d41f7841d140e0c5c0ee81af0842103c00c802302fe24140a682fb09ce03141f08e470415139e20f89d5083a281c482814d00460064210817f04820f8488382f120c50f86482802304520884541894306531acc19542fb883a281c4828389029a008c00c842102fe0c5c0ee840f1c9e1eac4139109067208840839521128504ee048813a84bb1674a4641ed8e5a34220d7c1af00ba1c3c1e387810bfa27d438c8a70838f1bb437d41af951206ae38a89f480bb24f400882430032091400f805d0802290c1f2800301521afc3c180c280bb192c32e81af07c210fc4df82fb07f60ffc0d587290ca6192c11f81c70b0e03a402e86bf0dfd071e0e38a3b03da1ddc11f89f1127e1b2408585f3065208844b688550c2e039c31841ab87c210fc17d83ff07f6071c4df81af0cb2194c325865d039a0eb4394825d03da14e40d5890884bb192c32e87290d7e194c11f858701d21ac437f41ab85f60fec325865d087e1ca41d683e107fe26fc0d78653047e51540d580e904b906ae32581cd002218cc0d585fb286906ae1d6864b0cba1ca41d181cd0382071c11f81ab04bb28cc2c341ab8ca6505c32580110cba08fc0719373286a14dc2e484fb0e7e065c165898d2466097427381ab0aee259a17dc9bf087e0f840d786bf0c96004412180190cba091400f83e50baa171c0f085d90152030c07484cb1196071c39482fb039a516ca1a42fb847e2384325865d0e5207840e3801903c6008c17d88e502fe237c51d48e587422392470ce6f059639da46fc8df059638740c68e4891bf388c0c68e4c9197004400c83a70752024a0e3c0110046071c09e46c9847e27c449f8a7d021608bc19445878b0e0b3c16691ca8b0f40f4165904487c306bc21e843f07fe0fec4c9864b0022008c32e813b07424e843948429047e0f842c38a350d9245f416591608d9308fc46586c91fcd232e1658fef0d93067c4824587a196435c7df866d059600bc9a843e18032008c11f8a3d14761ddc4f8893f0e32042c53683291226088453e896d24be06149994329a15e0b2c85542fb80460784008813d047e3bf47228eb5059628d20f6ca270e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66e00888b2832300444284137802204da0a3c011109d049e00884b4815300440a340838022197a013c011004d0006000826080c30184a04405f8bea18b42e5868d017652f41b2405d83f207ec1e380318b7e086a011c4f501e5007e0e6948c8033185ca9240118022007c008802300320d0c12640238022006402e80230062017a011c019010617e427a86310c2a18cc01180a90652017a054c85b0b49020e0cd819080bb0174008899301060064359824c810700c41208023047e0cac0418dbb0541020e011803106565484983840d00320904122823f1b760a8c1a8945f05b2038c68386ef0606020c4ea824104963624217906a8107090450c8a11141a271422a824b20d90176008801f80be0066121823f03b20172008c9930106004402e83fd20de1afc14580a30e7e10fc1d38a89128606ac6e640118106068c1268a290022007c1af873f0032030c27885f70c961974184948d0dae53942e5877d0baa132a00cc35f0bee1dbc329864b00220064011865d003e02a41a18309291a13d42e4861501e21ce499280e10b4a21e409e85d908d214ec09392f9084614e41d89182824f0044011813d0e7e0f1c3bd88e10a720ec409341a3932609340d18381012211e627a80f487030d7c39f864b0022007c06184f1122218cc36b85cb0b3a50d47bf41a3849a264c0d1805e83a71ccc004408383a6020c39f805d1451068e39f805d149a0e944fd83ab13b60c5c04883850bee13d40799517018a2874a58834312a9020e0e98993048208fc23c84b912aa068c04184e707020a841d589fb070a13d44ed80f3062e0314a588537143912e621f899300ba0ff446b82ef047e090c17284790482006400f84b9054a1bd449544b980ba0ff446b82ef05161964329829f01d21bb437e447980be22fc02e41d386be074c4a143819326090411f838083a7088c4b8834303a50e0604194d909cd0d0e30b83098bee532a145c243047e50ec02e426d880e1cb20cdc19b12ce0644477822711f9098e202845a849b074c51441ed91ce40b20e9c78d150506960528bb50f31066e477921c832325544778a1e824f209c858408391960244273407d91ba239c184405f86be28a202dc3170f29014621388468063192c32e881929ba07b2016c6fd0d6a1bfa004c07d2372049c03e91b90012466401684851fbe11f48d791a5287e46f40348481236a199c0e680e922fe40d48fe91632796020c16487fd22da207c3538dd106b241c2016c07d2372049c8d2802d0012466403e91b900b6001c018916309d645fa018d1a5005a00248cc807d2372199c02f8fdf00a246fc0c893110d5622b49ee84790a0e00c41a481d280b701448df91a5034a00b403e91b90012466402f8fdf0062199c378819b237a40d43b2918d22fe201425c916300b601648b6888f222d014603e8050833701f48dc824d22c6066c093424d8012466403e91b90cce469401686ab115a4f7402f8fdf0062064498884790a0e4d1c127832703a753441ac92e720e100b603e802d237106968d2807d237200248cc805f1fbe00c40c8931116ee11e428393470cce46bc25288d3206a001c3b187650eae46d48c691bf0336458c127832729a23aac88b8059097200b6347802c83370d241ea419191521e9c004919900be3f7c018807d2372208c97391bd20e205748d2405fa34a017c01640c18642542202fd1a522fe01f48dc868f0012466402f90710182039c81a8523235d017e004919900fa46e4333805f114a09b2060c07d237200248cc80e901c646bc8bf838120e101f603e8fdf28ae469203ec63722da01f48c691a522fe020c8b1867b136101f68d2807d289e445a03ed1a50c6e45b40049199006250148bf819b20e101ce06280f28013002403991b9280601f48b19475236a4634a2f8761237d01f60398575237101ce004945f237e01f48b182ed0a4e01ca03ec28b0f4901ce3ae91b4801300248bf4055808a07349b340518eae46e2016d3e922d900268d280090182458c343807d20e201cc8dc90c30ad2226401693b7236a13ec02a8912805b1a1ca2a86a722da15a4344806300a2093449180930a7e155414c9117278e4632004c0c122c601f483880732372430c74c8e9b1fbe00b40c891a50012122c24682ed113246bc8da8521096e22ac4914009a2da3f7c8dc835900121a7c8de40098d1e00220c8d1a500fa555483841278eca4632060c07d20e2020c8b69555234901f603e916301061e9203ec0c5218601f40168fdf0182049a03ec07d1fbe0644060c28f018246920c8c07d1fbe0314093d16d05e2469403991b90d0e01442b494550d3e22641818127231a06448638768832346348b680732372430c88b837f03220d743af8ad7237e4f940e9412780d20a643dc826104c6049c4018343290501f6343805100e646e48618e991d361f140d2818f034e463488b91b5101245b47f1880d27ba01f48d784bf234a153c5654809911e46923e2c9170f4b45b431bd3e9234901ce861863720e245fc8d294571fbe00b4a29916d0106458c028933f05da01cc2839117031e03e40cd88b5231a1e9c14d87c527be396231bd405234915d6145916d28a64692145c08322fd09362cc8922810746940418fdf28ae46e4126907102ba46f417980e3088640d2126c0831fbe4694126919928ae46e41788fe30886) (ReplayFast.packedGroup 6 0xb6c4ff41ff85ee29a429089ee817f0ef417b86030d1a4c3c05d92df03fe4c1c2e980bf07920f1c08e85390cba25a453f85d914d227bc0ee85208cbb197432fc65f151514e60ff83c70cce085c49a81670a72057a333c0d70ccd1a3ea50857d0ccf034c013465d8c12041c29f844503ba18bc5378a250a9e08ac73f8e831d16197434881cb25c22812317c1dd0f1618ba32fc78b12ad197622487a48c5f286c29089dc8bb30bdc3078a5e8a431dac2228449088e17a438d85208a9f111422484470bbe199a1dec3bd120d07b62be84250bfe085c10e81730b9609840f6854e8afb035c59543bd928a0ef42278517029e15f21dec44f077a25142b4857d9da625ca2bac787151515a622785178f1a28aa21bc6c109650ef622486090a8a22443eb87ef03ba1974114820f077a18dc2ee85e10bc610dc490892929ce250221bc229041e103c11485172712041c0d98385086d153e09b91e88a73172c0f6428b87fe1084145452380d245ac2b44031884200c49c4451590fa535a25fc78d1449113e17b8a8486fb044440242f786fa0bdc291868f089e25142fc8f9f27120ffc05181070922116c52c4491888a1124223884e86fb113c248857114810bde24882f70c2214e428a837d029e241a1bec68f05ee14e4308851502a6282420e8149089e17ac0ed83a305b6541c1e48a8b097e0df228ac44f0bd6076c34784450892151431b88890ed621f454585150a1d14e62b9844e85ef113c29c895b0ae60bda29cc44f0ae225cc17bc5230d1e113c2238855266603140a482f714c5148e52084dd0c6615b4347844f0a7218c4303861714c625cc26f81dd14b2539c2918a8a8a7317d453184df14b112fe3b58731097d145e29c8a24889f15f4515851714e6251422284f50c661674483844f151603344fc88790a5214944b989f70442042c859444f8be613d4319859d120e113c53c876b0be215d436f44bf889212fa28bc49114e61fec1ff85f903d2111c2a7862f0c6617644838a410c0e13742bf851714c622343ce84d901964bd44eb454f90b61fec2fc938903d2113c22285290a5e149c2ec890713ee2a2c0a78715226a2b2c935449194f2113ea46859714e61a3ca46854f117e12443c2859b0cbe241c0868a8b13821c4c227454f892252342cd854f0d4e043448346a7a91a165c539454fa91a165c53984910f0a17bca46859b0ada1114224851110f622143f189070a9e25ca32fc7850c2a17dc353865e8a9f12443c285ef03b611242a747858c2a244452c454f888e08846d883b90a9d124630a87c50922137430a95250922249426f892e892352342cb856d088a111c41188271266249432f85e70f0a220442f8863092212b427a8077281d213e2f384ad07c61442413c5f9104b1854a6548238c2a1f163e285f929951f1630a891112511e1629b89408cbf179c347948d0ada111422484470f92033435f870f0cbd1b362fa8615121914de22284490a6d1a9e26e86308d1f15f451546538c2a0c2224dc49b010516f652487fb11e915f62be87c5128a088c4b983430ca515f635386cd0bea290453c84ef0afa16f48d393a5233a25cc9e48acb26724edc03786991fb2122c84a45bd8d9a13bc53c85f50d1e172c30b89730b7a241c2ce878915161b5c3c28bee8c6f112431b47c58f121f12404c5d3017633aa3e2c7c50d99201638c84ea8f8b548c54546cd8d9a29623dcc4f123a5017e05f805e8f4f1e6c2a147a582a626149b485448f0b3dfc3be877b80964b523b4d3c92672190c00584688ec311a423a46cd8d9a52323aec57d09be469a39fc5650ac51b9e2338465001641f22a7c54f10811b362228449088e15b43538a790d9a25143738a730bce1cfc4b9865d120e54ac4fb87890e322a2c2878d07260e220435f80a30c591cfe37386cd128a1a9c250861714f211143c485a5151654ac96b9521299e27dc504873d03960e4c39992488dcf1b344a286b30ca51b363538a790ada13d436685f30b3a241c32e86dfa87225ca366ca4109ea128422287891516521c1a189c112e6298c052822309be4644a31902e886310c492144bf897e51b2355c22304151aa643e885c8d4f1854347c3090ca51a1e04e81028ccf4704288465f89560f8c287465d8c22145c9b490868cb3242c23346538f122a2a325c7190d4918de25f88890a8918b643184b28bb325cc13889448bab150c443887a8b7b184484385810fd21e6c28b457583ba112422386110b02209444485168a9f184c53145238bd2148a29cca132a46248229bc7130bd2143a291c4450892111c3b587130a434bf42de45178892053c2a245158e1e0332275c5150b5a145a273c9890f1a26243c38d3281bb037410f44cb912e323c50a44bf888e112441244b9871a0e3c1c58ae2896b01bc905442fa2a2364a0f6c2610dce028203ec07d03d90f7e08e82608703185c0bc821a86cb05a4a5081cf01a6035c098410383c2040c2ed435f830a1ee2194c0db06050c7618e8329153204545844329821604445b7431d96a22b940868cba851f0a3c47c401180220f7a009c01100250b6600887848517004436f42718022269a130c01104e10936008831c84970044354424580222392121c01111e1090600888ea82f300440bc415f8022057a06ec01101b908fe00886cc8357004447141a380222362098c0110261)) (q (ReplayFast.packedGroup 6 0x180e25c86028c5b09443f04603872e0e4c57045ff95de0e5465145d99a4e32d43898cb08b7b170456745b386360e0a2cac7130a25037621380dc8aeb170c05045018a021c32281c01d0a0647222b4c6d925ed153e2c28593163114e62ef85388a8b094431d45398bc2355a29bc78717c514863c38b028a3302747624517802e002c0a142bb803a03fc15d451599560f544844511962a35b458d44bf8bc2160c22a8625113612ba168c81307d2104c15682d11dad0cee2c6833a89771b74367808289670c5c1c58ec0828b16740a244ad88aa12b2255c7150e26332a248c77126b500c60188716889f00c43cb444980621e4203ec07d11b9111e2d78d1c888b17c444b443b99fa1cf470d8008886f1e1c6be43818bf23e6c9618047084a0e0404c88c88813181431e43bd906e4db219dc11113510bde20583db08ca3d84341877e806315a41de94e714b200c419d95030bfa102417b4031877a15a42278031044a27e44b9433b8062113c2f28445088e1afc36c833a85ef15a41de94e72576540c38785fd086e29cca6382f7087e0f4c4fb83490fc11026204844e886f00c422785e5088a112452c8a731382143ca5187988813161453943bd8aea113a1dcc5fd024e1df219dc9c1014a1e6431687de85ef00c4224864a85b7199c10e428b844616ba0b7c10b072a4bb2018c16f05ee00c41458a690b1228e2145c2f702de24ec14587fb14420b6c3c48a7e85b70bdc0b7893b29ba0a2e0b782f7006223fc2ca8a3883fb0984983416f8062163c520412980964ea202ec05d293e04a408e866680bb05ac5af949f00ba0f441e380d725863c9c130412b8c32199c10c81fd126902fe333821880630bdc5428031128a04ac3c680bf0bfe11145458a2b1a12004c3fd94e712e6241c11493890a5e08248c940bf8f1a00c44a2812b088a11242238a8b145629cc68480130bbe1c3c4b980bf0a1e0774306887b108218143b781e1088a4c1ca908e8b1cfe3a0c29388ab0976470a009c61900fe108498395210026086a05fc16f120e08a405f897282df54840839307088a1ebc3fd897314e60774306854f261e0f7ca67816f0a72395a0fec0ad034500c60188a78817f4c3c05f8a5882571e1c22740bf85ee2a1422284490c32108403f828b0436362c53180c514e605d413084e1017e4d2c28a886c8247140c0ba8123104102fe223860b09b100c64a280bf077a0bdc01887fb29ba4cac0fe952907920f1c05980ad02560b6c19d8a530bc229fa19dc2f70bc617b452742db81460bdc2228449088e0b6c53f8a4f12d226e43b581dd0c221b04420886109650b6e0518449088e182432f81dd097e1dac3c5884110c214820ffc16302da0982095cbed0cce057c10b4031877a02fc16d80310256113c5399521020e111422485111102218c98380a3088a298c43a8a5882570bdc3468a690bce293a018c2f7006217742d585b31e564b7c0ff8a7e80632a2c018811d0252041c2228449088e29cc2888881110a218c3d0812b014602e419d895f086e253a19dc0b9015a028c17b866702be4dcc19d85210772293a095c12b023a04a408382f70f0e25a44f7868f05ba1c6c50181bd0f0610ec51042dd8cce1462018c2f705ba29a4537896500624d2c3c58a1a806302cc056803106750b7617b82dd14fe293c4b48409016602b41dc80311441102617b8445089253ec0fc89ef08121c6c4dc850f26fe220a1dcc2f7088a111c05180b3015a02e40af89b913961b044e884b3102e537a16ec2dd0a2d0cee3c58a2a85bb1114223934b014602cc05680b9006225bc4a7895f0d8212cc432887f0a6d00c60af803085b70ef405f84450892077430882db0bb21a3431782dd0b7a18dc529833b2696028c1dc85451112211443a8a608773054ca828a04867711142248447020e04ac288854f13e6220444283b90782218c3d086030e32124425582cf067518de2ec868d088a11249839521299e041c1ef85110c6e21ea2dec62f017e0ef42ec868d05b6062c222844714de16f49839521299e028c1ef863710c2197231bc61103ba11242238887108214e42a242dd85b60b74537949113690b762ec868d05b618440ee844508920b749839521299e041c1ef85110a9e14e476f887a85bb111422489bd101e02e4a8280eb26962814062810704260b74288462f817e0ef42ec868d05b618440ee84450c5e1a4420480b9292207e45378a25020e04a411586370a9d1a460ee8445134a26f44da822b2a42533c0838e7f0a9d1a362ef85e1149118be1de80bf0bb20b6c308862f10c221ec44e868d14a6289411586030c491a362228449088e4c1ca9080a3020e1444524865d8f6212ca317c5d905b618440ee84450892111c44388410a8a19743178a1314a608aca678e7e8cbb11149838a25045639fc6e3939b1ce23d841678e928c5f1114059862f2a422894115863788ce39fa317c0a3020e0f7c29c94cf0c061244537460389c2298229cc4450a71176616d861103ba0bdc2228449088e29fc5348a4f260e5484a6785e707be041c288887b110e21042a285399cfe3c8c102806f1bfd0b6e30881dd05ee111422484470ed60b6c96f94fb0d261774051884110c22eec290878b137210dc5274521888a111c4d2843714250b6e3ba876b0c220774224844703fe3cac31788410c6e21ec0a9853707fe) (q (ReplayFast.packedGroup 6 0x1394960402f805e324c2f0802f018e0b744fc80ef03c218146838d09263e1b4420e9307087e02746dd827d1d021cb400487070c0e1d3c56f8ba718fa31c43e18c9a81df2b7c4278b4d174e03bc2708c9681df183431288d5113a31c496490790f89031e3c38ca0805f031c017853910f20b7413e802f0bc217945bd40c78f2200be0178b1110e60b744fc8bd30c1a106c34780c716f64c7c20e9521087e33cc0838385029a25d2063c873005e1a3c16e89f917a6183420d8b11018e1a34077907919e605341c7897481df2c4466288970fb24b242d78d52818f100443c8cc502164ca46798e95184500be16e887313f200bc55a885101922e740638b371a0e4c1c35f8bd70146182c45040c793f21e6405287df0fba218c415887f018e2ec443c8bdb021a03bc18c85b70b6a12c44a586bf10c903be4fc84e117ad031e20080c717b617f43c0870f02de00c2064c9f9156a1004204863f0db22cdc5ed80c917ae182c27087710146096a064cb3717b62ec4063c4b300632ee474a8b94805f0b7443989f9005e00c40638ad30f322a8468393070d7e2c4c2c580a32a322302063c60d13f218fc2a78b130b1613843c740318fb24b242c5402f8c1a0b74439802f018e21e483c854f00624b2444e862509c226ac5be40c78836183406380310fce2114064814d0d762dd413e9521087e153c083838512e903265ae8d07260e1afc4378cf6818f100420e8e9501374c7c5a1402f8836183416e8873114a00bc43c90790a9e026c9b6814d071e1f9c4ba87db021a1e64630409b8c1a312467d8531063100be306802f0136310c4488ca8815750349b6409b8c1a225c3ec92c9006316bc9b68cf6805f100474a8bff0802107421c8385083618343b7853f0216225c1f887d90fba4b243e9882b0422083c06280c70192052c2c988d50372137403b80ef038e1afc04d800309220f940cd83150d123b046728339047200bc388844f006208f43b68499055e02aa0e3d503257617f40e348a58836183416e88730c7e1b1c36c854f038e22a40a686b709c235941c788a4915341e436c931b07a618b460248a5821a25d2298c4e119ed071ea6885310e1e18340e38cd1114a1f9c96487db10fa22740f88dd5094a1892452c5af1991071e30688d509ba071a439c7a50f420b7443988a5115a22a2462c4e1258122ce04682a4915b14dc44684210c323b4c20b821b087a10fc43a814907ce0fec1c2879911021f74265831702161f4c41583390e9206ca454c87311520b72455c787176d22a629b88bf11052296a6d85369137183444688751123385c9b648738f420b74439889091331e1c5ad4891883622340a687870b261adc447c4e11ad522363c38d0290e7107483c931f0f4221d44398880910f2354270883691071e1c63348818f0e337243ac787171121ce44b87d9259221862d788368d77139435d47ef90c21bfa13ecd070da210240268d090d96049c1ff931f083a10fc983812507660984356827d010e0a9212dc2e71882096c3f748658e1e4aea430c4db0dbd21763058bd690a3164c55a484f8b262b7a41bc7871ad50bce8ba91ab05e6459a413d1e301d5208e58784551631205e1ca87548b172c4c56f85af15690d7e2c58816838307041af40018d020002407c03b288115be304856e8353203c62b4187830e06a20b7c3f102dd1456024851486fb16341be4569881615a202ac29300a90f8621183e085eb19bc17a45df874e1caa2b7c5df0add204e2bd926e84df062c137477384421dca3dbcecd0e590b763c682dc8d4f101c0c8878085bb0b741838d1309c63412183c4e5060d0b763c68c870f1a0b743db8d190bc2183435388130c4920863cc8c4e8f6f1edc5e2481788aa0df2409c89d259216bc69041bb88262a8458881bb15a50c662f083188f6f1e343db465d912e19723dbc40502061edc01b4319814a0c623dbcb6b160a0b742c985e11a42182c31287b7113e1f6c3cc8cb7189e350436c8d2903e2028c6208c128aeb043465842dd8f1a15d209dc14701e104d616588c0824718640918135016602b433381a3043104d630c8123026a0b740d18667027515d62ba84058c3a139a09ac405026a07e22bacb05045208bc5e28b6b020718643b78d070c0a4c1ca9d809d020604aa09dc21d07a615d449a404d84ca0134024813a8f2f1e5c376480f8f7a4f9c1b88566900b01640c7895090074cbc09385168faf0ff436c87d71b391fbe1fe86d90d8e0ba417383d311f610e23f0c787186d1f5e14d82e485c7200c17147c5a6da31f23d2c7871abd1e863c38b208f3b4bfc34e93ee8f2f0ad45c64635853218d41714491883a12423c8c5e30bc2357a3c5c3fd0c6a0b92197c32f21b51e1638c8bd88ee3179418c473f8b7e4fc2392c3d9020a200a225c44b25e103060bb80c08e2f397417441a99fba3ed47e981a91fb11c360f2933a8dbf1bf401686ec8ac317042de947f0ac11b3e3c38c848b0717942c188c4890312342408ff88d77164435b46a78b262c12349c5851a511a462fe87248d07338c670845519bd0bae232868305d51a3e2c98b108d1b355c0868b108cbf182c24b84e109b119766688db115d918f62f285df16c918de6948cb71c962daa317c16b0c321cfc9df405185620142301c3b10972461a2ffc5311211027e35d809f093d12e630184b90bfd) (ReplayFast.packedGroup 6 0x6b62f08395035a34a4088868518ee16da0d6cd091a0e1b2c2f08127060e053c31286b7113a106c9648c87069a22dc06284088313004402d80c79a121814008861d263e51849c4843f083a4d7c10485931b76060c39e83b304fa145c889800929a21d3499791b122d20a7c1b48ced264a1c0a018c0110192016c01880c7045e27e45b540c780620044064805b018e18242bd844f002227e402d40c793f234ba018c23d0022032402d80c70af6475422780110192016c063805b0c3a00c443c90790b460e6c39e8189166e2e0c1058b5c831315ec2f081890f321f643ee92c90fa621fc0d68bdb1772043446f41ad829e26148a58cfb0e8a36a20c4cb9d18c2082c624403180b647540c484e116fa062427085e106921f743e98cc90802042c1ca88df0b6e00c20c4c4010af61784312889f0fb617fc1a4814f05ba3a545a140c78a8a34bc2008c63170a2f7c3cc87d925920bec67f8e951865016e30e84e7086e15ec02d860908424c7c30e84e708421eb40c4405b886e15ec30e84e71106475429b8229029e06b402d885b0b4641e4344405b910610dc8ea81ad11020fbc29b8437029e08a40ee861d09ce4c7c135840f083a031c31c8183111a0ab43f38e4700b506b629b82290c3a139c0d683fb0bae226a0d6c57b031321d44438880819303240c486d91a0e06b411788bf16d506b600880c9035a062436285fd0d8e1c3c36c8d07117e2dac694810d060e204a0d6c8bf1a5d062630e88bf09cd03262c386c50bfa1b6468380110c3a2c542d1860b019214b4248814f222603f49b88b6b035a34a2064c6c50bfa004430e85a3162a1b64683823d01921b64683823d0022053c0c486898306444a305cd2f0db2341c2a286c50bfa2c548ea85e128c22e145ef8c9d0836182c35b88d5029a335c83c8cfe8b0f00442c342dd847a189435b82dd08322d722c3c5370f0e35f42c38b891ad6053c2bd82290c3a139c2f084e10d121ada2c3c5370f0e35f40a7857b0c3a139c8ea85e1111e08a435b88d5083610642c38d028d13103c98f439b87f6060c07e831b07363a5460b46858e32316231dc3eb07d2310a290c1070a4212c2305c4e11acd17fe59b88971761050e9d78ea7028516de2bd82291d4107b606d81ec85bb227c3ed889705ba2ec22c3ccdd162e32822a2c22f04522cc229cc76f260e54ec12280ad02f2272a130c5871a0d07b6212821d042e16fc0f641fb81b637e44e541ed8afa07b40b98261117203ac02081fa8577138468e4245a60e02b4a90840d0c0a0784212857d04c204dc12282bb0d9617fa009c733177100460088013006d02aea909307015a02aa009c01300221e1ca308d5e8a430b2c19a43b98dd20ee224cc38f07de0c5c0888e8c88bf182c69040118022186422f8012802312640088ab489331264115801100261484a308b048a4308e41358520815702ac684449980221264298c78d1609126600984990c1a178420f931f1542524c56987990fb6227c50786248933138458944098dd638021a6c78d18250c163c68c4e841b0524106401180220c14248878d045218342f0859304ff0c1c312401180220c143c6861d09ce341c35f889f108a2654690418781aa036401340ab826e1c8438e80d904fe06ac18140118c3a0c1429680130022126427384910c1a061c3c68ce7015610220c3c61d0c7615a436c86c70d8a1a142fe853109720d3438f81ab0df603a42d481868a6318742d488da89330044182852d002618741da83b109ce12442a288790c1a153c2274011860a0044248c78d178910264108b6a8023004c20480110c1a0c142968593089f178424888790872113c3cc8c4f097a3182248c5e108720d24227c7db113e1894270878d1a4110e63c68b6a80231dbc21182b1081615a400880b5015e0364013870d0181102620283058026107c98f8304824b0ffc5ee812504c10c16009830528c214da1f2c2950df90c163c38013060a51845c443058f0e004ca3082290c1a164c1828883113641e44438cdc860b08a430685e107ca223c312400381be266c35f86dd0006272455c814701b20c121f2c89f0fb6225c44e92c926da0ac41f28d0305ba18ec2b486d90d8e18b471584fe87cb518458b8cdc8693225c3cc8c4285bb227444f92c90fb64db444b8ca8855f03c4079803f0185096e12d8aad044a2a6a12dc22f04522cb20e3c229045e00be3c38b348027004c01782dd162208bc1148b7b1da62f4a009c02f05ba096c0e383491a0e34242049521260e1afc38781070146004c562931f087e10741c28dbb15ae2b541f78317067220b443182ae80270d2498380a32a42041c684870f1a0e1afc204801304522e5c98f843f083a0e146dd8ba1173e0fbc18b8339105a218c4608ba286930d24549822513f22a9a1a4c22f045227e459242af91822b7212dc2dd038e27e415782dd038e00bc30e931b087e107411c8d071a1254849838dbb0d9602b413e94d11006145c37680e10c42096a18cc4010d8e1b6431f82e905ca38ac34283490f6e1f5a157c02f04520b740e3861d263610fc20e823d1a0e3424a9093071b761b2c056827d29a2200c55885170dda038412dc5a91e6908f61178229166d071e3d082dd005e071c1178421263e21d20e3c7a1038e00ba11ccaa1044a2ad20e3c2290a6d052e2708aae81df1e1c5d2409d8f32)))) (q (q (ReplayFast.packedGroup 6 0x2942f781e903b60fa43b68d750bfa05ac16887ab078a204441a87d90d7e07dc989811302120f1c61a8b5f012235ec70d873d1ad221a47f884970292055410b812f018a025a0b5cd01186a02446e7870d23c605aca4f859901a604c40e8470d9c361cf478042d587d22e1c680860529ba103496193071aea041c051870d055a0c2c41688150f620b520ddc1a50f6e06ec6328cdb06360e7c3918be10afa05a4a5084250aba1f160698091023e073a391c7231ad106ee0dd8c6485a30c2c1f681db0fb60b440fb41bb88260c2c0dd822317c2536c6bd80a50f2235d461a836581220e941b247b7834a1edc0d287c3970e206466d47b7970e0c9c302840d25864c1c28ac51507be022461a479f994e1e4a183c3070b5d11261588448870f17bc05291f10fba20ac3cf8387062e0cd46a387928f4b0fc474847a387e23bec38c8e308f233beca5186e28893272c228842701b605840b381fb028e11223b8c085004d1db63aa93091df51d5608a870c8e47088c70b828a88930244075412f8892384a08fc11f025e009a153c37f12c60a9a386c7190f05112e12883ab08951a365f08d0118ca3c5c3cc4641823e009a11bc4f70ae6192a0d2c4ad163e069411b84f50c2a18c42fc830924be1a3445f864116211a3627a925f09ae0b5c58886150612497c21f84f50d1a524c58c8b2110462c4c38984df24ee177c79893d70dbd1a3627a86150c6217e4184925f0c8108de58f84f5046e1366a1c85f3129908de25684d9046e2c4226cc43f070a531ca498722846f06942568755046e09ac97a8b2116262b4c55083fb092e029457687150d1908de0d28b1f095a08dc55a8755164213d432085ed0be618c416b8b1315a62b7c550860709be125c36080a50196136425842718dc6528c95f4237834a2c7c2568755087e0e14a4684f5085207a49628271263e08dc58e8b1315be1fbc20e87f3019651d4a0181830e7a2bdc9a394b102a61ccc18b9137224219cc86246418e1a19023aac43f070a518498d872395be2c7455a8b13083a032c57b94b1062e1c46576870da9d62b0a346c8cd09be0b5a2cac4f70b2913669d884d8895b12b4582462da82614943be44ad963e069425683430d3d183e27a8018895b12b469e869e895b12b455a458b8c1e54c2256c223154107d62f3849709be12b20a1c6c50b7e1b1c0f186d90ede36941a0871f0c5a31041e9821d11e6039435686fe81ff5484a9d842306564ebc0a180ff197a0e0a0d2cb1f034a1a34a498b1116e20ff4a4384f5117e531c21f83d31542162c59085ef0fce0fe43ed81f501465212346c1a5163e2c4438692f507f651841358b2115a62a8457686c10d191c365888703087e13d456183a70e1a09c45768ab515ee2a8425994390be62c62138c27115691c36101843f074e1c345508ad31c2e162a386c4f50bf22bb457b86310a12185458e4703887e0e8456146dd8df61a5475686b08da3136c48a464195a62c845768aa129f22c620d2c1a516090f6626f8640834b2c7c1ec81a48d77503414543d98f12521c59041a5963e069458883d9160917fe2ff93c887b30f6456944d79ec241ec37f43d989ae1aea054c409084609cc69b861f0dd20f641e580a907051b260cd93128d771a7c55087990fb24b2495b8ab5082a13d42fb8b130c26084406286c90d762bb2364c4070f024c4c391871f0356066c37e869b06051aee3cc87d925924adc55a84150bee2c4c3098211018a1f7443f84f515861aec58e861523a618ac58c856d022a1c6441184ea8d771024371898516322bdc69b861f0dd20f2c12144d789ae1a7e3c48b2089af4adc27a83090d66523468495210c2a1c3c083856d0c0e2ad458c8b13163a077420a85e7092e13dc289887b259221041088e89018a135c0798e9711263a0a0ddc3930f2506960d287891609069658f81a506862c820d2cb1f162206ec59085f71a7a2ad45768adf0d3e101c98986bf1542069456941bb964234f455a81bb07262c120ddcadf03761a7e5648a970f321f6496485af15f51a3e35983090c6618542d2468d814a3aba29ac413070e0c5c29a82c68d1717bc83a4689868238b2241d271254e120c8074685a66e0d647a045ff924617fa31cc55f1fed182e54b8afd022a2b8a2ffc69f27d20c0a2b8c5711b8111362269112835b060c0d645878f1a345a2b7c14f047915161c4823d847a225a1cdc39b112d14b62d687a2892312445a9811116f11246085810d1985096e20c87330d15031e1a4852d09220d242968545069200dc12d80c70a5915164fc80368a5b0d243d24491846608a468c89f917a5113e3b7949103da091212dc25b069200dc1a489f90f490d3615b802684b70d341a4825b006e1e942008b7b17a6113c43c8d570416175c679444f829e15ec66285050737042c1ca8a50869b00446ad83498f1a00c2023c0471ff50c1e96582c787d6104c16342dd87221d5215dc497108108f60858a5084131e1c63d41ad89720ec4885418992ba1d144d040c989c21f3202dc2bb0c4900c606480110c3a016c0188d09031227e42c98d2f2a424d7c29c873d0d9237b467341898022032402d80311a1218740c482290c425484248935f263e10740c1873d17be3e5c5dc41898022475406480310312124406480111a5e164c02d8031035a32dc43c83071a5234243878de50add) (ReplayFast.packedGroup 6 0xe1466d8c9f1aea35741f78317055a12642f3858d0675049e0558d008207319466d8d31020607b4093810301562c7c1d881ad0722340412180db170e07bc08581db084e10442fe81371bb605240ba817b04c204ac132c6d709e60b12130c317078616c471d84cb0e8a05ba09bc3170e7a386c6bd8f1d11be04dc3e8424387222e1c0f7830b193d06b658f839102822dfc71481ad08220c5c8678b8711da35d20d6cb7f028233e42c685a921b904de1f7882929ee1e52095cb8704ce3572093c10303ce02ac57a83b10e5e02ac08181e7035a2bd41d88e7b163e049c8b7812b0bfa13ec09b82430dae13cc8c482cd059640ac8ab80b70f664eec1328cab0e7e14ec46186470c864cb439d86850ad5090e57c8ef507de340418b87ab0fb2074e5c387991ab904de16082c3057e40ac8c483d522ad04ae0a08b7f2161049e055810303ce3bd457a83b11cf60b3a081cc65186a02ac0959307015a54846848d0702061b2c093935f0a2e534499283bc825704ac206845b095a03046984127824e04dc356808704c104ae61a8cdb015610340268af5076204ac12181d30572342468387210e3a1b2c04186ad04ed06b655981ac857335d45f08d01022216340a684990faa06ca122d4d11a11074ea7281a4825718143b793072a76455c8b781d30596186409586872311090e05583b10486342468387210e3a1b2c04186ad04c2399462d86fd01d24c1a121c0ab161616a430140ab8e4e02aa0f6cb1f02fb08b45c3416b97e6032c61340ab986a0914055817d03ce05ac698417d84e6036c194857d1396187c0b982b7004e023407580f3009226ba0b5c40d03da116c25680c1844e2f82055cd31015609141398cdb170e030406d83290812187c0be86e9079635ec11b82431ae903061228273015632cc58f8cdb170e042c63284231e122f8474f8d7b0152180436b84f311860304162832102ee0e0c39b83b90df503060a08387018242f412682cd203d02a65188b8718ca35743cc80a50fb21f7c9648863015203fe2fe816a8157091421182730ede0784302840d03da01340559521260e116c07f832b015a147c19081011bfa127c2ed861b0aa21cdc39a82b90d5e0a9407480e3041f2c2c7b240a98422083c062814901510b1612682c486f710942be821706f603c21c3c14107890dae08581b3070e08f2122cd31163e327c632863b19b60e4421d8be129b635ec18584130ede09145c3822d02161e4c2c0843506d642bc6ae9177109a1b5c27985270a521f6c2e8443b8616104c113843507c3212c9648de286d705041b583c596fe42ba1dec73d1a0235ec6a78e1b259d0cee41785bb10ce16e419d438d81224b620e9c43b0e7a074c68043878a5a1f3a1bdc17304990d462f5831b20ca0d44083870f0d450cd69b683bd26521f9c3a4833486d7168c5759176867305341c7817e866f16042884335905205ba16acde512e907be20883eb086a21340ed810b062e07ba169c7b329de134a168c6e329721e92167cc9f0a6a3402162c4cf09a2118c24e802683df20a43ed81f303de0cd419c85b1059e0b1416941af872e06ba133c22d03b60fac085838684c30ec4155804d881a1814a74804c823f0224159811e848f025c0aa8113034a327c66d82231ad20a2c3f387db0aee1a2c08380a3089630d20eac54726d2084a0ddc62f293d055619381a5012e102c36c81bb194e1b142fe811303aa34046ba815517c21db441780a310ce0ba437183d316be35ea0eac6c70e1e1b142fe86d90446075464c84b318f1075611183e903aa33e46b1828b0fce1f6c414868b26ba0cda0eac2230966392c35d8cf48377025c0d281130d8a16fc96b8be10d8a17f436382230e1e35d408a8e4b1a9e1f742c4845510fe13aa097d445050e0e0a089d491170d025e63281a5012e044c09781d519b634041c68c351a020eac0dd41d5834a1f0c66d82230f32029443c87df10c605ae6ba8109821235a2097cc65186a04bc1938ca702d607546808be10476272c06d8d7b1c361cf40b381c508124c949678d4e83ab024405285ef07d2080c20a82230f261e643ec87df0fba4b24431882b02aa34046ba868d062e35ec2cc8d691462125c108820f018a052478681d109ba14820b5c16b1a0206ee5f0823b1396036c70d873d02ce1024992925682d702441f48203082a088c3cc87d90fba4b24419882b02aa34043468d75062e35ec2cc816b078e0f2c518820f0422052406281d505fe041c13387830e8a0daa0b5c5fd26261e04365870f0e3a0cdc328824682ab1d54680412f864e329c5c3953b260e04bc05683af02aa057c4e54155a9ba533c0aa82d70a8211546154155a3023074615412f8c0a1034961930707be0364461827504c1044e0d28097022611447848be1044604bc66d81331aea30d41cf831b084609cc1f086b91a9e0dec39881490ae235ea097c45117c2088c63280a51e120c9c1c98793186a02441d282732a860a843578265001600a40248fad207e31b482394212091044e5c38605081a4b0c98388190a29025e64f81a50376025c66d8c3510322e1c2098c65061634041c6879304462f8405281db080e0ab41f583ab1dc2410c6b488791aea044c18a8e2701a6527c74e4113878a2124084c1f51a9d025e63281bb034a0b546808317034a104c19382ad06161e7c1118be11502)) (q (ReplayFast.packedGroup 6 0x86627284be81df03bc5dd8218843f054c12d40ef843e03bc56a878718de0906a7380c6843f03bc3c68c6881df03fc10f8adf20f2091c063824129ce03bc13085e50f0e164c63d8c95029a106435b84e3192109863c38b4a848f10a4987803119250906114822f1649079e13181e6843f087c706878d0d9d087e3c68ad90692320210cc78d190d083e279824d01e907c63278e4081ff03fc0f889f9110107c607f878d196d078e00a800b010a035c09f41918e6632a2089c78716ad03fe3c681911bb205ac67381130e7a34bc39985791a42117c07f8b6b0bca076c30e84e7080e21e4a728d19092e34bc69484f70b3e3e14445411382262d7c1e883c704aa304a0e9c5791a1506d63998cf683231e340bf8407032206b6a72819d818e2c120c8c407274d05fe30e891b09cd050e27980bd1896050a0bec0bd0db6406c468417b8e7a002463e8733193905e604680f482d7109418d94a1073e05a42ae857d0f89037e05180de81ff4b7ca7d80b3015a03fa0b2c8c50f31050e27980bd0db623dc468413f81e603ac27980c2825f0c5c20b8ed709a904ae20d949a824f0b64090824c82474eec169410982c63a9a06fc4cf26b2118424d40838156020a06ec00309cd02fe1e488ba815702ac2408482815711ec24384891ff902a6035935300f1025e85c909d033a3ed2041cf39201901c6027846880a300345ea4003812e0f6c04b840b0ede02ac00181e301060ac408b80db084e014455c828905fe037c05a81470d4209d403884bb01ba1a242df91648107000c04b88bf0106025c0019491015602a40c5840b0ede2b0443c86d90d8e1b141a085c10b7e04ac08483b5024e048c09783d305d202bc0d18105017d04be0f18847025e0acc0d1412382463402097c1050cce087a093d46f26e23e2417241098256265c1598109024d04ae05a89c6824f0acc21285bf0b8205e439280d7043d0426212946f05ce02d40bc81088247062c39e8e1b0b46048c92e410986360d2c09f942f02560de2041c0970156050c001c0ab012e102c3b7808302120ac427f841f000504260418095012d020e04b80ab0106040e6d282b10db215a436386c50e3e170c0d586bd0dee1bec0c8869b01ca0c0a041c0a90316020c055809710f2040c0f38b870d8a04242ee8126810702a40c58097015652440f388791b4a094420581650efe3104172871f056a020c35686f70fca04ba0b2c6d9012d055634e8082825f025c05582510152062c15280e301d20bac2d4820e8257005c81c41278146049c5f0410982123572093c1271906349468f896103e1049e5188f0920ea1f64964816b0421042605580971a821b64054818b05ce4e6c2d48b0b2366464c2549030815702ac0848cdb012e18fc054818b292227e45c38d730359048e0c583368213025c055841d081610f2055cd310152040c0be8cdb07d2040c04b80a903161b142ee85fd1aba2e1c6ba865d0fba21fc1af8d4e815302a404b8d3128c2025621f8095063102a60848097015210a40d286d91aba11240aa8cdb015602bc05a80ff0d89044ea4f81650ccd03fe0af85c10b7e086c10c83d101ae199c12081048157025c6208c348153025c1ed8429012e52440558be11aba02a42f782470ad2028c83a87df10c603fc362410987b6025a081d491012d02ae08980978156101ca728096815334c45c3822317c1025e63280ab012e26ac5dd81a520f227e443c8be11aea340459c817b170d025e6988097031602ac43c83eb0152042457a81031d4635d46808b87045a04ac1858c9f01b6109c0bf814902a2376c6bd410383d2040a084c0ab10f214e45c38d5d1aea029411687990fbe218c0844103831602ac6ae8b87089e048c42d8d010e7a35ec70d8d750b46533c93f8d4e815302a469840c1839e024464440a9825e02ac25680a915ea03040f383eb10f22f846808b87036a35d2060c0a915ea12b40608af9015621e45f08d011aea05342c68a3105a902a6081812703ce3c245f08c9f015230d2093c0ab1a12341c38f819b024e30d2081c103095904ae6ae8b87072e1e4a093c39d04f61ab415187b52a41040e5f08397044e04aa055cc6519b602ac09380ab03a6040c0978c3509e61b5c0488f0d1896034c06b80b7026209840af8bed03a2073c1e483d117e23774129c5250e7d074e0558103025e094c055810329ba2e1c0e98c9e84c317f413242538dae13cc121c5fd0efa1bec390871d035507be8f180c3026230520f6c3c91445048619081212951074e6988be10726088c095c3e1058d040e055812719b634c4055810302562e1c0c58d011aea025c3b684f30146312c61a41ad9a0212cc6ba412b99b602ac09581ad08a2327a0d6c12b020602ac6988b8717c235d464f822307261c6411b8eb91af630d418a8171074a1ae209bc223046d04be0c58096825702ac0c582ef025605a496b842529b615f42df80970dae53943be83c929a204dc097412b820604aa09bc59f071904ae6e483ef1a622e1c5f08d750616088c1c98252820702ac0818127a50630d2081c0ab0316548c04bcd31012e3572055cc65024e040ca73840113f202ac09581370bfa1e043878cdb034a35cc5c381d3261205ba09bc12b29ce06944fc813682f70fd419c41379ae6336c1c482b88257539c0d2931f0c0a4e241358d0904fa10fc20781070e1e) (q (ReplayFast.packedGroup 6 0xe140648875111a17940a8823c819308bc43a40b19776079a04ec021026a100404e95111d2a2b0a04ec021026a27e4a738101024e0a8c11c8579013a032405885090295049e01089f90a7e4a0c39e8127001206440b58509180905ae29f873d00260022093c101024e2ec41128b58824f04045ca8225169a2d1c0938b5c826b1e8401092830fc103be3c38bae813b031c304809d0c49032657484e115cd02c615f8af0813b227444f92c90fb60ae40584021880a008470680c70a621e3404e84050042383401b887902023e3419386090a7e3d445b58135060a040c11580ef1a4203245e241359c1a00dc3cc87db025f227c13f409d820202741188438813b188420280211c1a00dc43c8327020234a45b582bb02d608ac10b8d21060a02940d68d1080a7308c5f5809d184100863c6840502021824029857916d6008458280c7045e037e27980df1a21008665b810116d634a401084f70af2192a072c60b03ea15d2010c53f0c3a014c2d080210202050431180e521e613cc0ce40e58c1607d41178b4e80a7101409785fd0d8a0c140808b6b0c1214fc0e98d1100a6027401b84f301bf17f43628305013a00dc06f84e31a41037e2fe86d70efa1c742f286c5060a189444f87db0df61bfc8f8869501bd02762f2809c80a704045b58405025e17f4362853f0c460aec07284f329ca014c1e3873d042e07f494740e582022dac15d8d110a7e074c202812f0bfa1b14182818b006e029409a8c1301220d940f1873d2672085c94c923b2016414c16a80e524da424c242929f08ae1eec37987a927a24a8a10bc73319cd07f699c8acb00de085a09ac10116d6101409785fd0d8a0c1401b80a50576188c29f8c1318963c340f18099018a348499c80c30cbe48c4024886d000a211409a412f880a040429f863d04fa180436b877d0e1e3d446948b6b09ee32dc35284f7080a180436b877d09e6040430482bb03fa076c3878623025e0454487887b110a1f8c77d80a3099e1344a2f84951c66210215dc22504f509f60808b6b03b634a427b853f1ea200dc31e84050c1218742cf8d11057609f418242bb9a52344422a86c705ee1c3c796850f10f60aec690412f81fe04ba13eccb71a32045422a8353257d07f606d816101e507d6085811116c907860a88544835b13dc0fa93031e4104a69db933900de03aa080c3031a0e3424302876f03c214fc30e9523025227e44d5930d271206b413e832b020214620d6c6cb03f904a63c68303035a04a410183031a0e1b2ca918d090a7e18740fec61b03f904a63c68303025206b620681ac82531e345e283032a420474a9d86672a46537498383df010a2064684840d0252341c29f861d29a203cc2cf93c91a221bd414443038c3a139c98780c7087e1e841d687e08193178406441fda9ba206433e860503c21cb4383849f002a00740fe42fb81b60dea15cc98505710bae27986db04c24d0a04bc199012d0ba62f4859485bb08b416e42d58bfa18b2169c5eb1b5102ae2b680aa859f153c58542a3818e0a8a0b5c45102d508a611482fa80b7062c02d41e7864e079a018c327006103be19380ee859b12841a440c78316031a163c5bf0ac107960f2850280bf13c402f422b889203fa0ddd1e301c105a62c78c1882a7195433e872882631c6476d412783ba054c093412182c60482097c12f175208945a7412f845608c45934127882e0c5c304838b0af21ccc097836d0b7220e2091c5990375014e2fd92d7294215f40b483650b96034c09381210246009c098808b00a506ee27d81ba858b0e94a9742c38e662d72160c31707160b4213dcbc504622cda06cc0a104f6036412694c9004d08ce3898b6482cf183442e41619396059c0b0845101b6109c04580910465082e07c817f85ea4c64407405b80b6031c008817f0f421e3443c820b20f22c12105cb1d04162ad215fc4e115e50ae65788a950f322b1a159cab7271d016e706861d09ce0c9ca78805a85030a042d940b1955a2a3c3cc8aa481430adc06a849d01620282151c5e50bc22a6a144d17b0c72157c2604267a66a22ba120c5c1296d05fe193805b02fe031c3d084070f1a51840d6417f9c1a05fa119c34d1be9079e07f81e700b5052e0a58aac83cf079c3d081e704662ad411289ab154108ce55a822b1609079e1148241046608a430e81e706922ef202dc03101fe016c13387a110f22ad483c820b9632082c57b426780b60fec2eb803101fe016c120814f0af614fc0c182670e7a223429f861d0b4e3e52133c0ff006214fc0c1805b0482053c2bd861d08990906120853680b71e345828267018d00c6018805b177610dca7380c71639016e02d8bbb006109ee07980f1010a093202dc05b0062004413d822929ce1e8213dc0310022016c98782470022539c3d088750bca543c2c9883704ef18342d784e30f1d016e0188bbb00b509d6045877080b700c407f801129ce14da018c78d04ee178413a8267048e03fc5e0860d00621e1c696881910f22d9c7a88225088e4b2444e805a806300c457f427784ea099c2c342758f1a09d41338011048e187413b869109cd09de0088277044a2dac30e881909cd09de82e80370c1a348427085af1a524b242c2836684eb1e3407f8bc484cf3834202417d89e605f2132c5e30bca2cd2130c6ed0d2a1bfa12dc0f1291203d2123c0ef18e1) (ReplayFast.packedGroup 6 0x474ca1a4285850a229c22e8900834f44547ed818f217906660cc91610cde45620ccc6730ce2465a0c9cc330e66301204bc199012e064c0c781a72225064e7ec81931f810a16453926508fe4012141c5c328310a0609885d884ff17d44888bef0b9652f213ec3951d3d09ee08681ae84ef54ac13181a4842f17dc4b5411f842e34ba01bc7ad006d02be1c483170e363b92047c11f04a2023c1ee80af01121902132c6790cfe1bfa12ac8b50e8226ca123cf3127ad09161e48d80847702140488286847311fc11b401188461cdc14040038022000a0d2c011034908de00884ec846b0044669423180223402117c0111ae908ae00882348453004458f422580222e1a10cc0111869084e00884e8841b00446a6420980222f820f3c0111ab9078e0088d7e83c3004463241d38022353a090d529025a04842ce80ad03fe09d40e841c7a0424de20dec31d203e42bc8558443217506b60b3816b82d606a63c48b6a82d708b40b5419d8f122e220b5c2211789059e6998227045a2cd20a2c3ed268a12f208fc25108064bc408f9064828701a4992408f88060eac04788e904aa1ab418f823e81bb004406e41378846042406c4131802204c409b80030f1235e209bc131026e0d0c0c84137826204dc5c28bdf0446359c27a8309291a16746a58d7102d2356c26b83d8826f0644098c01101ba04c409b814306861e240a241438f120d0c5c4413782620d0c09741318286059c3c48131072613d409b8be3061252342ce816902d504de27a8393044608dc0ce8309291a16746a28d6502d20c1c6ab813709be17fc8cd419d89ea53fc6bb4131966e13d43088b89061252345be856d0b3a2dd45c184f702d22dec2f3819d02621d342ea419d8bce115426f81310d52123a0cdc06f2661059e5ac8bb1291a088c664856d0b3a334427b86ab1952059c63885ff0b8a460c1d28bfe82cf088c308830705161d443d387e88287059c0a181918f1235f20a1c01102ce1e246bf87890322059c5c48143028b185ca3d84f5028a340c1608d76828713d45f18c670446050c11b8d5f1aee16746a8875d1ad506460b3812e82d7076c5ed8bd717a61b8c2f582d1092e21ec1e0858a826f2d3464d8137174d059e0088003290e0d0ca46859d02cd05a636b82010e7e1dec5f741679886318c5ce8c61026e2d1a0b2c165175a1c4c5d741658e2a1e12055c4c328c5020e04180ab02ca120c23f927882cb122c84d414b829630b438a8bfa82971c4c38c8bfc826b1ca436a8e2c825f1e2466e41278eae4ad2091c70b0dd61ce2089c2731cf9040e0088cda820307741f9876b062e1fb410940ff8022327a063c0111c3d02c62b982e8812b00446b4405d8222042c5c14053818a266201bc3b3087d00c634d837e805f0b0c5c2402180ca0602008c021005e00c401b928300a6220402e94e70021014e01780372506008404a94e7018e014a04ac02f006e4a0c01084370f42004498788750bca08bc28287d9259202c43c38593072a328411e8149012a03262108362816300bc01b92830f42008421b8011261e21d4117841f004a059c29b8229111a3a541d0827307920f2c1bc820d05fd02564308536806f00dc017802100622ffa02ec02119ad00c6a788030806f00dc21f802e80a7004458e4037805e00dc029801129ce1f82029c037005e0c9c3d787e129ce518404a80c923de2fd402e8b4320ee014a02ed51129ce518404a805d0ff602c42c2816880bb06a4142805d0b320912077cd0901bf53449eb40c9805e1f84a3080370f5e0c9c3108bf5172a08945a195210162072c0d440b1a8c254443fd8d091a0e4c1ca908e8129a20f7c0de81cb0ace066c0378ecd1e6901764e69501104e0a0a01bc021186500be3c6805d01622c1430e84e7005e117c01b952316d6037c2c88d1080bb1874273802f2a462dac7068cb708be348401b805c8163187427380211a5e00bc690803729ca0f1ca918b6b1c1a2d7c58680b10202037a058cb6b196e017669480ef1a2100de30e84e7005e53941e3952316d6008469782bb045e2d7c582402f804234bc30e84e7006e03240178cb70062040c43c881904760c146948b6b161a0aec2c280b11a4100be01080c9006e34bc017805d16d603fc0918b0d1a42187427385fd0d8a0c1405881018b1e344207fcb6b064e178469486930c6e192c3ed85b5025d017601080c91a5e01745868021019200dc30e84e71a0e537498386bf1a5234440518218805f008406480371a5e1874273862301fe2dac0178b5f0246536c1e383d31a52339c18b838b0f46028c052931d060903fe01080c9006e18742738d091a0e537498395210e1e1afc6948d110146041c22a89c307c612ba077c4e30b0503260088aff059a345a058c5e502c9016e1e48f6a805f09ec1128b6a804300840179461005e008408081350af6031c27988750bca08bc02d8881112e042c0f087d90fba223496487d305f614dc45b85b7018a0e143f0939d0796187a04ec39506d500be010802f012a0084017809d018e04d204ec3fd29060ad4175402f804202c404e802f018e539c21f83a10fc100be01081010162027406394e70192071c0178113048e03bc2bd85e50f0e331c13b8cbe805f071c0178509113208242f28772805f071c2bd8265005e078445540c980420404058809d018e539c2bd80ff087e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c0e981c70aee277c69d41c7838e330409c81d3035e2f3c2c087dd0fa60b7446f8149117a33b20e3c13903a617dc1f6840710f21e046a2870f0bd633a46d841398216043409c41af8f1206bc13d8d51021604e66a28879198104ce0268b751a96030458785810242074c0998cc102160fc41ca8139179e053c74f881713fa0eec3e88d511052066652580cc82730304587813319820e540268b750216352c2c0812103a627e499981991aa104ce09090790355048606081d305ae13d426c40c1818204cc16b81208267074c76989f908422dd46a894c713be315437292fb1a763514a7c8cc0824354440d540c1838e354468881d31a9601345ba8121035651ec5e7841507da04c418d839f080e04cc6a2857309ee0d4420381d30bee0c2427a948702d21e0462a8d3b0f6a1e6406087d9029204e20e3c7891a21048668881d305ae185c090404d83a6013416b8ed30c2e3444090c3092a3901360d5804d1a220ffc74a8c20809b54746a581d3081a0e045e7804d038e2c3a026c1d3081a0e0416b8c210bf22dc496f8121074a02449839521009a33046a281ff07be0e4c38c8279054e462a0e3cde5035d025e04b81a4837b2f041108b66837311a49a6846683571cf40048d4b0e6633b2089c4230225068e9418218833305244fe40e7883e07ea06cc1a30ad5035e30c80d718a50356708816e81a3000c0f1409f811a034201bc43f0046547c27a843f083e10f41e48023006e18cc2ce81cd01ea518c07980c50b360eb498f92b700ea17fc20f87ad087e027c5238c2f01aa2e3c08a8b2281ab0e146028bff2a2630ca04fcc191726300c0ea8c1a806f13c448880d90c6617240e281cb0209008e20f843d07924adc03a80e7006e5294011809f0bea13c448894d3050617240c184cd020a093204fc4f5034a008c20f843d00ea00dca5280e707961eb421f9493263e4c6c95b82ef085206e406a81ab01ea030c01493cf0092027c14a933f06021bbc0cc925f037a0b5c54e81a7221a3f0411c9110837b1cf452381e9034e456c004866d005e042c0e34199837a291c0cc81e9831a067c0f48fcb1f8a0b2c7e14199948e1cac0cc915b05de01740e3c24f0ffa200440f93dd0622442445a8fd0837b0b5c18e8236813f03d40dc80d5018601244598473013d06ae20f843f087a0f2c03a80370372008ca5280e707924c7c95b8299053e023414980e3030e0c040ae81ab24be060ca5441ab883e10f41e583010c6606941e4843f0f5a4c6c17784290e561694a84942b05d206f41eb81ab0cc2071c0f8810b062907c65c1811116b107a65a3810b04422e620e3d0d1062207a440e9347038d07a61649022837b0b5c0de41b985fe0a4c0794023883e10f403a8037294a039c1e492b70372008c05085f509e2244401394d30b923dba011c1b900ea107c01b80e7087a0f2c1e4843f256e119c92f81832952061c01141b980ea107c01b808d009611e20d8c1b1032a063c85a41b1a21e067c85040e781ce107c98f87ad028214a4a4640e7883e4c7c3d681410be6532c03a841f006e10f41e5843f01ce008e17f82930045039ea46841f263e1eb40a0925f087a0f2c1e480750e7a13f401b810707ce10fc98d92b70ada189c29382670e7a0e1404f847303561abc37f86810da60a940d2807701ce0b5c15d8013805e08840098bde81cf1cf400481b9005e1f443ed81f31b3216b42f78bd11ab2087c678409f87ca0c0203ac41f162e0bdc18c931b03d2544498f94931ce610fc21e837306ea0dbc1e583cd079e0c0417f82d50d3a01d42e485bf0c2a51240f8830504ce13d4a46809f0282149c23586b1050a308204fc4f5020a061c2d2853b0d62118c32a86fe80eb0bfc18092b705de24440d2809f061601d48f080e301ce18cc318941b0be61cac02e81b121de0ca60b282210e2a0c9638c8b808363407c85790c1036242aa03ac30105fe244404f830b034a1a7495b8097064a1bc437786550c621ce40d585f30aa6099433e805d050a0b5c03a90c0864b0c0417f8911013e0c2c0d2809701aa1a7495b84f50dfe18c407a94170a5617cc061802900ba291c16b8237834e291c85b823721650c7e0ca8fbc8617050423892a0860b191c9bb41f183e251120f4c1e9083e2c5c98f8b5883d3107c18c843f07460e840f4931b256e2c5c66e8aed063e0504668871306150bee73982f7083e0c1473389cb06ee233a17bc319087e0e8420f931b186e2c5c21f83a107460bdc17d831f15850c862fb8002863f497c95b8385291a15b45ff8b950be208842b78c32863310fc1d08218860b0c641e592f485f70bdc21f82fb060a08bc58b8775046a1cac0f483a3028204348608423044210f41e582090633108c06d937306e2233a182c2fb162e1dd421f872b05ee07a41d1814107424adc182830b021643041108b9486171dd4395830b062b0434668430ba18208845d84305a56e0bec17b8b170eea059411083038e8a002217dc43f0746069411484f10bea256217bc26b087e0e845a140fd81fa024a175c1f127ad0ba6280832503010b5621194a685a31ad426d86ec859b1a6468642c385821d820fac58d1a89039607281f5169d0b0623a804f247d0afe0868d1485774a3c936847d253d05161168144857317bc1cd40af822202ba15ac39d07b90a8e597822716c50a2e2e0936e850f) (ReplayFast.packedGroup 6 0x94438781e4803b0f4c1e384d7034a0a3c14b906522a23784387801d038203c415780a303cb0b9435f81ad035234cc2a081fb024235da0d4cdcd035100460b88555040618a4a6d80a7073a07940348093001a00fc00880f083cb05c42aa8553040618a4a6d85bf0b8203d407981e501320046342801101c1075e6e282a282e3523410140a78406166c0b8839f014e075a13dd19b233e09f48c742238bf2080e190907909cd030613d80c0820317bc3cc9223056d014e02982f11569014e0808b0500a62b4c0d283db0d3d014e08082e302022c1411481a504062b7c1118b130c2613c4a918aa10dae3834a728aed0796090c58c8e4b09661f6457b8ac32592014c30f422382022c140d282232a462a82101c101160a0694a918aa1044638345768393060e2c4a080c1a50202539c590410182021c0c57b410184520bdc56f8b1305e22ad4065820315a60ab40d286cd163a0404388420385e22ad40d282f707fa08a410184f1017a03d412d80f100c6007417d800d03310bee0d2822909e202f407880f500c647f421f42f7806e08a2178c22913be0692174c8cd0e2a040a171c69f16090ac621182b1181d0b7619690f6858b2d940908b6084cb09948dd424598161c4c60841e382061c540f14123a98e0ff41e98716808700fc02182448227044c16281230d710b4ea0d82d285af346c0908d1285ab18546f942d3a3da0dfa164c00b28690b069db892301e506ae11081aa85770fe41fb8b46856f029436084b082ab1c140aa42a78b3608e2053c5c10b7a451c05341efa52e49ac0f7928c84b317cc12c401f803e0862026c49300990a4e242804c851b1164026428989be0132142c47f009909f623e804c84f715fc026426d891a0132133c48b0099023e1d2808e82031064080423d81ca182a11cc429026105e605a8178846f0c84353421f8612000a10ed48d0005085e10b8002841b0d0c00141fb8f12357a0fac7891ad501062fc9209008222e20f9d3b72132020a0f7c47b00990356110810b0832053406a85ab066903561ca80d5047a1d2426541e9a62609b43be41e580d621aa0e9c2cb0cda0bc4187881d103622c4968828c83a3122402641c7824e07060ae86fc836f02340438026822b302c59f811517ed03f603280fc83030194645921f0301025e0e88096836717243184017801e005c0494147828e061c0784199828e0b8a0c2d4d1266d05be2c08397036d0586a43800281cf039c026413f803a005c07040838106013209cc67f26f904ce110810b083205345189202825f160440b40e58316039208bd37d08da02ec07a405d80ba04ba073d24b146e490a06dc2652869009695b80031396009409982fb018e1cf40cc80db01ce05842d181c1059e0e9c2ef82352571039e09980e707964e9a06dc19902660bec45f8ed3084e036c10e85bf0b9200944e5816f01e603ac27980e7056e04fc0c281c503dd039e95b813305f6272c0cc8025117e3b4c06d80f31596045c07386f3075a04e44e9813e82df4adc09982fb004a1cf406389cb02c2013456585a702dd066621f813282df0efc94c4139809a03ac02585a7051104ce95b80dc824f0a14026412188aa0132060c54b0b6a1522026c1f31a22013409081d3009a0b5c2108619267a07eca4b89f9291a497c2aa87ad0e5603040a084a721dd01360e981270be6013427a9438824f01340cc89f902dd013609c94e703a604e40f481d3033204e4093804d03f62dd409985ef0f32225c0e341ab821609f209cc199009a07ec5ba81ab088a225c2f78d391c96350c1ca810b179e074c0f9813908361ee474f8d488357049c6604199a92e2c3a093d497161e0664093816f809a07ec5ba816f1aa106660e985f720f220940d5416f8d863512093d079033206aa026c127009a05bc4fc8bab03a601340b789f9292e2aac066870f0fba21fc0fd8b7510f22f241698653179505be0e9804d019a1c3c3ee887f0fb24b24a4b81fb16ea06cc43c8b0f1a8a07d408685eb0a2616d49b6816e8367049c660416fa0f233b2026c16f009a074a0b7c1b302de049c0fd8b75179e35446608d4507f241e419c8cec836705bc3ee87d303a6185c0f286310c6617cc2b681d326660524a4b81fb16ea1694a6d8ced071e06cc0868d4483cb13d40e9416f83a6525c0d289df292e2aac3ec92c902dd066692f81d2824f074c026812682df074ca4b8037160e16bc56d412783a60c9ca4b81fb0282030409387750e561c548604127824e107498d8d50824f0834676831703f62dd41f883270fba20ac0e99497071612cc09380c10332350a093c20d19da074c19387dd10561f4c3ec8833292e07ec5ba85f3043e0694085816f11be1c3c0668d490c2a165c23a84fb247e0b0416186790a66158c09e8645024e198c0f2421fa9ce13bc4ef91d3179a279c6a4420d99da1f74415949703f62dd438a816f161d013692f804c83f707ec16b860f03a507ee0f98d1103a613d42fc931f29a610740d541f383e65474329804c83e7000c0f9412783f61d643a2812683f707ec95e874f256507ee3a68763257107ce3c4820c83e307c43a2875721fd07c687e874d220907a692f87270355071ea438c3e835f1acc0014139992200dc68741339972392c69a40c1820e4b1418e404d82663444a8e8d4b01822c3c0268b75026634440908139035e)) (q (ReplayFast.packedGroup 6 0x106020800283030604001427f9062000a13bc331000509aea5a8002837306e400142618586000a01bc03700050976a69800284b309fc0014235850e000a118c2830005006600c8002845f277c00142299222000a112d2c5000508669998002819b0334001420f90aa000a104cdcb000507f6a95800283f31f2400141f3a8f6000a0f3d3d30005078e8e9800283c3185400141dd8b2e000a0ecc59d000506f62cd8002834717cc00141798c2e000a0acc4ef000504ee3188002826718ac00141258bf2000a081c5f5000503fe3198002817702ec00140dd8c8650d2068d25f000502be5b88002806752ac001400f87f60d5a001c0dd000653ac10c400383e6003c104823101ba03440818003044a04cc0d18228800703740d181f301ba10fc068930f03ce17b408183f3046203fc04a8229076600cc37f86bf000603cc0438125015e08ba001d30f000611cc08580e317ba08d439581bc82171d0c152403381ba10fc068930f03ce4c7c07f80950dde0a7c14d803301e603d40f0815d04ca1b0405940ff83e603443b58095001e000c37d86fd0d7e0374104823103ba04ec114821929d6040c1f98133044a4c3c98f826b03ce0f4c21f80ff0bda0a6c0ec81e1055a3ac446381e30ef1034e13086fa80db01b438440c7812a1bfc07980f5282602b203fc6990d09003e00184e7018e035c09d8219012a07cc068876b004a3b4c064807f044a03fc0ba80d303b60fe42f882310cce06dc00780f5034a028c0ac82ad02f2042c75887d905f105e610c8421258e040a0acc219012a031c03f80c902ea199c0bc81e0818f000c27381f302761084114873d018e169c0fe8159253104ee0d180dc82530254333813a82034ffc05cc045017103aea4c8e590dfd00c6358938f006102e602580f4814b17dc364409589ea000c27384f5012a07cc1184095825202e407584f509e613740d181a5012a079c2f686c1092e0294104814d020204ac11287e7108a12c4a5980a317ba0962052c4211da608943d680a505d104a605c80eb09ea000c27984dd025206945dd80ff012a09ac11281e703c6125c7bd412989ba13cc27a80eb017204a407f8025041104a609481e7092e0252094c0ff04d608940f381018442040205cc4f501720782075c4f501a103a63098221029a36449b640b989ea086407580e909ea10fc09483a70346000c05c8bdd041e1cac11a82cf252d04a627a84f30346069421f83a1074e22fc09440e989ea000c074843f09cd04a612e80d081d303a4075c4f501b903a607484f509e6068c1fe83a1274e0e9c0d280d104ba0ff427a81a3017221c40fc8bdd041e04a40758565058d09761128209020604cc11840e989ea03a406e83fd0c6a10fa12cc22f0242079a107c1a30b5107ce18c80dc801f003c046820e837b16a40ae81bc83df183c0f740b381664a220f7c0031da6139a0cdc5f527e506460e69360825b04b4809412f8eee34ca096c12f24e90476800812f187a484208bc7f7000503be8a191a9032a404205dc73f122102ce9338285200d017e05984f500be062c42d85a50c6502ce27a805f031617e400c863301664e2421f83ff087a107439e83b30306169409285290a4e021c16082030e8a0024947900b032a0a1489b40b39a5e064427a805f03161a3a056c6fd0336049a02fc05304ee017c09680b304ba04b405680bb09ea17e4438811703de54b408e80f303e603bca90821d07be072c03682a081df13d42fc887101de07ce66a872b1ade1c6415741ef815a047427a81b3838e03ca08ec09104ea0474a908c30822f13d408b812d09921bfa096c4f5260e312c618405f89ea09dc2fc88710eea06cc08e812d09561cac02f80bb015a09d415741178cf2045a0d9c4f50ba6482405981b30b3a0a2c12c41b38bf24b0c1e49209015a174c3ba84f504ee12ac39582b504ea135c0f781c3036604120f7c1f303dd0ad62e984f50bf221c4157c0f309ae080c037819b059a4c9202fc12d01ea07249db805f037b135c0f741ab837a089c1168b3080e301c48f581a78c86069c00a9336825f0a14945409d8442053c30885810356042c1ca812f013a0eec3e887451d910a8e6058c0d167e1e445fb429d874a047a14bc20510a61fc4115420384064a320ffc1bf03fe4822149d2ab050a405a147c27d05264042138d39300ad09461928b5683a30a140e8927a847b38141aa8f310d61088e59f8c0d1812302c5f3827117ed00f60029085007a3fe2101d26b050a40220fdc23d0282176486f41a78c8a118424f419f834e07ec0cf818d1f9507ee18f90a683cb0fb41f58b4683832e040858177999e04345ab4171824234a2053c1fb1a310046101907929b617d405381a504460c840d68010803b2f6c110822716c9004600882030bea17cc0b8862909ae463c10181710c52004400e919a80cf1e246bb401d840605c431485f50be6135c008827b20f2029c0d2822306420a147ea801d216a019c8d084a303f60afc162406782e2004410186290bea17cc26b827b003a0c8483c8067061a0e7414e835480cf3cc49eb82b51f41007605382030be6088c19085bf0b823824a0a80671bc20e7414e81770ad626dc2174011840617d42f981710c52135c83c94db014e069411183210636154c2aa801115a20dfca1787bd078e0f4c00e80f501e6028c04c8e2709f2) (q (ReplayFast.packedGroup 6 0x3ec40ae86fa8017015401a8063009e015c00593e9244201ec04e811b218e21648a6800706d20184403880b268e4f0c038853f03c215340ee89b3098e0bb487d905723ee20fc01586610c86093c99b83270a2d01c604e8859000e4fa491090c7229a018440693dd01da149c45a90fa8017015c02a803500c601ec84c933f00164ffc14384b703c5015e02a8035009e4a0402b90e5289e44cc84c853f27d2483c0ac927303a2216412a8369000d015e02a8159006a4a0434c933f21320154027927303a208240ee851704c6382202ac03500c6013c03d805725024264a27809524e601540e840578ed2078402b81b9001a002c99b87670c86119428e826080c73e2c79b8679049501560de80550349013e01a8fff202e19e434c804f019e11a2027c1030cf236cc03d9099267e0784005943503ba0a1c25b8132806b013c7ff809d00c6155401a9469033e036201ac06303ba0bb47f286690aaa3f2c2a980070a9a07846d9807b098e3ebc9f480351fd601844039347049e0c9c3a3901927f20612031c0ed0a4a059c80c404f84ce018c027809d00e20254076852721ea063c863914280e3013c1338555012a03ba02bc0712385013e133826d02b64aa402791ed24362b2c9dc87691246452400384c3212e01841389054809f09b4133815b25523df403d81e1009e068c27d85db096e069c234800d00161d9a027c6e727d2486c055905503c214fc7be807b020612dc2ed851b0ab6001c8a4836900c2202c40693c327ba26cc02b90f9212e013c06e835882b7099c04a811b02d614fc0ee85530aaa0bb40039143000a42149f480590cd248641b48061100e202c9a393c3049e26cc0ad832721ea03dc335416b812a03b429292ad02cf216433240eda67203b49e4411b837a0764104933901db190c16440d9834a07640de865880c7099c04a927280ab44cc8ca81951ffd011604a82c0807343b413e90e080434a7c0108095251e09f49364021813a059c94f818b27ca025401092a500721d7c92b4039808a52ec32b82ed00aa479c90b923b000e12840e9909300c6038c0498bef20a609040cd8443036e169417780d9027d0086004929f0a4e43c40ee850702ce4f94022818b031a0684952914124ae4fb402a82990042485c8f3923b01ee0ccc01c80ed0ff21ffc96887c71fc6046c84981eb01c6414a0b3d29f012a054e8058267251d0546947814fa0160a14936414d812a48c2096c2ed0cf6049a074cfed200e0b2c7f040cd83ea3482065c1a30206518a060c09501e502a604a94210df9027604a80fe8137354c0908d64809b059c389801c805f027401780ff03b2078c026809b26361074029812d17be053467f409d83c603fc0ec804d00a6026c0668529025a02a416081b110f210fc98d841d07661cf404e8fc70e9a0a7c89e409b83c600bc6b381e301fe076409681a30276181c0268053005e2f7c02f843f070a00dc2b68b85193a35f411080cb083608443f387db098a11140518cd701ea41e403b80e919fd00be0f180ff03b204b40178bd701fe07640268053029e00bc21f809b074230a204ec1e301fe0764096804d01520b048a0409b83c603fc0ec812d009a02a4160873d036a4502017c1e301fe0764096804d0152014c160809d029e443c89c82210512026c39e9141005e1ccc9878cf28137013421f841d0742026a04ec0ff03c60764096804d015210fc1608053013a1cf45dc81510e66450204ec3a1172901360f1809d009a090a04ec0ff034604ec0f280ff0a5e078c0b781d9025a0b040d2809d1a3a06ac0c18d16813b03fc0ec81a50a5e21e40f1816f025a15b404e81d7177e2d8c6898caf029e0ae204ec0ff0a5e07640d2887902c2078c0b782c1048603041448c4d16c232b41fa809c8183466c1108b6a809b03fc0ec804d034a078c0b78d33025a0b0469080a70512466c0b580af10b6029c6278cb70d821c549448153251901360f1816f1a5e06a407f81810a4a114c11881a31012078c0b78d3303b204b4160856d029e05ac8d187772342504c07a80f100ee031445b87eb0fd2217c3cd804d0e8e03020d4c0ff03b20b8a0c0c0ff03c605bc69981d905c6078c0b78d2f0462068c07f880903b2078c09682c1030205ac8cd418181fe053c118827f014609dc35f81a31012128409d85c903c605bc0ec812d05820604887918f03520a143878fd5112a14ea121c16f01fe07640968bc4830308845b580ff034608c44048d1882df03fc0ec812d00a61e240b78227045a2f8c2978b3682df03fc0ec8053025a0e5c3c482c1030205bc6be8bdf02c2318c1838c9d04861b5c0c18d5a82df1e2407f81d900a6068c09d919b051205bc5e98be303cb1b5c129820082df0e5c8c1814f210e443c3f4942b0fa600240b78745050a468c292918e83070a248cd418183b207d45eb816110f214bc0f28d6716fa332404e80528153060c21f8037074202a407e80f2825b05e407f813b0346169208ed211025a047461e8ff880430604333802082e710940b982da85870b0c8cb42c7a51a49ac13e929c858746b413e91b6857f0b0409342b7a72e12d407942b5865e0b72157c2e700fa0d3c62e42358cf208d2052c161080e37a2001c0a50005066e0cd8002854f4c5400141ff83fe000a02fc05f00050a2e1538002850f0b5400140238046000a141c6cd0005) (ReplayFast.packedGroup 6 0x7240e1808b05a609ec9218039086201ac2e085c70642040c8f986ff0dfa00b413a86e1000208fc12f869d06fd01ae0de81d900b600ec0e1808b0392021421f809500d617242e791f30dfe1bf401682750002097ca24837e8003025432783231d9a02842118187028e1954000823700b2065a035c095027500ee0de803a80b7025405c94348077025415f4033806206f406386450c8600c40158003012a07640de81c9028600cc26b867f0df21bb418281368067025401c827b0862490c3b28095006619f437f4033887e025463a91d706aa0162018c02b087e000c0ec81bd012a040401d81c90386024401886771c0a19ec02b8063051600cc88f805a80c7176487391d9248e01661968bf680af0c84482403b812a06f415b81d9020200ac21f81f3000603d4079918f006a015404c842d0076073c08380570226038413c808906fe07b402c81610f6a09aa02cc6ad012a0adc080803500aa10b407a80a301e610fc1ad818b1a6626dc3b582030bb20c9c0fe808f1e8a1ce41cc91e304660aec2078701107620f425081db0be21fd440f884303ee08ac189831104261f6415692c90f5604ac07d81de80af00c433a86770406045c122403b812a07640808003037a0adc8c780350056015421680f501e60264051843f037e05b40ff8163004e012401d82a320ca101c11e403b812a03d40b680f30132058c013804903e60a841398b488057015c0ec80950056135c0e68003037a031c15b918f006a01641d284330075018639e814e80771cf401d4059839a076404a802b09ae06f406382b7006a000c8c7805700b20e7c21980610cea4e3c01d4061812a001c1538247025e080a02cc05703b2025401584d7038a073400181bd056e037c8c78035040601640038117086604ba02cc3af0cea4e3c35884330d36176405f826a80af076404a802b09ae073407981c5039606f41d683a9044a08640e382b701be080c02b8675271e018a02bc09501e6071c01b80f50132048c0dd402b812a073407a81d9016e00ac04a80da8057015c04a81cd075206f448181d90582053c01586d70e561d14101405780ae02540e680f52826071400181bd0dae018415b86ef231e00d42198ff7226249a402c8f9d061a0a549064061812a07340de82be80af02540e680f5016e07640de802b27fe031a01dc11f029d000e04a8453007602ec01d80950dfe01840de81d9007601141428095000603d403581cb1f72015c2298049053623ec101850d1aad015e03581cb007606f40ec804500c2000c142845301d231740b080af00ae0eac123855880d7018401d81bd03b2011403d8453000600d41428fd51fe610fc2168d15051a01ac7f080e9269e095a035c061007606f40ec804508a6000c01a843f050a3f547f9842d1a2e025407a80f301323684024806b039e3f1c040868306ba01b47f44081807606f40ec804500c2000c04a80f301ea02642298035087e0a147ea8ff3085a345c024806b039e041c0968d1509ee15b40f98031177a0a44308837f0e62150c444887d0eb64bac05882030bba34cc38281e880d73454062806b02be009c5de816303aa1a0a001c1cd0386024421f80032252443c040912c8007073421f81c903b206f40c580ad0c8e190c33b8e05015602cc00190b52346082c8c14003839a024421f808b0386072404281d9037a447c0c5837f00b626b4019800305de108c11c8281052e04240c39090816732943418cef07261c6492a40ab86b6192455b80aa815b024404a87c10d6102ae055836106ba485a055c5cd240d01ee00391a1246e07340489251087e0202030c1bd03b200ec02284a3094a048400391a1209e070c071913f03ce423c1028bda807702540de82c1012a01ec07a806109420a14229818b0156080c0568fb900760bd428688570f8e02cc0e28fc701f20464193833307aa3f82059cfb9012a03cc07a84a10316073c7f9806b02fe03dc12640ad812a01ec22980ab04060a140e5875b1fe502ae03d82851faa114c01a8095024e01840de843312c6053c05581cb0ea23fca055c1d9037a02ac05692831776037a056c11f0dae0e7c1d282ea8157025407a81cf087e0b6408f407b80c202440e686d7087e0c32030c1d900c20a24090807b0122309203dc453037a0254079807b056e02b203dc453006a0a147ea8433012a049c33a806102420a240ec81bd05ae35849419511271e06d40a74061837a114c142807b012a03cc03082b7006a308c9418fd50866346203dc091184501ce21f80a680c302540564057812a06f415f800709460a2c142809501ea028c0de82b7046209dc03081f9087e015c0e58fb880c30b1468b8d150f2232b202bc72b0ea6080a027c04f0056001c2d281a503c201c40a080610b4a078402b8071812a049409d4057800e169402b94db009e00ac0d2809504ba463c190872b04061ddc0b2822104a1015e027809500ae0ecc1d881f90bbe00dc10186fb0f3a018e3a2814e80c30a1425184911f71015e21f84b900ab490c1428ff2809f025428586fa806b48b41428fec8057025405d400b812a00ba003c00b000e0254059802f0201002e04a8007200e4a24133929a800f0254003800b051e0a4a003c095213203440f0853f289e4cfc9f48699001603fc09d8859041204940038e0900560a1490c914321ea0da412a402b80e6)))) (q (q (ReplayFast.packedGroup 6 0x1ac00681270106154c21f8057814e00040d283a70bbe050424881f080970254000804a801b003405380950002027401780130b4a1a1423780a8801b029c0008095013a008c01785a509ae09740f085c100261b7c37e800d1b59004e02b86ef005622fc00940578002008c36e40558cfa055200cc01900aa332421f83a718510156614800100a6002c00c809d012a16940358b7d00aa216486393e904322f5c06a8cf7017e3a5202ac051001600041938019012a02742d2806b02822df46b2805302221c641ca804521b20e8414f8cf70406035439589f917ad014604a809d0002002c2d281e10452135a022c0950dfe00e409c80568033002c6908019045e00040298bd7044e01445be83ed072e011404e856d1aca1e2425e810d114605146b587dd00ee058470686d7040220ac0038c5f19921c3c19e40518032548c0664019819a058400c8001034a02546908d5316fa317c1168799041a1f643ee8bd7259221fc8438d6703c6359404d8dd506fa1c3c10b8cc8803300040d28095024a00640668d211aa62f5c1138045035e548412e8d65020e017c2f38188809700bc01b4045882a2f5a01bc5a50139006e04a802f003600042d2821c80370c8404a825c8003025407f81d9037a000401b81cd03920244045843f0096006c0b09521008a04c41114045812a4edc052831b0e7a014200dc1bd006e4edc0ec80950096135c0e6843f01220004022801b00aa447c02c92590e8a496a02cc75b0ea24ac202ac0090eb60b1a022c1d9012a012c26b8037039a10fc0458091039200040de872b01d6011400280610e56447c02a925b0eb64ac202ac72b00aa337492c87890bb101563a591ad247a016487b4045887e011402a4059885a016202ac72b012a09ec0188009058e10b42ec401b8122070c0e68001012a07640de8f31048e050ca22827b00620024947842d023e006c11d837e809700dc0e6843f011602140e481c3009501460c9928e8097174c000809503b206f411482590b9205a412691f31e9a1cf439581310502047c9584037812a076401b8075012a06f4160809501ea00dc05b81d9037a01440809435060a01e4025405183b200dc04a81bd024e01e40a8873d223e0e940364037812a06f40ec84d7018e0adc0288203006e258c0a840518e1e015410b805080ab076404a84d7037a031c15b805500021d6c3a280e702a207140e587cb007e43a4002880506663f5c7fc84330a1a32c4a889283056501460de809503b2135c06382b700da0e7c1d587450566054201bc1bd03b2025426b80c701e603d404c82c100f60584106875101ce072ca9080c300a200dc040839f0756064a040c1d9037a08e414e80de80f707643958247075601b203cc095037a0b0400080790e8a4a3203cc1d9037a056403c872b1e624f2403d83ab048e049c3bd80f480f706f40ec80791e624f240ac80f50ef601b203cc1d902b201d60818169027501b609380e700da1d6c123820280db049c073875b0ea21abc101931702a101ae092825c803f007c0c6803880d304e413d401fa272007c8984061856a4ba202dc42502e6086a01fd1391f8e0a14898401f84fa44f200ac177064e04440e040138026025401b80f301e20bf400a867b25e61ac432680d2802b025400980f301e20bf401f8161015e0ff421f801f012a03fc017843d0322091c704841d1eba0eca009c43f001f524c00a80991692038c00780611d52038403780bd02c202bc04a8079027e01441fe829b075a016c09e81a5012e004c0ee82350e56080c03180338066466a031c165065208845aa871316ad004e0d2873d012a018c00987bf02a1018e04a817b05e61efc0194061874e523a007c00f122a003ca49809501a61914358400fa926005404c80e301c201bc0308695001e025437d400f82c202bc1fe82df087e10f400583a907a2091c704800e80c302f40b0809507fa01843278063026a002c132814b04050186030806387a6531a030c3fd122a1c5a02dc6950f2d005601b8051012a096c07a8015013a064421f4057a1da3ee413390e88097054c94f4041801a4fb400580f50096036a006c0570016070c9ec853d007e01840d2800d03de03c48638215007209ec0d0800900821eb413740418386016a006c1c327b200fc00580fd0aaa003400b93d9007e09ec0208268801b003401b825a80c3070c9ec803f001a005c1178d8500c201d412d4061838608bc29e90c70ba609a413d405b8016196c1da4039807243a202bd0c7024d0026004924a80ab025401ac035246100c6018814c8077025407980f100d2081a019d18f050a3f52018d22d04fa48d2016c02b012a4eb443b86fe8057025437e86d10df50026921827d249d000e04a809323fa00fc26782ae800302540de81d9000600ac000802d02020adc21f80310392024415980090a82047a004c09502024924019922f085a0022019c43f00661a5c93640338d624f5c33d80571c0a018a018c02b012a06f401682b703b2040400080550ea20182016c001005607640de8095005a0724048808b00620bb426b92d50a464df42e98355156e08e42e9843f022a047c8784031837a0114015843f0002000c0de809504f610c439e811f24d900b60de80c6800300ac0ec80310002024415582ed00750006018802b087e000c0ec81bd012a00cc02d803b010a) (ReplayFast.packedGroup 5 0x2e001801d0016006400b821f048e01440008095006600d4101800f0d2a1bbc35880070eee10cc3228d3300461bb2007c09501e603d400c8017043e014400e8033000208a403886fb034a00ac00880b505c2039c01c93a7001d007604a807f0033002404a80510365005e00081e1006d004e04a800301ea004c04e80030002025404c802f0b4a078412e807104520c8406580c3008e00a40248017006a003437d80191f420a24101811d000a43a41998671139d005e000809d012a004c01785a503c201c411491e304ba032c001933f038d004e06080038036002404a80170df61a5400e8013013a00040088231005e040413b85a5001a0784038801f0d62191400c80d3051200940d6918500fa000c1da82b123c5007e04a802f0012040400b823104ee0034009801e802f00240098095009607840f181390452003400b801f853e004404a8019051248a49229185086605c200bc0950012012c12e85c103c208a4006807103c619d4009809d0002004400b82470d624e3c0168de10d3215ac9ed93c10032010ca238289076e07ec914843323090076009800105c500260098001012a1bfc00481a50dae0b8a004c0950dfa50fc04a801f013a000401785a504ba17040f08229043e01c437f81390dfa004c0088009003a0b1c026802529b6035c3ce83b505a215ac04681750251007600f809d012a1bfc0178139006210cc0008011001216940f0821f0452003412e85c100e21bf400980550e563e842209481004215ac1938345057a01140328041011a0c4c0cc881d02ea4d1c00e874d021e048412491d6803f025437f801f001604e413d8001012a00ec37e401f803e002c04a80690dfd007e04380a8802702740008095087e00bc2d281e100d60a0c10f81a50cae004c04694eb053e177c0a0801f28361554064805706060b0a02bc06300ae063487390f704fa43f202bd14f226a09f48a2401f8002050404a801f04f60b1c031820f02ea199a009c057013a000404a802f0b4a078410f82830025015e04a802f000202742d2806b002e37841418657034a010437e801f0077057401d403980020ed401c81ac80a70a2400c4011870a0004029843f072a0e3c1cb8ce7196e012c0f08095002204ea02ac6b500a900de0058036807305e402d401f803e09ea006c059012a029c02581e309ae01ac0068001034a027421f8e73053e0e9c0a084910072055c02b4059812a03cc0538001034a0254025806b03c6003403983a70922050402c86ad09ae027402f806108ee01b414290b7032a428a036d0b3032a427a030d0e9050a438202fc00102820d647dc4059812a029c02581e309ae)) (q (ReplayFast.packedGroup 3 0x4d240ce401580a2025401a831302e2206c968920d24d230f47fb400f80020274002800b012a000c028801101ce0a5402586ef0026001c0ee817d001a069401a803f006610cc0ca81711fed001e00286ef0016025400180510022039c14a81610025001600080370006001c04a800b00a2000400880e70536005c038809d03ba006c00285df05060e9c3c580f504060694023804f0eee00548744005813a077400180950016014400880e70536005c0078327000a08a4029800c800b000c0288095000e00d4002803d059609243fe881f062610cc019400f8006014404a8001013a0b8c00b8071009e0504874805d01c9) (q (ReplayFast.packedGroup 2 0x5014079400180a202540008009024d00060058051002e02740008095000601c400880e70096077400380050bbe0a0c1d380330406069403180c90aae1d140a84005800e027402581dd000a1bbc005809500060144000801101ce0a5401a801700e215b400982bd02fa0694006800f0292005403384330856) (ReplayFast.packedGroup 1 0x60004005809d012a03d4079809900de057400282c1218e4fa42a682a50552027c013800702161be2003c33f068e0412002c001012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34922 : (runProg 6 (evenMask 217) (s34922,get4 s34922 0) p34922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h63 h64 h72 h80 h88 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z6848 u35 35),(R u1 Z3 1)⟩,⟨Z722,Z4494,(R Z7567 u88 88),Z722⟩,⟨(R u93 Z1530 93),(R Z5352 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z6134 u35 35),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3712,Z7092,(R (R Z166 u8 8) u20 20)⟩,⟨Z980,(R (R Z4705 u63 63) u127 127),Z7754,Z980⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z6314 u35 35) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,Z7284,(R u65 Z441 65)⟩,⟨(R Z1196 u88 88),Z5007,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z6487 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z560,(R Z4266 u20 20),(R Z7434 u80 80),Z560⟩,⟨Z1411,Z5176,Z1411,Z1411⟩,⟨(R u60 Z2252 60),Z5915,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3207 u128 128),Z6640,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,Z6907,(R u65 Z30 65)⟩,⟨Z778,Z4535,Z7618,Z778⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2454 64),Z6184,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z244,Z3761,(R Z7179 u35 35),Z244⟩,⟨(R Z1036 u88 88),(R (R Z4920 u63 63) u127 127),(R Z7789 u35 35),(R Z1036 u88 88)⟩,⟨Z1924,(R (R Z5586 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6358,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z4147,Z7318,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2173,Z2173⟩,⟨Z2989,(R Z6534 u35 35),Z2989,Z2989⟩⟩,⟨⟨Z577,Z4320,(R (R Z7456 u35 35) u80 80),Z577⟩,⟨Z1444,Z5223,Z1444,Z1444⟩,⟨(R Z2290 u100 100),(R Z5994 u35 35),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3339,Z6684,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z6968,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7680 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5434,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,Z3861,(R Z7199 u80 80),Z293⟩,⟨Z1098,(R Z4947 u20 20),Z7846,Z1098⟩,⟨Z1962,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1962,Z1962⟩,⟨Z2754,(R Z6414 u35 35),Z2754,Z2754⟩⟩,⟨⟨Z508,Z4183,(R Z7368 u35 35),Z508⟩,⟨Z1342,(R Z5081 u20 20),Z1342,Z1342⟩,⟨Z2199,(R Z5769 u100 100),Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),Z6562,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,(R (R Z4367 u63 63) u127 127),(R Z7492 u35 35),Z599⟩,⟨(R u29 Z1479 29),Z5262,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2314 109),Z6034,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,(R Z6764 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,Z7050,(R u1 Z102 1)⟩,⟨Z932,(R Z4643 u103 103),(R Z7733 u35 35),Z932⟩,⟨Z1755,(R (R Z5493 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2522,Z6270,Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),Z4062,(R Z7248 u35 35),(R Z352 u103 103)⟩,⟨Z1141,Z4979,Z1141,Z1141⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨Z2785,(R Z6451 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z539,Z4220,(R Z7408 u80 80),Z539⟩,⟨Z1370,Z5139,Z1370,Z1370⟩,⟨Z2236,(R Z5817 u103 103),Z2236,Z2236⟩,⟨(R u60 Z3068 60),Z6602,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4430 u100 100),(R Z7534 u35 35),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6082,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R Z6797 u35 35),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z6853 u35 35),(R u1 Z18 1)⟩,⟨Z742,(R (R Z4511 u63 63) u127 127),Z7581,Z742⟩,⟨(R u93 Z1534 93),(R Z5364 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6142,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z175,Z3718,(R Z7137 u35 35),Z175⟩,⟨Z986,(R (R Z4730 u63 63) u127 127),(R Z7771 u35 35),Z986⟩,⟨Z1836,(R Z5542 u100 100),Z1836,Z1836⟩,⟨Z2575,(R Z6319 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z465,(R (R Z4120 u63 63) u127 127),(R (R Z7295 u80 80) u88 88),Z465⟩,⟨Z1200,(R Z5014 u100 100),Z1200,Z1200⟩,⟨Z2150,(R Z5710 u100 100),Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R Z6498 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,(R Z4280 u20 20),(R Z7439 u80 80),Z564⟩,⟨Z1416,(R (R Z5192 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u60 Z2256 60),Z5962,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6654,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z6934 u80 80) u88 88),Z35⟩,⟨Z784,(R (R Z4550 u63 63) u127 127),(R Z7635 u88 88),Z784⟩,⟨Z1606,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨Z2472,Z6191,Z2472,Z2472⟩⟩,⟨⟨(R Z269 u8 8),Z3794,Z7185,(R Z269 u8 8)⟩,⟨(R Z1040 u88 88),Z4926,Z7798,(R Z1040 u88 88)⟩,⟨Z1943,(R (R Z5597 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2628,Z6370,Z2628,Z2628⟩⟩,⟨⟨Z496,Z4155,(R (R Z7334 u35 35) u88 88),Z496⟩,⟨Z1315,Z5062,Z1315,Z1315⟩,⟨Z2178,(R (R Z5737 u63 63) u127 127),Z2178,Z2178⟩,⟨(R Z2994 u124 124),Z6540,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z581,(R Z4330 u100 100),(R Z7463 u80 80),Z581⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R (R Z2294 u100 100) u124 124),Z6002,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3353,Z6696,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z6988,(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z4595,Z7695,(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5453 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z317,Z3875,Z7210,Z317⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨Z1969,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1969,Z1969⟩,⟨(R Z2760 u56 56),Z6422,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z512,(R Z4190 u20 20),Z7378,Z512⟩,⟨Z1348,(R Z5105 u100 100),Z1348,Z1348⟩,⟨(R Z2213 u35 35),(R Z5777 u100 100),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u60 Z3055 60),(R Z6574 u35 35),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z606,(R Z4382 u100 100),(R Z7504 u88 88),Z606⟩,⟨(R u93 Z1485 93),(R Z5270 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6046,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z6772,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R (R Z7070 u80 80) u88 88),(R u65 Z118 65)⟩,⟨(R Z957 u20 20),Z4655,(R Z7737 u35 35),(R Z957 u20 20)⟩,⟨(R Z1761 u100 100),Z5510,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2526 49),Z6280,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4070,(R Z7257 u35 35),(R u72 Z392 72)⟩,⟨(R Z1145 u88 88),(R Z4983 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5666 u100 100),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2817 120),(R (R Z6458 u35 35) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z544,Z4235,(R Z7416 u80 80),Z544⟩,⟨Z1380,Z5143,Z1380,Z1380⟩,⟨Z2240,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2240,Z2240⟩,⟨(R u60 Z3072 60),Z6610,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z671,Z4442,Z7539,Z671⟩,⟨(R u29 Z1501 29),(R Z5318 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6094,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z6809 u35 35),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z6858,(R u65 Z22 65)⟩,⟨Z748,Z4518,(R Z7597 u35 35),Z748⟩,⟨(R u29 Z1554 29),(R Z5371 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3724,(R Z7142 u35 35),(R u72 Z184 72)⟩,⟨Z1019,(R Z4905 u20 20),(R Z7776 u35 35),Z1019⟩,⟨(R Z1840 u35 35),(R Z5549 u100 100),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2588 49),(R Z6330 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,(R Z4128 u20 20),(R Z7299 u80 80),Z475⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5028 u63 63) u127 127),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2158,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2158,Z2158⟩,⟨(R u60 Z2950 60),Z6508,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z568,(R Z4306 u20 20),(R Z7445 u80 80),Z568⟩,⟨Z1425,(R Z5197 u20 20),Z1425,Z1425⟩,⟨Z2260,Z5974,Z2260,Z2260⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R Z6939 u80 80),(R u1 Z39 1)⟩,⟨Z793,(R (R Z4558 u100 100) u103 103),(R (R Z7652 u35 35) u88 88),Z793⟩,⟨(R u64 Z1625 64),(R Z5406 u20 20),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6202,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),Z3811,(R Z7191 u80 80),(R u72 Z277 72)⟩,⟨(R u93 Z1070 93),Z4930,Z7815,(R u93 Z1070 93)⟩,⟨Z1948,Z5601,Z1948,Z1948⟩,⟨(R (R Z2678 u100 100) u124 124),Z6382,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z500,Z4162,(R Z7353 u35 35),Z500⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z2182,(R (R Z5746 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z585,(R Z4338 u103 103),(R Z7468 u80 80),Z585⟩,⟨(R Z1462 u124 124),(R (R Z5246 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2300 45),Z6010,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3368,Z6743,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R Z7006 u35 35),(R u65 Z71 65)⟩,⟨Z920,Z4604,(R Z7700 u35 35),Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6251,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3879,(R (R Z7229 u35 35) u88 88),(R Z325 u8 8)⟩,⟨Z1116,Z4961,Z1116,Z1116⟩,⟨Z1974,(R (R Z5637 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u120 Z2771 120),Z6430,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z522,Z4196,Z7390,Z522⟩,⟨Z1355,(R Z5117 u100 100),Z1355,Z1355⟩,⟨Z2221,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2221,Z2221⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6582 u35 35),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4403,(R Z7522 u35 35),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5283,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R (R Z6781 u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7080 u80 80),(R u65 Z128 65)⟩,⟨Z962,(R (R Z4670 u63 63) u127 127),Z7742,Z962⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5520 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R Z6295 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4080,(R Z7263 u35 35),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1154,Z4993,Z1154,Z1154⟩,⟨(R u72 Z2071 72),Z5678,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2869 120),(R Z6466 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z548,(R (R Z4250 u63 63) u127 127),(R (R Z7424 u80 80) u88 88),Z548⟩,⟨Z1394,(R Z5152 u100 100),Z1394,Z1394⟩,⟨Z2244,(R (R Z5842 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6620,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z693,Z4462,Z7543,Z693⟩,⟨(R u29 Z1506 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),(R Z6110 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3469,(R Z6827 u88 88),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z6875,(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4526,Z7607,(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6164,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7154,(R u65 Z221 65)⟩,⟨Z1029,(R Z4911 u100 100),(R Z7780 u35 35),Z1029⟩,⟨(R u45 Z1879 45),Z5567,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2604 113),(R Z6342 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z4138,Z7309,Z483⟩,⟨Z1278,(R (R Z5041 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2164,(R (R Z5724 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u60 Z2962 60),Z6520,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z572,Z4314,(R Z7451 u80 80),Z572⟩,⟨(R Z1434 u20 20),Z5209,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2272,Z5986,Z2272,Z2272⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z6951,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4571 u100 100),(R (R Z7657 u35 35) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5418,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2491 49),Z6208,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3823,(R Z7195 u80 80),(R u72 Z287 72)⟩,⟨(R u93 Z1083 93),(R Z4938 u20 20),Z7830,(R u93 Z1083 93)⟩,⟨Z1956,(R Z5608 u100 100),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6402 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4170,(R Z7362 u35 35),Z504⟩,⟨Z1330,(R Z5073 u20 20),Z1330,Z1330⟩,⟨Z2186,(R Z5759 u100 100),Z2186,Z2186⟩,⟨(R (R Z3046 u124 124) u127 127),Z6554,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z591,Z4351,(R Z7477 u80 80),Z591⟩,⟨(R u29 Z1472 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2307 45),Z6020,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3378,(R Z6755 u35 35),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7024,(R u1 Z90 1)⟩,⟨Z925,(R (R Z4619 u63 63) u127 127),Z7709,Z925⟩,⟨Z1727,Z5476,Z1727,Z1727⟩,⟨(R u113 Z2517 113),(R Z6258 u35 35),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4052,(R Z7239 u35 35),(R u72 Z332 72)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨(R Z1999 u35 35),Z5645,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u120 Z2775 120),Z6440,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z534,Z4212,(R Z7401 u80 80),Z534⟩,⟨Z1359,(R (R Z5126 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2229,Z5805,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6590 u35 35),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z618,Z4422,Z7528,Z618⟩,⟨(R u93 Z1493 93),Z5296,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z6786 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3706,(R Z7086 u35 35),(R (R Z162 u8 8) u20 20)⟩,⟨Z970,(R (R Z4691 u63 63) u127 127),Z7748,Z970⟩,⟨(R Z1817 u103 103),Z5527,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6306 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4094,Z7273,(R u1 Z408 1)⟩,⟨Z1165,(R Z5002 u100 100),Z1165,Z1165⟩,⟨Z2107,Z5688,Z2107,Z2107⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6474 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z555,(R Z4256 u20 20),(R (R Z7429 u80 80) u88 88),Z555⟩,⟨Z1407,Z5158,Z1407,Z1407⟩,⟨(R u60 Z2248 60),Z5855,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3183,Z6632,Z3183,Z3183⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4468 u63 63) u127 127),Z7554,(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z6122 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,Z6840,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z6849 u35 35),(R u1 Z4 1)⟩,⟨Z724,Z4495,(R Z7571 u88 88),Z724⟩,⟨(R u93 Z1531 93),(R (R Z5353 u20 20) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6136 u35 35),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3713,Z7093,(R (R Z167 u8 8) u20 20)⟩,⟨Z983,(R (R Z4706 u63 63) u127 127),Z7761,Z983⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6315 u35 35) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4114,Z7285,(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),Z5010,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z6488 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,(R Z4270 u20 20),(R (R Z7435 u35 35) u80 80),Z561⟩,⟨Z1412,(R (R Z5177 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2253,Z5954,Z2253,Z2253⟩,⟨(R Z3208 u128 128),Z6644,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z6908 u35 35),(R u65 Z31 65)⟩,⟨Z780,Z4536,Z7625,Z780⟩,⟨(R u93 Z1590 93),(R (R (R Z5389 u20 20) u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2455 64),(R Z6186 u88 88),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z247,Z3763,Z7180,Z247⟩,⟨(R Z1037 u88 88),(R Z4921 u20 20),(R Z7792 u35 35),(R Z1037 u88 88)⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6362,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z4148,(R Z7320 u88 88),Z491⟩,⟨(R u93 Z1293 93),(R Z5057 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z5732,Z2175,Z2175⟩,⟨Z2990,(R Z6535 u35 35),Z2990,Z2990⟩⟩,⟨⟨Z578,Z4322,(R (R Z7458 u35 35) u80 80),Z578⟩,⟨Z1445,(R Z5227 u103 103),Z1445,Z1445⟩,⟨(R Z2291 u124 124),(R Z5996 u35 35),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3341,Z6690,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R Z6971 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7688 u35 35),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z5442 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6220,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3866,(R Z7200 u80 80),Z298⟩,⟨Z1099,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1099,Z1099⟩,⟨Z1963,Z5618,Z1963,Z1963⟩,⟨(R Z2755 u56 56),(R Z6416 u35 35),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z509,(R (R Z4186 u63 63) u127 127),Z7372,Z509⟩,⟨Z1344,(R (R (R Z5087 u20 20) u63 63) u127 127),Z1344,Z1344⟩,⟨(R Z2210 u35 35),(R Z5772 u100 100),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3051 u127 127),Z6564,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z600,(R (R Z4368 u63 63) u127 127),Z7493,Z600⟩,⟨(R u29 Z1481 29),Z5263,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2315 109),Z6038,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7053 u80 80),(R u65 Z115 65)⟩,⟨Z933,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7734 u35 35),Z933⟩,⟨Z1756,(R (R Z5498 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4064,Z7250,(R u72 Z380 72)⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,Z5656,Z2035,Z2035⟩,⟨Z2787,(R Z6452 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z541,(R Z4222 u103 103),(R Z7409 u80 80),Z541⟩,⟨Z1374,(R Z5140 u103 103),Z1374,Z1374⟩,⟨Z2237,(R Z5818 u103 103),Z2237,Z2237⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6604,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4432 u100 100),(R Z7535 u35 35),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6086,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,Z6798,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z6854 u35 35),(R u65 Z19 65)⟩,⟨Z745,(R (R Z4512 u63 63) u127 127),Z7586,Z745⟩,⟨(R u93 Z1535 93),(R Z5366 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6144,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3719,(R Z7138 u35 35),(R u72 Z178 72)⟩,⟨Z988,(R (R Z4731 u63 63) u127 127),(R Z7772 u35 35),Z988⟩,⟨Z1837,(R (R Z5543 u100 100) u103 103),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z6323 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,Z4122,(R Z7296 u80 80),Z471⟩,⟨Z1203,(R Z5016 u100 100),Z1203,Z1203⟩,⟨Z2151,(R Z5711 u100 100),Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R Z6500 u35 35),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,(R Z4286 u20 20),(R Z7441 u80 80),Z565⟩,⟨(R u60 Z1417 60),(R Z5193 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2257,Z5966,Z2257,Z2257⟩,⟨(R u64 Z3280 64),Z6656,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z6935 u80 80),(R u1 Z36 1)⟩,⟨Z787,(R (R Z4551 u63 63) u127 127),(R Z7641 u88 88),Z787⟩,⟨(R u64 Z1621 64),(R Z5398 u20 20),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2482 u128 128),Z6194,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R Z7188 u80 80),(R Z270 u8 8)⟩,⟨(R Z1041 u88 88),(R Z4927 u100 100),Z7803,(R Z1041 u88 88)⟩,⟨Z1945,(R Z5598 u100 100),Z1945,Z1945⟩,⟨(R (R Z2651 u20 20) u56 56),Z6372,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z497,Z4156,(R Z7341 u88 88),Z497⟩,⟨Z1316,(R Z5063 u100 100),Z1316,Z1316⟩,⟨Z2179,Z5738,Z2179,Z2179⟩,⟨(R Z2995 u124 124),Z6542,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z582,(R Z4332 u100 100),(R Z7464 u80 80),Z582⟩,⟨Z1453,(R Z5237 u100 100),Z1453,Z1453⟩,⟨(R u45 Z2297 45),Z6004,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z6704,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7002 u35 35),(R u65 Z68 65)⟩,⟨(R Z905 u20 20),Z4596,(R Z7697 u35 35),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5454 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6242,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z320,Z3876,Z7212,Z320⟩,⟨Z1108,(R Z4956 u100 100),Z1108,Z1108⟩,⟨Z1971,Z5632,Z1971,Z1971⟩,⟨(R u120 Z2762 120),Z6424,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z513,(R Z4192 u20 20),Z7381,Z513⟩,⟨Z1349,Z5113,Z1349,Z1349⟩,⟨(R Z2214 u35 35),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3056 60),(R Z6576 u35 35),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,Z4385,(R Z7509 u88 88),Z607⟩,⟨(R u93 Z1486 93),(R Z5271 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6050,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z6774,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R Z7071 u80 80),(R u65 Z125 65)⟩,⟨(R Z958 u20 20),Z4656,(R Z7738 u35 35),(R Z958 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5511 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z6284,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4072,(R Z7258 u35 35),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1146,Z4986,Z1146,Z1146⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5667 u100 100),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2820 120),(R (R Z6460 u35 35) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z545,Z4236,(R Z7419 u80 80),Z545⟩,⟨Z1382,(R (R Z5147 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2241,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6614,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z682,Z4446,Z7540,Z682⟩,⟨(R u29 Z1502 29),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6102,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,Z6813,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z6859,(R u65 Z23 65)⟩,⟨Z750,Z4519,(R Z7598 u35 35),Z750⟩,⟨(R u29 Z1555 29),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z6154,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z191 u100 100),Z3733,(R Z7143 u35 35),(R Z191 u100 100)⟩,⟨Z1023,Z4907,(R Z7777 u35 35),Z1023⟩,⟨(R Z1842 u35 35),(R (R Z5558 u63 63) u127 127),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u49 Z2590 49),(R Z6331 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z476,Z4130,(R Z7300 u80 80),Z476⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z5035 u63 63) u103 103) u127 127),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2159,(R Z5717 u103 103),Z2159,Z2159⟩,⟨(R u60 Z2958 60),Z6512,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z569,(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z7446 u80 80),Z569⟩,⟨(R u60 Z1426 60),(R (R Z5198 u20 20) u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z5978,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,Z6668,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z6941 u80 80),(R u1 Z40 1)⟩,⟨Z796,(R (R Z4560 u100 100) u103 103),(R (R Z7653 u35 35) u88 88),Z796⟩,⟨(R u64 Z1626 64),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6203,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z284 72),Z3813,(R Z7192 u80 80),(R u72 Z284 72)⟩,⟨(R u93 Z1076 93),Z4932,Z7820,(R u93 Z1076 93)⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z4163,Z7357,Z501⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2183,(R (R Z5752 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u60 Z3009 60),Z6548,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z588,(R Z4340 u103 103),(R Z7469 u80 80),Z588⟩,⟨(R Z1463 u124 124),(R Z5248 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2301 45),Z6012,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z6748,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3633,(R Z7007 u35 35),Z87⟩,⟨Z921,Z4615,(R Z7701 u35 35),Z921⟩,⟨Z1712,(R Z5468 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6252,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3881,(R Z7232 u88 88),(R u72 Z328 72)⟩,⟨Z1117,(R (R Z4965 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨(R u120 Z2772 120),Z6434,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z531,Z4202,Z7395,Z531⟩,⟨Z1356,Z5118,Z1356,Z1356⟩,⟨Z2223,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2223,Z2223⟩,⟨(R u60 Z3060 60),(R Z6584 u35 35),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4417 u63 63) u127 127),Z7523,(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R Z6782 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R Z7083 u88 88),(R u65 Z129 65)⟩,⟨Z967,(R (R Z4671 u63 63) u127 127),Z7743,Z967⟩,⟨(R (R Z1813 u100 100) u103 103),Z5521,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),(R Z6298 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4084 u100 100),Z7265,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1155,(R Z4994 u103 103),Z1155,Z1155⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z5679 u63 63) u127 127),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2872 120),(R Z6468 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z550,(R (R Z4251 u63 63) u127 127),(R (R (R Z7425 u35 35) u80 80) u88 88),Z550⟩,⟨Z1395,(R Z5155 u100 100),Z1395,Z1395⟩,⟨(R u60 Z2245 60),Z5845,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6622,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z694,Z4463,Z7544,Z694⟩,⟨(R u29 Z1507 29),(R Z5335 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6114,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3470,(R Z6830 u35 35),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z6876,(R u65 Z27 65)⟩,⟨(R Z773 u80 80),Z4527,Z7613,(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6170,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z7165,(R u65 Z226 65)⟩,⟨Z1030,Z4912,(R Z7782 u35 35),Z1030⟩,⟨(R u109 Z1905 109),(R (R Z5571 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6344 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z484,Z4140,(R Z7311 u35 35),Z484⟩,⟨(R u93 Z1281 93),Z5042,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,(R Z5725 u103 103),Z2166,Z2166⟩,⟨Z2965,Z6524,Z2965,Z2965⟩⟩,⟨⟨Z573,Z4315,(R (R Z7453 u35 35) u80 80),Z573⟩,⟨Z1440,Z5213,Z1440,Z1440⟩,⟨Z2275,Z5988,Z2275,Z2275⟩,⟨Z3333,Z6681,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z6954,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4572 u100 100),(R (R Z7658 u35 35) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5421 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2493 49),Z6210,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3824,(R Z7196 u80 80),(R u72 Z288 72)⟩,⟨Z1091,(R Z4939 u20 20),Z7835,Z1091⟩,⟨Z1957,(R Z5610 u100 100),Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4171,(R Z7363 u35 35),Z505⟩,⟨Z1332,(R Z5074 u20 20),Z1332,Z1332⟩,⟨Z2187,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),Z6556,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4362,(R Z7481 u80 80),Z593⟩,⟨(R u29 Z1473 29),(R Z5258 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z6022,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7028,(R u1 Z91 1)⟩,⟨Z926,(R (R Z4620 u63 63) u127 127),Z7710,Z926⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6260 u35 35),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4054,Z7240,(R u72 Z334 72)⟩,⟨Z1131,(R Z4969 u100 100),Z1131,Z1131⟩,⟨Z2001,(R (R Z5646 u63 63) u127 127),Z2001,Z2001⟩,⟨(R u120 Z2776 120),Z6442,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z536,(R Z4215 u100 100),(R (R Z7402 u35 35) u80 80),Z536⟩,⟨Z1360,Z5136,Z1360,Z1360⟩,⟨Z2230,(R (R Z5806 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6592 u35 35),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4426,(R Z7531 u35 35),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6074,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z6788 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3707,Z7087,(R Z163 u8 8)⟩,⟨Z971,(R (R Z4692 u63 63) u127 127),Z7749,Z971⟩,⟨Z1829,Z5530,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z6307 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4098,Z7278,(R u1 Z420 1)⟩,⟨Z1167,(R Z5004 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6478 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z556,(R Z4258 u20 20),(R (R Z7430 u80 80) u88 88),Z556⟩,⟨Z1408,(R (R Z5164 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2249,(R (R Z5856 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3202,Z6634,Z3202,Z3202⟩⟩,⟨⟨(R Z719 u80 80),Z4470,Z7558,(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5345 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6128,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,Z6841,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z6850 u35 35),(R u1 Z5 1)⟩,⟨Z729,Z4507,(R Z7576 u88 88),Z729⟩,⟨(R u93 Z1532 93),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6138,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3715,Z7100,(R u72 Z172 72)⟩,⟨Z984,(R (R Z4707 u63 63) u127 127),(R Z7769 u35 35),Z984⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z6316 u35 35) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,(R (R Z4118 u63 63) u127 127),Z7290,Z455⟩,⟨(R Z1198 u88 88),(R (R Z5011 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5708 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6494,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,(R Z4272 u20 20),(R Z7436 u80 80),Z562⟩,⟨Z1413,(R (R Z5182 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u60 Z2254 60),Z5958,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3209,Z6647,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z6912,(R u65 Z32 65)⟩,⟨Z781,Z4547,(R Z7633 u88 88),Z781⟩,⟨(R u93 Z1591 93),(R (R Z5390 u20 20) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2457,(R Z6188 u88 88),Z2457,Z2457⟩⟩,⟨⟨Z267,Z3774,Z7181,Z267⟩,⟨(R Z1038 u88 88),Z4922,(R Z7794 u35 35),(R Z1038 u88 88)⟩,⟨Z1937,Z5589,Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R Z6366 u35 35),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,(R Z4151 u100 100),Z7321,Z492⟩,⟨(R u93 Z1299 93),Z5059,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,Z5733,Z2176,Z2176⟩,⟨Z2991,(R Z6536 u35 35),Z2991,Z2991⟩⟩,⟨⟨Z579,Z4327,(R (R Z7459 u35 35) u80 80),Z579⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R (R Z2292 u100 100) u124 124),Z5998,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3351,Z6692,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z6979 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4590 u103 103),Z7689,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6222,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3868,(R Z7206 u35 35),Z300⟩,⟨Z1101,Z4952,Z1101,Z1101⟩,⟨Z1966,(R (R Z5624 u63 63) u127 127),Z1966,Z1966⟩,⟨(R Z2756 u56 56),Z6418,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z510,(R (R Z4187 u63 63) u127 127),Z7374,Z510⟩,⟨Z1346,Z5093,Z1346,Z1346⟩,⟨(R Z2211 u35 35),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6570 u35 35),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z601,Z4378,Z7498,Z601⟩,⟨(R u29 Z1483 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R Z6042 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R Z6767 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,Z7054,(R u65 Z116 65)⟩,⟨Z934,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7735 u35 35),Z934⟩,⟨(R Z1759 u100 100),(R (R Z5502 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2524 49),Z6274,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z383 72),Z4066,Z7252,(R u72 Z383 72)⟩,⟨(R Z1143 u88 88),(R Z4981 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z5658,Z2041,Z2041⟩,⟨(R Z2810 u56 56),(R Z6454 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z542,Z4227,(R (R Z7411 u80 80) u88 88),Z542⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨Z2238,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2238,Z2238⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6606,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R Z7536 u35 35),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5313 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6090,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,Z6801,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6856,(R u65 Z20 65)⟩,⟨Z746,(R Z4514 u100 100),(R Z7588 u35 35),Z746⟩,⟨(R u93 Z1536 93),(R Z5367 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3721,(R Z7139 u35 35),(R u72 Z179 72)⟩,⟨Z1017,(R (R Z4732 u63 63) u127 127),(R Z7773 u35 35),Z1017⟩,⟨Z1838,(R Z5544 u100 100),Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R Z6326 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,Z4124,(R Z7297 u80 80),Z472⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5019 u100 100),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2156,(R Z5712 u100 100),Z2156,Z2156⟩,⟨Z2942,Z6502,Z2942,Z2942⟩⟩,⟨⟨Z566,(R Z4290 u20 20),(R Z7442 u80 80),Z566⟩,⟨(R u60 Z1420 60),(R Z5194 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2258 60),Z5968,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6658,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,(R Z6936 u80 80),(R u1 Z37 1)⟩,⟨Z789,(R (R Z4552 u63 63) u127 127),(R (R Z7643 u35 35) u88 88),Z789⟩,⟨Z1623,(R Z5401 u20 20),Z1623,Z1623⟩,⟨(R Z2483 u80 80),(R Z6198 u35 35),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z275 72),Z3799,(R Z7189 u80 80),(R u72 Z275 72)⟩,⟨(R u29 Z1044 29),Z4928,Z7809,(R u29 Z1044 29)⟩,⟨Z1946,Z5599,Z1946,Z1946⟩,⟨(R u120 Z2661 120),Z6374,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z498,(R Z4158 u103 103),(R Z7344 u35 35),Z498⟩,⟨Z1321,Z5064,Z1321,Z1321⟩,⟨Z2180,Z5741,Z2180,Z2180⟩,⟨(R Z2996 u124 124),Z6543,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z583,Z4334,(R Z7465 u80 80),Z583⟩,⟨Z1456,Z5240,Z1456,Z1456⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7003 u35 35),(R u65 Z69 65)⟩,⟨(R Z906 u20 20),Z4602,(R Z7698 u35 35),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6246 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3877,Z7224,(R Z321 u8 8)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨(R u120 Z2764 120),Z6426,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z518,Z4194,Z7383,Z518⟩,⟨Z1353,(R (R Z5114 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2217,(R Z5781 u100 100),Z2217,Z2217⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6578 u35 35),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z611,Z4387,(R Z7513 u35 35),Z611⟩,⟨(R u93 Z1487 93),(R Z5275 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z6054 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z6776,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7072 u80 80),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),Z4666,(R Z7739 u35 35),(R Z959 u20 20)⟩,⟨Z1763,Z5512,Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4074,(R Z7259 u35 35),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1147 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6462 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z546,Z4246,(R Z7421 u80 80),Z546⟩,⟨Z1383,(R Z5148 u100 100),Z1383,Z1383⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6616,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z684,Z4450,Z7541,Z684⟩,⟨(R u29 Z1503 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z6106,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,(R (R Z6820 u35 35) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z6863,(R u65 Z24 65)⟩,⟨Z767,Z4520,(R Z7599 u35 35),Z767⟩,⟨(R u29 Z1556 29),(R (R Z5373 u20 20) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,Z7152,(R u1 Z195 1)⟩,⟨Z1024,Z4909,(R Z7778 u35 35),Z1024⟩,⟨Z1871,(R Z5564 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R Z6334 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z4132,(R Z7302 u80 80),Z478⟩,⟨Z1254,Z5036,Z1254,Z1254⟩,⟨Z2160,Z5718,Z2160,Z2160⟩,⟨(R u60 Z2959 60),Z6514,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z570,(R (R (R Z4312 u20 20) u63 63) u127 127),(R Z7448 u80 80),Z570⟩,⟨(R u60 Z1429 60),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),Z5980,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,Z6674,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z6944 u80 80),(R u1 Z41 1)⟩,⟨(R Z802 u8 8),(R Z4564 u100 100),(R (R Z7654 u35 35) u88 88),(R Z802 u8 8)⟩,⟨Z1627,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1627,Z1627⟩,⟨(R (R Z2487 u80 80) u128 128),Z6204,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z285 72),Z3816,(R (R Z7193 u35 35) u80 80),(R u72 Z285 72)⟩,⟨(R u93 Z1077 93),(R (R Z4936 u63 63) u127 127),Z7821,(R u93 Z1077 93)⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6390,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4164,Z7359,Z502⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨Z2184,(R Z5754 u100 100),Z2184,Z2184⟩,⟨Z3041,Z6550,Z3041,Z3041⟩⟩,⟨⟨Z589,Z4343,(R Z7472 u80 80),Z589⟩,⟨(R Z1464 u124 124),Z5253,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,(R Z6749 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7017,Z88⟩,⟨Z923,Z4616,(R Z7702 u35 35),Z923⟩,⟨Z1723,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6254,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3902,(R Z7233 u88 88),(R u72 Z329 72)⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨Z1976,Z5641,Z1976,Z1976⟩,⟨(R u120 Z2773 120),Z6436,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z532,Z4210,(R (R Z7399 u80 80) u88 88),Z532⟩,⟨Z1357,Z5120,Z1357,Z1357⟩,⟨Z2224,Z5800,Z2224,Z2224⟩,⟨(R u60 Z3061 60),(R Z6586 u35 35),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z615,(R (R Z4418 u63 63) u127 127),Z7524,Z615⟩,⟨(R u93 Z1491 93),(R Z5287 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6066 u35 35),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,(R (R Z6784 u35 35) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,Z7084,(R u65 Z130 65)⟩,⟨Z968,(R (R Z4672 u63 63) u127 127),Z7744,Z968⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5522 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),(R Z6300 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4087,Z7267,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1158,Z4997,Z1158,Z1158⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5682 u103 103),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2878 120),(R Z6470 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z551,(R (R Z4252 u63 63) u127 127),(R (R Z7426 u80 80) u88 88),Z551⟩,⟨Z1396,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1396,Z1396⟩,⟨Z2246,(R (R Z5846 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩,⟨⟨Z695,(R (R Z4466 u63 63) u127 127),Z7546,Z695⟩,⟨(R u29 Z1508 29),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3471,Z6832,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,Z6898,(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z4530,Z7614,(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7173 u80 80),(R u65 Z227 65)⟩,⟨Z1031,Z4916,(R Z7784 u35 35),Z1031⟩,⟨(R u109 Z1906 109),(R (R Z5576 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z4142,Z7312,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R Z5726 u103 103),Z2170,Z2170⟩,⟨Z2978,Z6527,Z2978,Z2978⟩⟩,⟨⟨Z574,Z4316,(R (R Z7454 u35 35) u80 80),Z574⟩,⟨Z1441,(R (R Z5221 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2281,Z5990,Z2281,Z2281⟩,⟨Z3335,Z6682,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,Z6956,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u100 100),(R Z7664 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5422,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2495 49),Z6212,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3830,(R Z7197 u80 80),(R u72 Z289 72)⟩,⟨Z1095,(R Z4941 u20 20),Z7840,Z1095⟩,⟨Z1960,(R Z5612 u100 100),Z1960,Z1960⟩,⟨Z2731,Z6410,Z2731,Z2731⟩⟩,⟨⟨Z506,Z4172,(R Z7364 u35 35),Z506⟩,⟨Z1333,(R Z5075 u20 20),Z1333,Z1333⟩,⟨Z2188,(R (R Z5763 u100 100) u103 103),Z2188,Z2188⟩,⟨(R (R Z3048 u124 124) u127 127),Z6558,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4363,(R Z7484 u80 80),Z594⟩,⟨(R u29 Z1476 29),Z5259,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6024,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,Z7029,(R u1 Z99 1)⟩,⟨Z930,(R Z4624 u103 103),Z7716,Z930⟩,⟨Z1736,(R (R Z5480 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6262,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z4056,Z7241,Z340⟩,⟨Z1139,(R Z4971 u103 103),Z1139,Z1139⟩,⟨Z2030,(R (R Z5652 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2778,Z6444,Z2778,Z2778⟩⟩,⟨⟨Z537,(R Z4216 u100 100),(R Z7403 u80 80),Z537⟩,⟨Z1368,(R (R Z5137 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2232,(R (R Z5810 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3066 60),(R Z6594 u35 35),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4427,(R Z7532 u35 35),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5298,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3454,(R Z6790 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3708,Z7088,(R (R Z164 u8 8) u20 20)⟩,⟨Z972,Z4702,Z7751,Z972⟩,⟨Z1830,(R (R Z5531 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z6310 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4102,Z7280,(R u65 Z434 65)⟩,⟨Z1193,Z5005,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5693,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6482 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z557,(R Z4260 u20 20),(R (R Z7431 u80 80) u88 88),Z557⟩,⟨Z1409,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1409,Z1409⟩,⟨(R u60 Z2250 60),(R (R Z5862 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3205 u128 128),Z6636,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4476 u100 100),Z7559,(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5350 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6130,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,Z6842,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z6851 u35 35),(R u1 Z12 1)⟩,⟨Z741,(R (R Z4510 u63 63) u127 127),(R Z7579 u35 35),Z741⟩,⟨(R u93 Z1533 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6140,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z173 72),Z3716,(R Z7111 u88 88),(R u72 Z173 72)⟩,⟨Z985,(R (R Z4708 u63 63) u127 127),(R Z7770 u35 35),Z985⟩,⟨Z1835,(R (R Z5541 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R Z6318 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,(R (R Z4119 u63 63) u127 127),(R Z7294 u80 80),Z459⟩,⟨(R Z1199 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R (R Z5709 u100 100) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6496,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,(R Z4278 u20 20),(R Z7437 u80 80),Z563⟩,⟨Z1414,(R (R Z5186 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2255,Z5960,Z2255,Z2255⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6648,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z6932 u80 80),(R u65 Z34 65)⟩,⟨Z783,Z4548,(R (R Z7634 u35 35) u88 88),Z783⟩,⟨(R u93 Z1593 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,Z6190,Z2466,Z2466⟩⟩,⟨⟨(R Z268 u8 8),Z3793,Z7183,(R Z268 u8 8)⟩,⟨Z1039,Z4923,Z7797,Z1039⟩,⟨Z1940,Z5593,Z1940,Z1940⟩,⟨(R u113 Z2617 113),(R Z6368 u35 35),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,(R Z4152 u100 100),(R Z7332 u88 88),Z495⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨(R Z2993 u124 124),Z6538,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z580,Z4328,(R Z7461 u80 80),Z580⟩,⟨Z1450,(R (R Z5234 u63 63) u127 127),Z1450,Z1450⟩,⟨(R (R Z2293 u100 100) u124 124),Z6000,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z6983 u35 35),(R u65 Z66 65)⟩,⟨Z883,(R Z4592 u103 103),Z7694,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6235 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3873,Z7207,Z314⟩,⟨Z1106,Z4954,Z1106,Z1106⟩,⟨Z1968,(R Z5630 u103 103),Z1968,Z1968⟩,⟨(R Z2757 u56 56),Z6420,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z511,(R (R Z4188 u63 63) u127 127),Z7377,Z511⟩,⟨Z1347,(R (R Z5101 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2212,(R Z5774 u100 100),Z2212,Z2212⟩,⟨(R u60 Z3054 60),(R Z6572 u35 35),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4380,(R (R Z7503 u35 35) u88 88),Z605⟩,⟨(R u93 Z1484 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6043 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z6770 u35 35),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R Z7068 u80 80),(R u65 Z117 65)⟩,⟨Z936,Z4652,(R Z7736 u35 35),Z936⟩,⟨(R Z1760 u100 100),(R (R Z5508 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2525 49),Z6278,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4068,Z7254,(R u72 Z386 72)⟩,⟨(R Z1144 u88 88),Z4982,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5662 u63 63) u127 127),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z6456 u88 88),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z543,Z4234,(R Z7415 u80 80),Z543⟩,⟨Z1377,Z5142,Z1377,Z1377⟩,⟨Z2239,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2239,Z2239⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6608,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4436,(R Z7537 u35 35),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5316 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6092,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,Z6803,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z6857,(R u65 Z21 65)⟩,⟨Z747,(R Z4516 u100 100),Z7592,Z747⟩,⟨Z1553,(R Z5368 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6148,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z181,Z3722,(R Z7140 u35 35),Z181⟩,⟨Z1018,Z4904,(R Z7774 u35 35),Z1018⟩,⟨(R Z1839 u35 35),(R Z5546 u100 100),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2579 49),(R Z6328 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z474,(R Z4126 u20 20),(R (R Z7298 u35 35) u80 80),Z474⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z5020 u63 63) u100 100) u127 127),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2157,(R Z5715 u100 100),Z2157,Z2157⟩,⟨Z2946,Z6504,Z2946,Z2946⟩⟩,⟨⟨Z567,(R Z4294 u20 20),(R (R Z7444 u35 35) u80 80),Z567⟩,⟨(R u60 Z1423 60),(R Z5195 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2259 60),(R Z5970 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3317,Z6660,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z6938 u80 80),(R u1 Z38 1)⟩,⟨Z790,(R Z4556 u100 100),(R Z7650 u88 88),Z790⟩,⟨(R u64 Z1624 64),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6200 u35 35),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),Z3800,(R (R Z7190 u80 80) u88 88),(R u72 Z276 72)⟩,⟨(R u29 Z1057 29),(R Z4929 u103 103),Z7810,(R u29 Z1057 29)⟩,⟨Z1947,(R Z5600 u103 103),Z1947,Z1947⟩,⟨(R u120 Z2667 120),Z6378,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z499,(R Z4159 u103 103),Z7351,Z499⟩,⟨Z1322,(R Z5065 u103 103),Z1322,Z1322⟩,⟨Z2181,(R (R Z5742 u63 63) u127 127),Z2181,Z2181⟩,⟨(R Z2998 u124 124),Z6544,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z584,Z4336,(R Z7466 u80 80),Z584⟩,⟨(R Z1461 u124 124),Z5245,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2299 45),Z6008,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z6726,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7004 u35 35),(R u65 Z70 65)⟩,⟨(R Z907 u20 20),Z4603,(R Z7699 u35 35),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5463 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6247 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3878,(R Z7227 u88 88),(R Z323 u8 8)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨Z2769,Z6428,Z2769,Z2769⟩⟩,⟨⟨Z519,Z4195,Z7385,Z519⟩,⟨Z1354,Z5116,Z1354,Z1354⟩,⟨Z2220,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2220,Z2220⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6580 u35 35),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4388,Z7514,(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z6055 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,(R Z6779 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7075 u80 80),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),Z4667,Z7741,(R Z960 u20 20)⟩,⟨Z1811,Z5519,Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R Z6294 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4078,(R Z7262 u35 35),(R (R u72 Z402 72) u88 88)⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨(R u120 Z2070 120),Z5673,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),(R Z6464 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z547,Z4247,(R (R Z7423 u80 80) u88 88),Z547⟩,⟨Z1390,(R Z5150 u100 100),Z1390,Z1390⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6618,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z692,Z4451,Z7542,Z692⟩,⟨(R u29 Z1505 29),(R Z5331 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6108,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,(R Z6826 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z6869,(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R Z4524 u103 103),(R Z7603 u35 35),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6162,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z218,Z3737,Z7153,Z218⟩,⟨Z1025,Z4910,(R Z7779 u35 35),Z1025⟩,⟨(R u45 Z1873 45),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),(R Z6335 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z481,Z4136,(R Z7305 u80 80),Z481⟩,⟨(R u29 Z1255 29),Z5037,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z5719,Z2162,Z2162⟩,⟨(R u60 Z2961 60),Z6518,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z571,Z4313,(R Z7450 u80 80),Z571⟩,⟨(R u60 Z1432 60),Z5208,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2269,(R Z5982 u88 88),Z2269,Z2269⟩,⟨Z3327,Z6678,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z6950 u35 35),(R u1 Z42 1)⟩,⟨(R Z803 u8 8),(R Z4570 u100 100),(R (R Z7655 u35 35) u88 88),(R Z803 u8 8)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5417 u20 20) u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6206,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3818,(R Z7194 u80 80),(R u72 Z286 72)⟩,⟨(R u93 Z1082 93),(R Z4937 u20 20),Z7825,(R u93 Z1082 93)⟩,⟨Z1951,(R (R Z5607 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6394,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4166,Z7360,Z503⟩,⟨Z1329,(R (R Z5072 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2185,(R Z5756 u100 100),Z2185,Z2185⟩,⟨Z3045,Z6552,Z3045,Z3045⟩⟩,⟨⟨Z590,Z4350,(R Z7476 u80 80),Z590⟩,⟨(R Z1465 u124 124),Z5256,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2303 45),Z6016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,Z6753,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,Z7022,(R u1 Z89 1)⟩,⟨Z924,(R (R Z4618 u63 63) u127 127),(R Z7703 u35 35),Z924⟩,⟨Z1725,Z5474,Z1725,Z1725⟩,⟨(R u113 Z2516 113),Z6255,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4050,(R Z7235 u88 88),(R u72 Z331 72)⟩,⟨Z1120,Z4967,Z1120,Z1120⟩,⟨Z1987,(R (R Z5642 u63 63) u127 127),Z1987,Z1987⟩,⟨(R u120 Z2774 120),Z6438,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z533,Z4211,(R Z7400 u80 80),Z533⟩,⟨Z1358,Z5125,Z1358,Z1358⟩,⟨Z2225,(R (R Z5801 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6588 u35 35),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4419 u63 63) u127 127),Z7525,(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z6068 u35 35),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R Z6785 u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z7085,Z141⟩,⟨Z969,Z4676,Z7745,Z969⟩,⟨(R Z1815 u100 100),(R Z5524 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z4088,Z7269,Z406⟩,⟨Z1160,(R (R Z5001 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u45 Z2084 45),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6472 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z554,(R Z4254 u20 20),(R (R Z7427 u80 80) u88 88),Z554⟩,⟨Z1406,(R Z5157 u103 103),Z1406,Z1406⟩,⟨Z2247,(R (R Z5852 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u64 Z3169 64),Z6630,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z696,(R (R Z4467 u63 63) u127 127),Z7552,Z696⟩,⟨(R u29 Z1509 29),(R Z5341 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3472,(R Z6839 u35 35),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R Z6902 u80 80),(R u65 Z29 65)⟩,⟨Z776,Z4534,Z7616,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5380 u20 20) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2453,Z6182,Z2453,Z2453⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z7178,(R u65 Z233 65)⟩,⟨Z1035,Z4919,(R Z7785 u35 35),Z1035⟩,⟨(R Z1920 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6354 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z4146,Z7317,Z488⟩,⟨(R u93 Z1287 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R Z5727 u103 103),Z2171,Z2171⟩,⟨Z2979,Z6528,Z2979,Z2979⟩⟩,⟨⟨Z576,Z4318,(R (R Z7455 u35 35) u80 80),Z576⟩,⟨Z1442,Z5222,Z1442,Z1442⟩,⟨(R (R Z2289 u100 100) u124 124),Z5992,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3337,Z6683,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z6960,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z7669 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5433 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),Z6214,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z291,Z3854,(R Z7198 u80 80),Z291⟩,⟨Z1096,(R (R Z4942 u20 20) u100 100),Z7844,Z1096⟩,⟨Z1961,(R Z5615 u100 100),Z1961,Z1961⟩,⟨Z2734,Z6412,Z2734,Z2734⟩⟩,⟨⟨Z507,Z4182,(R Z7365 u35 35),Z507⟩,⟨Z1335,(R Z5077 u20 20),Z1335,Z1335⟩,⟨Z2189,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2189,Z2189⟩,⟨(R Z3049 u124 124),Z6560,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z595,(R (R Z4366 u63 63) u127 127),(R Z7486 u80 80),Z595⟩,⟨(R u29 Z1477 29),(R Z5260 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6030,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3388,Z6761,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7038 u80 80),(R u1 Z100 1)⟩,⟨Z931,(R Z4631 u103 103),Z7725,Z931⟩,⟨Z1737,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z6264,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,(R Z4058 u20 20),Z7245,Z343⟩,⟨Z1140,(R (R Z4978 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2031,(R Z5653 u100 100),Z2031,Z2031⟩,⟨Z2780,(R Z6450 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z538,Z4219,(R Z7406 u80 80),Z538⟩,⟨Z1369,(R Z5138 u100 100),Z1369,Z1369⟩,⟨Z2235,(R (R Z5816 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u60 Z3067 60),(R Z6596 u35 35),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4428,(R Z7533 u35 35),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6080,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R Z6791 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3710,Z7089,(R Z165 u20 20)⟩,⟨Z979,Z4703,Z7752,Z979⟩,⟨Z1831,(R Z5532 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R Z6311 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4103,Z7281,(R u65 Z440 65)⟩,⟨(R Z1195 u88 88),Z5006,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6484 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z559,(R Z4262 u20 20),(R (R Z7432 u80 80) u88 88),Z559⟩,⟨Z1410,Z5173,Z1410,Z1410⟩,⟨Z2251,(R (R Z5868 u63 63) u127 127),Z2251,Z2251⟩,⟨(R Z3206 u128 128),Z6638,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4487,Z7561,(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6131,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,Z6843,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34922 ok34922)
