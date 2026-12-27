import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 7822338307344378200092) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 1594336947366314084) (lf 8781289767206029213708) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42333143965709) (lf 3408215) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458762415) (lf 105564793733166) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 1130533258372415502) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 9076861034940148318264) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 85771570872336) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460757) (lf 112161729380396) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229187940496) (lf 1153011674963247140) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023543)) (node (node (lf 12416376981) (lf 112159850332176) (lf 12416376981) (lf 12416376981)) (node (lf 2056347) (lf 7527136373262611120182) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130531062973005892) (lf 1827027) (lf 1827027)) (lf 9445881521099733975230))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404100) (lf 698139315498287116) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564549) (lf 8707655914397899292686) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622097) (lf 123158187999296) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827885064449117683724) (lf 1130512368053829652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 9076734941847163109446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7822239238048180518958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 1071947981182058534) (lf 7852433477) (lf 7852433477)) (lf 9372058511608756486326)) (node (node (lf 6241361933) (lf 7822131141761518780444) (lf 6241361933) (lf 6241361933)) (node (lf 16980123837) (lf 9371900852629469298742) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1130533262130511942) (lf 8389369941) (lf 8389369941)) (lf 141304224555201))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 9297969747952281223198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 936833944040112140) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 7674638258362913259556) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154239499) (lf 3252619) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 882790749182656534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654017630382)) (node (node (lf 14295474325) (lf 9371720687753653223440) (lf 14295474325) (lf 14295474325)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 7986667591) (lf 1044931880975925296) (lf 7986667591) (lf 7986667591)) (lf 140753864818872)) (node (node (lf 999886538786652302) (lf 9297933718055750565916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8265096213702441074752) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1107999867945271376) (lf 1826911) (lf 1826911)) (lf 3211529))) (node (node (node (lf 145140366753796) (lf 3162439) (lf 145140366753796) (lf 145140366753796)) (node (lf 8707709976289488437388) (lf 9371900839435329765406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 860233) (lf 747682759824424974) (lf 860233) (lf 860233)) (node (lf 16577781959) (lf 7674737338654227218470) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 7822239236948668891180) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879004368910) (lf 828752501791981604) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 13724936101522781798484)) (node (node (lf 84023517546408279781031942) (lf 9371756716550672252944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 352283) (lf 9298023803242437673012) (lf 352283) (lf 352283)) (node (lf 1108007568553853078) (lf 936849887965347896) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719085)) (node (node (lf 1297089473536049168) (lf 7527091322972686172188) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 4362575921) (lf 138551887888456) (lf 4362575921) (lf 4362575921)) (node (lf 1843297) (lf 1099008061853302892) (lf 1843297) (lf 1843297)) (lf 3391773)))) (node (node (node (node (lf 1161938600137375748) (lf 3227943) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109417990) (lf 116558702215196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940561512800755716) (lf 139652339056726) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925351) (lf 7674638245168773726220) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 1425454) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 1130538755930636302) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 8707755023276515573828) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358941237388) (lf 6641539514444890226704) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 9371900847131911159852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1130504672680280102) (lf 16309199059) (lf 16309199059)) (lf 13798700558169410289718)) (node (node (lf 12349259924) (lf 116557896908816) (lf 12349259924) (lf 12349259924)) (node (lf 4362575917) (lf 9298023804341949300790) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130534361507938372) (lf 1728715) (lf 1728715)) (lf 70927023841377))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 6641602572536254922782) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858438) (lf 738675560435449868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443580645) (lf 8781713106670514438158) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3260777) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430800) (lf 112163608428616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724082829) (lf 1130531059751780372) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 9076861042636729712710) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801122323) (lf 116557896908816) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 7527136368864564609070) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 1107976778201088038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249001705)) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 138550679928886) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1130537660177088582) (lf 8389369885) (lf 8389369885)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3522875) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 7527136360068471586846) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 1062934733606715404) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 9445615761434799013924) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387275) (lf 3449251) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308936883) (lf 2080894) (lf 16308936883) (lf 16308936883)) (node (lf 6376005703) (lf 936833944711200790) (lf 6376005703) (lf 6376005703)) (lf 111830139851395719213236274)) (node (node (lf 99516339626117) (lf 7527055287578597376016) (lf 99516339626117) (lf 99516339626117)) (node (lf 171528109367348) (lf 123156980039726) (lf 171528109367348) (lf 171528109367348)) (node (lf 65426781003799) (lf 1071953478740197424) (lf 65426781003799) (lf 65426781003799)) (lf 1007731)) (node (node (lf 2080612369) (lf 7379481341585722294300) (lf 2080612369) (lf 2080612369)) (node (lf 12953575599) (lf 9371909865326282195008) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 1062977065811017832) (lf 778327) (lf 778327)) (lf 3326217))) (node (node (node (lf 2885804043) (lf 3342663) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 9298167906335885885470) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 828747553117241358) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8707691961886615994416) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 9297978762848117375020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 1130512369127571492) (lf 5436448785) (lf 5436448785)) (lf 16443662517)) (node (node (lf 10671546503) (lf 100065222246416) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 7822338320538517733428) (lf 1548459) (lf 1548459)) (node (lf 6510272585) (lf 1062950677531951160) (lf 6510272585) (lf 6510272585)) (lf 9445872513899808129212)) (node (node (lf 55528894341157) (lf 9371765730346996776988) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657575985) (lf 9298113888429124780108) (lf 8657575985) (lf 8657575985)) (node (lf 794705) (lf 1108015258960576620) (lf 794705) (lf 794705)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 126456052433063) (lf 9371909845535072895004) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713432342661) (lf 85221681618958) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 9076689873965052117004) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3473755) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 105565330604086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132727140421) (lf 1130494775867523092) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792233005) (lf 9445624786226239815748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 7822131135164449013776) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9298167914032467279916) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639890) (lf 1130512369261789222) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17114783975)) (node (node (lf 237595) (lf 123154966773776) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 7822338321638029361206) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1130538759554515012) (lf 1663131) (lf 1663131)) (lf 14167680482238421270592))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9371720695450234617886) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 792718755963994124) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 7674584207470803320854) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582794) (lf 3244397) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783057) (lf 1638472) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912724033677) (lf 1130534358286712852) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 9445804936808404729936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981059645083369476) (lf 139647641436176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 9298023799943902789678) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 828759098861748272) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248985273)) (node (node (lf 990895282651873420) (lf 138548935098396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1044949473161969744) (lf 15101304989) (lf 15101304989)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 9371810767442782191646) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8707800041680603316260) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089971177462849682) (lf 7895990184446622285868) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449747471) (lf 1071941933532561430) (lf 7449747471) (lf 7449747471)) (lf 16577880275)) (node (node (lf 30238650327059) (lf 9297942718657935556624) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1107982275759226928) (lf 118211661586583) (lf 118211661586583)) (lf 2056435)) (node (node (lf 6509813777) (lf 9297942725255005323292) (lf 6509813777) (lf 6509813777)) (node (lf 12819292319) (lf 138551351017536) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1099005862830047336) (lf 778271) (lf 778271)) (lf 3162383))) (node (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 9372080983420424912926) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557309112518) (lf 891797947900542990) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353597059760200) (lf 9445624775231123537968) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288473615) (lf 6346382602065745772560) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 1130531060825522212) (lf 53331750395921) (lf 53331750395921)) (lf 16980549845)) (node (node (lf 14429642887) (lf 7527136352371890192400) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 9298113875234985246772) (lf 1564843) (lf 1564843)) (node (lf 189122443116616) (lf 1130537659237564472) (lf 189122443116616) (lf 189122443116616)) (lf 115457138711704186634616894)) (node (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 123158993305676) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 1108016360619688046) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473695)))) (node (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 9372080982320913285148) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 129752774959212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 9003074034455920082956) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130504671472320532) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 9445777908613570691140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 9371657637358869921808) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 9372080991117006307372) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933397) (lf 1130531060959739942) (lf 5704933397) (lf 5704933397)) (lf 16577781943)) (node (node (lf 1269907) (lf 139647641436176) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9298077847537477845046) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741)) (lf 17249067201))) (node (node (node (lf 882795696851353733) (lf 3211577) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 59926672416781) (lf 9371729702649489375262) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 882790748511567884) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 9445669796933746163734) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3178869) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318457409680) (lf 1671244) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886822541) (lf 747682760361295894) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663206) (lf 9076897092324469669996) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295408787) (lf 7084324422609508073488) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 112161863598126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 891809493645049904) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153056760913526968)) (node (node (lf 4228112399) (lf 7527046286976412385308) (lf 4228112399) (lf 4228112399)) (node (lf 8523358271) (lf 112163071557696) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1071971070926241872) (lf 16980353229) (lf 16980353229)) (lf 3482023))) (node (node (node (lf 891803995751956615) (lf 3227973) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8707709976289488486564) (lf 9298077834343338311710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 1153006726154289164) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 9445669804630327558180) (lf 15638257831) (lf 15638257831))) (node (node (lf 783705509597364358) (lf 3506557) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054918) (lf 747687708499165220) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 2007157)) (node (node (lf 10256632915856606773254) (lf 7822230214356251344912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515701) (lf 7822284277342989189172) (lf 1515701) (lf 1515701)) (node (lf 1108007568553951430) (lf 882806692436803640) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672658419772)) (node (node (lf 6510092317) (lf 7896017197248293535772) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 112163608428616) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1153059508886437992) (lf 15101321375) (lf 15101321375)) (lf 3162391))) (node (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 112161729380396) (lf 105015240155303) (lf 105015240155303)) (node (lf 876619) (lf 1044920335231418382) (lf 876619) (lf 876619)) (node (lf 15638241481) (lf 8707746009480191049784) (lf 15638241481) (lf 15638241481))) (node (node (lf 401425) (lf 7379400270195359711248) (lf 401425) (lf 401425)) (node (lf 134702591025317) (lf 7527172396562072010796) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 1130534359360454692) (lf 123709085524113) (lf 123709085524113)) (lf 16443416757)) (node (node (lf 100615985488007) (lf 9298023783451228373008) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 9371954894725486215220) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (lf 140204310388959)) (node (node (lf 125355869642884) (lf 9371810766343270563868) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620231151800) (lf 139651667968076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 1153055653616320539) (lf 140752589652176) (lf 140752589652176)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 1324087980348203014) (lf 7896125283639350624284) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 8559955859918876213260) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3424599) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221903) (lf 109962840309806) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656552321162) (lf 1071941932995690510) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906726091) (lf 9445831945212029468728) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 9297861653864642740240) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322458773) (lf 9298077842039919706156) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1153059504323035172) (lf 1728595) (lf 1728595)) (lf 69826975260727)) (node (node (lf 12349259924) (lf 9298077826646756917264) (lf 12349259924) (lf 12349259924)) (node (lf 9224227824150015983770) (lf 7822284278442500816950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1062957274601717828) (lf 1827019) (lf 1827019)) (lf 9445881521099197104318))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964839556) (lf 1130484879725854732) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852564517) (lf 8781442890692871716878) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 1572928) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 936833944576983060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 9445669823322025230406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 1130534359494672422) (lf 5704818709) (lf 5704818709)) (lf 17249001717)) (node (node (lf 33537050976269) (lf 8264852999531353325596) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 117659958689846) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1071965573368102982) (lf 6241820701) (lf 6241820701)) (lf 17248821441))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9371756724247253647390) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 1130517865075179532) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 9445525689442251440164) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 3277175) (lf 3154370575) (lf 3154370575)) (node (lf 3691421747) (lf 1753174) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144045712696983726)) (node (node (lf 12147925125) (lf 6641611572038928285712) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839052823) (lf 1130531061630828592) (lf 5839052823) (lf 5839052823)) (lf 2056315)) (node (node (lf 999903581552459926) (lf 9371720694350722990108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 116561118134336) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 1130538760359821392) (lf 6510338135) (lf 6510338135)) (lf 3227913))) (node (node (node (lf 145140366835718) (lf 3211591) (lf 145140366835718) (lf 145140366835718)) (node (lf 1433647) (lf 117658348077086) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 1130494775464869902) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 8560181054193896308774) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 7896026213243641315372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 10671546515) (lf 7084369458605781860368) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 9371810779537410097204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 1130517868027969592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131228)) (node (node (lf 1297089473536032784) (lf 7896026204447548293148) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 4362543153) (lf 139651399532616) (lf 4362543153) (lf 4362543153)) (node (lf 6510338129) (lf 1130537662727225452) (lf 6510338129) (lf 6510338129)) (lf 3440925)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910847266820) (lf 9372081014206750490710) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990887) (lf 9445525676248111906828) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 738675560972320788) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 8781541999571487998020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256140) (lf 6715326490739862650896) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 882796796832153638) (lf 14295916691) (lf 14295916691)) (lf 17114783987)) (node (node (lf 1507478) (lf 9298113855443775946768) (lf 1507478) (lf 1507478)) (node (lf 4362575901) (lf 9371810780636921724982) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1098986071620747332) (lf 2056403) (lf 2056403)) (lf 70927023841345))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 7084324430306089467934) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 1130493675819008012) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369129474381414416) (lf 116561655005256) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130305886871749) (lf 1062934734143586324) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 9076870049835984470086) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (lf 17249001657)) (node (node (lf 846763051944411276) (lf 105563585773596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 139650191573046) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1107994370387132486) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511141) (lf 7822284265248361283614) (lf 103915728511141) (lf 103915728511141)) (node (lf 598087) (lf 1130533258238197772) (lf 598087) (lf 598087)) (node (lf 7449927719) (lf 7674737337554715590692) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 1044920335768289302) (lf 7449747527) (lf 7449747527)) (lf 16577896691)) (node (node (lf 117110136348821) (lf 7822203192758487072784) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 138550143057966) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1130534360165761072) (lf 65426780905495) (lf 65426780905495)) (lf 1007723)) (node (node (lf 4362330141) (lf 7527055294175667142684) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 1130533264412213352) (lf 8523604055) (lf 8523604055)) (lf 3490059))) (node (node (node (lf 80396297311661228071944203) (lf 3375437) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060967) (lf 9371954882630858309662) (lf 61026184060967) (lf 61026184060967)) (node (lf 114362699792580) (lf 1130504671069667342) (lf 114362699792580) (lf 114362699792580)) (node (lf 1621353597059760200) (lf 9445561724836340236336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 139279) (lf 3342721) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 936838892849070116) (lf 5436416017) (lf 5436416017)) (lf 139104664576213)) (node (node (lf 12282224791) (lf 9297978747454954586128) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 8265060178308352278580) (lf 1548443) (lf 1548443)) (node (lf 6510256201) (lf 1130533261190987832) (lf 6510256201) (lf 6510256201)) (lf 9335178535360133824700)) (node (node (lf 1315079681447600132) (lf 7379562406379015110684) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 96718788228421268288241712) (lf 9371900864724097204300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1056865) (lf 1130538762238869612) (lf 1056865) (lf 1056865)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 126455515504774) (lf 123155772080156) (lf 126455515504774) (lf 126455515504774)) (node (lf 125908377215173) (lf 138000520839195) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3490139) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 109963377180726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 792718756500865044) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590572) (lf 8560226106682844512324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1543675923) (lf 8264852992934283558928) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 9371954890327439704108) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 253979) (lf 9298167898639304491024) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 7896125297933001785398) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1153029267149291588) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249067261))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 7084333437505344225310) (lf 59926403964965) (lf 59926403964965)) (node (lf 126458200129735) (lf 1130500272888872972) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 8707655918795945803798) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 138551887888456) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301325) (lf 1107970730417373204) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 9076861061328427384936) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645553156100) (lf 6420241635954756255760) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 1130504673351368752) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443580601)) (node (node (lf 8117414155484147122316) (lf 6641602571436743295004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1130531063778312272) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 109961766567966) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 1130537656284774412) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 8781587017975575740452) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 7449698375) (lf 1098963531296833558) (lf 7449698375) (lf 7449698375)) (lf 16577880243)) (node (node (lf 47832446984211) (lf 9371729694952907980816) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515703) (lf 100067638165556) (lf 1515703) (lf 1515703)) (node (lf 135804653068487) (lf 1130538758212337712) (lf 135804653068487) (lf 135804653068487)) (lf 2056427)) (node (node (lf 6510092319) (lf 9371729701549977747484) (lf 6510092319) (lf 6510092319)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130537662458789992) (lf 8523603999) (lf 8523603999)) (lf 3424531))) (node (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557309112516) (lf 1130512367651176462) (lf 127557309112516) (lf 127557309112516)) (node (lf 197919140266056) (lf 9445777897618454413360) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 139277) (lf 6420169578360718196752) (lf 139277) (lf 139277)) (node (lf 134702322573477) (lf 105564659515436) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1062939682415673380) (lf 123709085556937) (lf 123709085556937)) (lf 16980549813)) (node (node (lf 14429905047) (lf 7822284257551779889168) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1153022670079524920) (lf 761931) (lf 761931)) (lf 115457138711704186097745982)) (node (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 9298167931624653324364) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958095056) (lf 1130538762373087342) (lf 123709958095056) (lf 123709958095056)) (lf 3490079)))) (node (node (node (node (lf 106501) (lf 3408175) (lf 106501) (lf 106501)) (node (lf 3020251147) (lf 94568603549726) (lf 3020251147) (lf 3020251147)) (node (lf 1026937276964864197) (lf 138004682096667) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852630117) (lf 9076861010750892507148) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9076861041537218084932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 7084360467899201519662) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 1062940778772611099) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871)) (node (node (lf 1269899) (lf 9372080975723843518480) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 7896161326730020814902) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1044943975603830854) (lf 8389402717) (lf 8389402717)) (lf 141304358772929))) (node (node (node (lf 1105927) (lf 3277113) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 7084360459103108497438) (lf 33538124849165) (lf 33538124849165)) (node (lf 126458200121478) (lf 1130511268005314572) (lf 126458200121478) (lf 126458200121478)) (node (lf 9003074085041038983332) (lf 8707908120375079010326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080514063) (lf 3195253) (lf 2080514063) (lf 2080514063)) (node (lf 864788446912544912) (lf 117661971955796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132676) (lf 792718756635082774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 9445840980998586548332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670547) (lf 7822194185559232315408) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 9298077843139431333934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1130512369932877872) (lf 1761367) (lf 1761367)) (lf 140753999134904)) (node (node (lf 86441664369572064459407374) (lf 7822194192156302082076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 9298077853035035983936) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130534362313244752) (lf 14832738461) (lf 14832738461)) (lf 3514795))) (node (node (node (lf 145136608657412) (lf 3260741) (lf 145136608657412) (lf 145136608657412)) (node (lf 8707655931444491223180) (lf 9371864810638310735902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 698139315632504846) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 8707908128071660404772) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206245908618) (lf 3539325) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 8264952087519248678956) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322848423588385046542) (lf 1130494776941264932) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 68727329415253)) (node (node (lf 10256777031044682629126) (lf 8264952072126085890064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581241) (lf 7896071253637961613364) (lf 1581241) (lf 1581241)) (node (lf 999917328870719638) (lf 1130511270958104632) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792889672658288700)) (node (node (lf 6510092305) (lf 98966515908636) (lf 6510092305) (lf 6510092305)) (node (lf 9371810785588483047582) (lf 116561655005256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 1071986461069115419) (lf 17114587351) (lf 17114587351)) (lf 3277079))) (node (node (node (lf 24740957888523) (lf 3539279) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524477583) (lf 116559775957036) (lf 97318524477583) (lf 97318524477583)) (node (lf 614411) (lf 1130531059349127182) (lf 614411) (lf 614411)) (node (lf 128108541542600) (lf 9002893914660080746552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 663569) (lf 7526974222785304559632) (lf 663569) (lf 663569)) (node (lf 134702591025301) (lf 7822320301741961707564) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912656949392) (lf 1098968479434702884) (lf 114912656949392) (lf 114912656949392)) (lf 139104664461525)) (node (node (lf 118208171532423) (lf 9371810759746200797200) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 138550545711156) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 936856485035114564) (lf 1810635) (lf 1810635)) (lf 140204310388927)) (node (node (lf 125356406513796) (lf 7527172387765978988572) (lf 125356406513796) (lf 125356406513796)) (node (lf 1153027620231151792) (lf 117661971955796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843877) (lf 1153059509691744372) (lf 843877) (lf 843877)) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 1324114368627269638) (lf 112160655638556) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565911115726917) (lf 9372081013107238862932) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1925349) (lf 7674584201973245181964) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3178841) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1130534357884059662) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7674737355146901635140) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559501) (lf 9371648630159615164432) (lf 114910844559501) (lf 114910844559501)) (node (lf 6936804533563976614036) (lf 7896161321232462676012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 792724804284579878) (lf 5839167571) (lf 5839167571)) (lf 69826975031351)) (node (node (lf 1228948) (lf 9371864802941729341456) (lf 1228948) (lf 1228948)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130533261996294212) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1294366) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 698140415009931276) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8781478919489890746382) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3211625) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 138551351017536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827939109294114897932) (lf 1130517865612050452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 8707908146763358076998) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9297978763947629002798) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 1098969578946330662) (lf 7852433429) (lf 7852433429)) (lf 16577896681)) (node (node (lf 85837127663780156267462668) (lf 86871887822876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 9298122883533751631926) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130534361642156102) (lf 8389369933) (lf 8389369933)) (lf 1157564759124213952))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 7084369466302363254814) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 1044920335097200652) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 7674674287159932289060) (lf 7047274535) (lf 7047274535))) (node (node (lf 81604190059559036492267526) (lf 3309943) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 1835104) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 891797948437413910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1990771)) (node (node (lf 14295408773) (lf 7084333429808762830864) (lf 14295408773) (lf 14295408773)) (node (lf 171527639580724) (lf 9298122879135705120814) (lf 171527639580724) (lf 171527639580724)) (node (lf 7986667543) (lf 1062946279485440048) (lf 7986667543) (lf 7986667543)) (lf 1024123)) (node (node (lf 999903581552459918) (lf 6715398554930970476572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 9371900858127027437632) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 1153035864219058256) (lf 794719) (lf 794719)) (lf 3260681))) (node (node (node (lf 145140366835716) (lf 3260743) (lf 145140366835716) (lf 145140366835716)) (node (lf 26941189349415) (lf 9298122870339612098590) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 792718756098211854) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707908129171172032550) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 1130511269615927332) (lf 5436448841) (lf 5436448841)) (lf 16980549875)) (node (node (lf 12282159251) (lf 7527091316375616405520) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 6510272597) (lf 1044936279022436408) (lf 6510272597) (lf 6510272597)) (lf 9445872513900345131196)) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 7896161338824648720460) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510321745) (lf 1108015258624950299) (lf 6510321745) (lf 6510321745)) (lf 3473693)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 9372081019704308629600) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3359067) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458745999) (lf 116560312827956) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 1130493676355878932) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 9002902928456405270596) (lf 1941613) (lf 1941613))) (node (node (lf 114361021636750) (lf 7084261372214724771856) (lf 114361021636750) (lf 114361021636750)) (node (lf 9002857884217955877012) (lf 9298122878036193493036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1130511269750145062) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 1507476) (lf 9371900831738748370960) (lf 1507476) (lf 1507476)) (node (lf 8389140541) (lf 7896107283534492270646) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1130537660042870852) (lf 1728667) (lf 1728667)) (lf 70927023611969))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981860438154) (lf 7822194193255813709854) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 118210990497927) (lf 747682759690207244) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 7674584206371291693076) (lf 15638241445) (lf 15638241445))) (node (node (lf 7526974222789667537028) (lf 3342697) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 1130533258775068692) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 9076861048134287851600) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931262867980292) (lf 1179664) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 7896071250339426730030) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1153012774474874918) (lf 121510330671253) (lf 121510330671253)) (lf 16577798329)) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 7896107289032050409536) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130538759688732742) (lf 15101305037) (lf 15101305037)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 8265006123018195828766) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1071941932861472780) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 9076689887159191650340) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308953267) (lf 7084333445201925619756) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 1130531059885998102) (lf 5436399631) (lf 5436399631)) (lf 16443662547)) (node (node (lf 7822230220957683957892) (lf 8264925050528321617936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 139649654702126) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 1098975076504469552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827)) (node (node (lf 6509813789) (lf 7895990175650529263644) (lf 6509813789) (lf 6509813789)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1071984265065775208) (lf 6376054815) (lf 6376054815)) (lf 3522827))) (node (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 138549069316126) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 882790748645785614) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 197919140266084) (lf 7305793455477668479024) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3288473615) (lf 5829873768000938803216) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 7822284272944942678060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223377) (lf 1130517866685792292) (lf 6510223377) (lf 6510223377)) (lf 139104664576181)) (node (node (lf 14429708439) (lf 9371765723749927010320) (lf 14429708439) (lf 14429708439)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 189121772027976) (lf 1071957876786708536) (lf 189121772027976) (lf 189121772027976)) (lf 2089087)) (node (node (lf 1315106069726666756) (lf 7527136358968959959068) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 106115691389105) (lf 117661435084876) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 1099009161364930670) (lf 141302345490641) (lf 141302345490641)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 126456052375686) (lf 138548935098396) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111478853765) (lf 96767426125872) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 9445669791436188024844) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3539291) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 112162400469046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 1130500273425743892) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 8707908145663846449220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5570207763) (lf 86871082516496) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930791) (lf 138550008840236) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933445) (lf 1130517866820010022) (lf 5704933445) (lf 5704933445)) (lf 17114783927)) (node (node (lf 1286299) (lf 9371954874934276915216) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8265060179407863906358) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1153059506470518852) (lf 1810525) (lf 1810525)) (lf 141304359002337))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 95668115193886) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661167575174) (lf 828747552983023628) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547845) (lf 9445615753738217619478) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582788) (lf 3482023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 864788446912544912) (lf 139651399532616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323533) (lf 1153059503249293332) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 9076870070726705397868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 6641602564839673528336) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 7896107279136445759534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 882802294390292528) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248886969)) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1062963871671484496) (lf 16980353237) (lf 16980353237)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 8265060166213724373022) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 1107970729880502284) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 9002947946860493013028) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 7084360466799689891884) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449862215) (lf 1107970730551590934) (lf 7449862215) (lf 7449862215)) (lf 16309182643)) (node (node (lf 30238650327047) (lf 7084360451406527102992) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526453) (lf 9297978767246163886132) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1153018270220419099) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 4362313745) (lf 7084360458003596869660) (lf 4362313745) (lf 4362313745)) (node (lf 12819226783) (lf 9372081002112122585152) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 1108013062084804712) (lf 15101321431) (lf 15101321431)) (lf 3195157))) (node (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 105564659515436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 936833944174329870) (lf 1663051) (lf 1663051)) (node (lf 197919140249672) (lf 8781713125362212110384) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3288473613) (lf 6641530507245635469328) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573461) (lf 9298023798844391161900) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 1130533259848810532) (lf 114912724066449) (lf 114912724066449)) (lf 16443547861)) (node (node (lf 118208171532435) (lf 8265006115321614434320) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 9298122882434240004148) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 1153059505665212472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 98967590576260) (lf 105563585773596) (lf 98967590576260) (lf 98967590576260)) (node (lf 869299194305118384) (lf 9371954907919625748556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668572) (lf 1153059509289091182) (lf 140752589668572) (lf 140752589668572)) (lf 3522847)))) (node (node (node (node (lf 172037) (lf 3457327) (lf 172037) (lf 172037)) (node (lf 7181017131) (lf 95668115193886) (lf 7181017131) (lf 7181017131)) (node (lf 954875284611965060) (lf 130852286586990) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693637) (lf 7674584203072756809742) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293082253) (lf 3195235) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1130511268542185492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 9445795923012080205892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 98967723868206) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 1062940781927301158) (lf 64327135158293) (lf 64327135158293)) (lf 140204310421719)) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1130531063107223622) (lf 6510321693) (lf 6510321693)) (lf 17249050849))) (node (node (node (lf 122887) (lf 3309881) (lf 122887) (lf 122887)) (node (lf 59926403915789) (lf 7527082316872943042590) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 891797947766325260) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 9076861016248450646038) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 3309941) (lf 3154255887) (lf 3154255887)) (node (lf 105564995960976) (lf 1736788) (lf 105564995960976) (lf 105564995960976)) (node (lf 8117504253868195217548) (lf 1130500273559961622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407344877742)) (node (node (lf 10537312389) (lf 8264916043329066860560) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151175) (lf 936845489918836784) (lf 5839151175) (lf 5839151175)) (lf 135256306679992)) (node (node (lf 105014031999119) (lf 7895981168451274506268) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 9371864829330008408128) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1098992668690514000) (lf 16980353181) (lf 16980353181)) (lf 3547567))) (node (node (node (lf 1188989885118201860) (lf 3293509) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 8707709976289488486540) (lf 116558836432926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 663625) (lf 698140415144149006) (lf 663625) (lf 663625)) (node (lf 16040911047) (lf 9076861023945032040484) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206245908614) (lf 3359103) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987412501) (lf 98967589650476) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879407054862) (lf 792723704772952100) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727329415221)) (node (node (lf 10256777044238822162438) (lf 98965710602256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 8265006135112823734324) (lf 417835) (lf 417835)) (node (lf 1108007568553951382) (lf 891813891691561016) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672121417788)) (node (node (lf 1297071879068286992) (lf 9371756723147742019612) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111)) (lf 3326231))) (node (node (node (lf 42333143932939) (lf 3391829) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221927) (lf 1409068) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 1062927584632987662) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 9445615772429915291704) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 7822122127965194256400) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 109962706092076) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734800) (lf 1130537657895387172) (lf 123159329734800) (lf 123159329734800)) (lf 139104664461493)) (node (node (lf 118209782210711) (lf 7822338300747308433424) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 139650057355316) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1130517868833275972) (lf 2056413) (lf 2056413)) (lf 9445881521099734106334)) (node (node (lf 1026919682631049348) (lf 7822320292945868685340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1153027620231119024) (lf 9298122900026426048596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 1153059509825962102) (lf 942181) (lf 942181)) (lf 3227941))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 1324114369164140550) (lf 9371864809538799108124) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953868503918762827780) (lf 138552827412566) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 117659421818926) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1130537656418992142) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 8560181070686570725444) (lf 16040943819) (lf 16040943819))) (node (node (lf 96766755192972) (lf 86871082516496) (lf 96766755192972) (lf 96766755192972)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130500274633703462) (lf 14430150867) (lf 14430150867)) (lf 13798732086116386390102)) (node (node (lf 12349259924) (lf 8265096187314162008080) (lf 12349259924) (lf 12349259924)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1071964473856475204) (lf 1826971) (lf 1826971)) (lf 2105473))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 5839069255) (lf 1130485979237498892) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 8781532962685419290638) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3228009) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369121227842879504) (lf 139650862661696) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912724082885) (lf 1044920335634071572) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 9076843028238220197958) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190509587) (lf 112159850332176) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 9371765740242601426990) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1130537658029604902) (lf 64327135043605) (lf 64327135043605)) (lf 16577896633)) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 9371909859828724056118) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1098987171132375110) (lf 6241755165) (lf 6241755165)) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3506491) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 9371765731446508404766) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1130531059214909452) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 7674728330355460833316) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365067) (lf 3342711) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170899) (lf 2064508) (lf 12148170899) (lf 12148170899)) (node (lf 5436432455) (lf 1130512368188047382) (lf 5436432455) (lf 5436432455)) (lf 7986913395)) (node (node (lf 14295670933) (lf 7379481334988652527632) (lf 14295670933) (lf 14295670933)) (node (lf 171528109367350) (lf 9371909855430677545006) (lf 171528109367350) (lf 171528109367350)) (node (lf 47834326425623) (lf 1130533260654116912) (lf 47834326425623) (lf 47834326425623)) (lf 1040507)) (node (node (lf 8191210140077751713934) (lf 7084333436405832597532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 1153059507275825232) (lf 8523620447) (lf 8523620447)) (lf 3293449))) (node (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 123155906297886) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035271) (lf 1130500273023090702) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 9076861025044543668262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 891802896575283236) (lf 6510223437) (lf 6510223437)) (lf 16443662549)) (node (node (lf 14429642899) (lf 7822239221555506102288) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 5839167561) (lf 1130531062167699512) (lf 5839167561) (lf 5839167561)) (lf 9445872513900345000124)) (node (node (lf 29140078338053) (lf 9297978754052024352796) (lf 29140078338053) (lf 29140078338053)) (node (lf 8657575993) (lf 116561923440716) (lf 8657575993) (lf 8657575993)) (node (lf 8657838161) (lf 1108015261108060268) (lf 8657838161) (lf 8657838161)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 9298122869240100470812) (lf 100067236438150) (lf 100067236438150)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 8707754992490189996044) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95117487743115) (lf 3391835) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 1474612) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710733) (lf 747682760227078164) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 9076689904751377694788) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114361021636748) (lf 7526983229984559317008) (lf 114361021636748) (lf 114361021636748)) (node (lf 9002857885867424645268) (lf 9371909854331165917228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 891803996086911014) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1107993270875504708) (lf 2056395) (lf 2056395)) (lf 70926889394241))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 1130494775330652172) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 9076861015148939018260) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 123158724870216) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323589) (lf 1071941933398343700) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 9445795929609149972560) (lf 8523735147) (lf 8523735147))) (node (node (lf 10182981059645553156114) (lf 138548129792016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 100617327796375) (lf 105564793733166) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1153059504457252902) (lf 134704470204565) (lf 134704470204565)) (lf 17248985321)) (node (node (lf 990895282651873428) (lf 1277980) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 109964048269376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 1153059506604736582) (lf 16980386013) (lf 16980386013)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 105563719991326) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416069) (lf 1130534357749841932) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 8560226089090658467876) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 6376005647) (lf 1062934734277804054) (lf 6376005647) (lf 6376005647)) (lf 16443662515)) (node (node (lf 1237015) (lf 95667175669776) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 9372080992216517935150) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 1130537658700693552) (lf 135804116164807) (lf 135804116164807)) (lf 2089211)) (node (node (lf 4362330129) (lf 95667980976156) (lf 4362330129) (lf 4362330129)) (node (lf 12819292335) (lf 9371954901322555981888) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1130534363923857512) (lf 1040479) (lf 1040479)) (lf 3195149))) (node (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 139648580960286) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325892) (lf 1130511268139532302) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621353597059760200) (lf 8560172052492199690288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5435957263) (lf 85771570872336) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 7896071249239915102252) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 1044925283906158628) (lf 44535388905489) (lf 44535388905489)) (lf 16980549861)) (node (node (lf 12282159239) (lf 7379562399781945344016) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 189122443133000) (lf 1130534360702631992) (lf 189122443133000) (lf 189122443133000)) (lf 70927023792239)) (node (node (lf 1315106070263537668) (lf 7822284264148849655836) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 141300197744825) (lf 9371909871923351961676) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474257) (lf 1130537662861443182) (lf 141302345474257) (lf 141302345474257)) (lf 3440927)))) (node (node (node (node (lf 80273610948740) (lf 3506477) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035927981531652230) (lf 139648446742556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377247941) (lf 107762542403652) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 8781713105571002810380) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715618958) (lf 1490998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140365) (lf 828747553519894548) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127639757) (lf 9076843027138708570180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82814444134824463330082835) (lf 9297870661063897497616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433491) (lf 1044926383417786406) (lf 7852433491) (lf 7852433491)) (lf 16577781975)) (node (node (lf 1302683) (lf 138548129792016) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 112162400469046) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 936857584546742342) (lf 6510321749) (lf 6510321749)) (lf 17249067233))) (node (node (node (lf 13221798021) (lf 3178809) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 9297942726354516951070) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457260597382) (lf 1130504670935449612) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 8781587010278994346006) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3424627) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 116561923440716) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 738675561106538518) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 9445804952201567518828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147925139) (lf 6715389541134645952528) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 109962840309806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1130511270421233712) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753999134952)) (node (node (lf 2080563215) (lf 7084324429206577840156) (lf 2080563215) (lf 2080563215)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1130533262801600592) (lf 14832803997) (lf 14832803997)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 112160789856286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 598085) (lf 1130538755796418572) (lf 598085) (lf 598085)) (node (lf 15638257863) (lf 9076734923155465437220) (lf 15638257863) (lf 15638257863))) (node (node (lf 711647915559436422) (lf 3473789) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864371) (lf 7822230229749414133804) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449665551) (lf 1153059503383511062) (lf 7449665551) (lf 7449665551)) (lf 9224480056519836713138)) (node (node (lf 47832447049751) (lf 7527082309176361648144) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1153018272033013808) (lf 135804116066455) (lf 135804116066455)) (lf 70926889558125)) (node (node (lf 6509797393) (lf 7527082315773431414812) (lf 6509797393) (lf 6509797393)) (node (lf 17114325167) (lf 7822338331533634011208) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1130538761970434152) (lf 17114603743) (lf 17114603743)) (lf 3277077))) (node (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 109962706092076) (lf 97318524510351) (lf 97318524510351)) (node (lf 630859) (lf 1130517865209397262) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 9076861030542101807152) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 7084252365015470014480) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1071946881670430756) (lf 123709085556881) (lf 123709085556881)) (lf 16443547829)) (node (node (lf 118209782145171) (lf 105562780467216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 123157382692916) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 891820488761327684) (lf 1827037) (lf 1827037)) (lf 141304358953199)) (node (node (lf 125356406571173) (lf 9298023790048298139676) (lf 125356406571173) (lf 125356406571173)) (node (lf 9445602264933595545776) (lf 138552156323916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 1108019659154571380) (lf 140752589668560) (lf 140752589668560)) (lf 3244321)))) (node (node (node (node (lf 303109) (lf 3522863) (lf 303109) (lf 303109)) (node (lf 7181033515) (lf 100066161770526) (lf 7181033515) (lf 7181033515)) (node (lf 1026932878649892996) (lf 698136016963354636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693605) (lf 8781397854696597929998) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365777) (lf 117660629778496) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 891797948303196180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 8560226107782356140102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7084369475098456277038) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820741) (lf 1130533259983028262) (lf 6241820741) (lf 6241820741)) (lf 140204310192311)) (node (node (lf 1946329101) (lf 7084261378811794538524) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 9298113876334496874550) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1062958374113345606) (lf 6241820749) (lf 6241820749)) (lf 17249050817))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 98966650126366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 1130512367516958732) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 7674593222366639472676) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 3211639) (lf 25840603750411) (lf 25840603750411)) (node (lf 105564995944592) (lf 138552693194836) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707800064226900869260) (lf 1130504671606538262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139654017663150)) (node (node (lf 12147990677) (lf 94567664025616) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054807) (lf 1130517867491098672) (lf 6376054807) (lf 6376054807)) (lf 140753999036600)) (node (node (lf 855771350710796430) (lf 94568469331996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 7896161332227578953792) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 1130537660848177232) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178761))) (node (node (node (lf 1188989885118201860) (lf 3342661) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 8707709974640019669132) (lf 9298113863140357341214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 738675560569667598) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 9445615762534310641702) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3383707) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407022094) (lf 1130500274499485732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68727329169461)) (node (node (lf 10256777044239291965446) (lf 9297969740255699828752) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417819) (lf 105565196386356) (lf 417819) (lf 417819)) (node (lf 1108003719927611542) (lf 1130512370469748792) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852565098911132447113276)) (node (node (lf 1297089471254331408) (lf 7084369465202851627036) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 4362575929) (lf 123158724870216) (lf 4362575929) (lf 4362575929)) (node (lf 17114587295) (lf 1130534364192292972) (lf 17114587295) (lf 17114587295)) (lf 3375389))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 1062934733740933134) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 9003074058645175894072) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 8264843985735028801552) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 7822338316140471222316) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329702032) (lf 1130538757407031332) (lf 123159329702032) (lf 123159329702032)) (lf 9298262528114529304756)) (node (node (lf 7896026205551422750854) (lf 8265060158517142978576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 9372080995515052818484) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1044942876092203076) (lf 1810587) (lf 1810587)) (lf 9445881521099734106302)) (node (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 9371909876321398472788) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 942183) (lf 8707502790911056789516) (lf 942183) (lf 942183)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p34342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ae2a1902b085140de322831720063e5c816503584a209141c15033912e2032818c583097540be00580110c26394430b82531c8e12e4057502d8c2619c2815c6711f06228a7e9c01d1c5a0464809801901d63f4c70e502984a2409e0d38fe4a04b09ac10250238c424086290840a8ac306d43e2806100c602ec80980e11f7a38722afc55f0b02158280fc0571e454076283855ca0371b2c31a860ea033148c2055017807e05740018060a02b0c7c8015013803e006c70250018852056c8008864a02319342a58428a01f3fbc021900d9156402e030833d912e1f1a19dc33b06de0cf2804c26301b9401e18c82071f2e19ca802c2051f4e0182801c645008e081a800c8b30fb50c3e028843686170c3c1b3830a9fff16ac7fec5d50be53c3602b8f0c9ff705b42ee855c9ff305042db8534917f1804383889d119a22fa7fbc38d070e0e2456f4ff5805e07d2355c5ab0be51a9e35586050d4d3fce3a285a501063dac348823f1fe3235c40ac8b51029206642988189fdf190c3384fed843209d27f5c63903f93fa629585929fcf1a0435d4fe580da02aa7f1c7310bed3f861e783349fbf201405e82049d9b09d43a38ecc9fbb212c4564e618c8619147304fdb804608f40f64fd980da03627ebc06d01a93f5603680ae9fa701b400b4f8785860d8c7c388ce9fa3198c10b4fcf8f4617da7e6c0d9044601b412f45f98b5616b421145f78bf215dc2fb4fcb91d221261b1885310913f2619188e3106b232441a413b8c723d1409d8422836306540d84fc78bb217ca7e2c06d01593f0e0cd819501593f064318fbf919a22ea7dec06d01ad3eee3bb86b89f73088c00b4fb78632081a7dac3c907e93e9600f8fa49f1b0ab47c64fb3809610a27d8c2c507053ebe1b5837d04ad3eb632f860e9cc701040218e629f570c7c02d8fa9840e3e9e35f87be9f4b111c0208fa383da3e8602f87fb8ff63e7e46687c09f3b229c412c8c110493e6e3378f99840a3e5e35f88a29043232c4104f9580be3e4e43088cb0f7d3e46009801501ad21fe46a88c910fd3e3e30787510da2164a7c6c2af1f1723bc49181cb120d3e2601a84209f0f237c41f4f85876a0faa7c1c8cb10c13e062bf859109793dfe18c8a928eb31d143ac4f7d833e23ba704c0f301f603e470446cd8ea21b327bdc61708a21022366c6cd0b253de616f8619004e07ba7bbc61708aa19c27bac345100a232c41b4f7383860f641ea80dc9ee311dc2cc849e816b177c1ec8782816302c400680b49da70f447694f6f8b66103425e4f6d8e9e176c38f87808df70f343a7870b0f321e02375c6fb0dd6183a7b5c3970d221d720e1c19703851da63a783cd0bae1e6c3c0865b074216bc3b485738d020ffa252c5d71ed51286250857309493dae3a7879b1ed30f343c141c58afe15dc0e24f678b721da21ffc74d0ece1da4365862f0c1d0ff61ff836507f91eb601a841c8f5700243d687aa9ecb1a1c2414f5f80aa3d7a7b1c74f0e161e042c086d69ec30ab47764f5f8aae3c627aec3d70f093d6e315841a9eb318b433d4f578ada3cac3e24f558c3207b27a9c32904293d4632c82129e9f18fc3394f4d8e1217f43384f4b8df21cf27a4c4671e8f195c21c4889858a0cda41ccf3510711ebe3d788890ad91e163a78784907722cc41d4f45806e005a7a1c2f305fe0e0a7a0c5130ad93cfe2328f2e896f18c425b84229e7b3cec33848bd8442095a443c0050002221a3eac8cd0fa91ece3d988bc990b321464185929e773cd44524f398c7200dc20f4f37912e2172443c131110e15b279ac8cd0ff53cce29d856c9e63119c797c657086d200e08d83828f6b1ed44014077833601da796c081010626fa795c8b31111220e03a80d68fd7220c3f54f298cba3c9e33282909da300540bf47f18f721fc243bced110ed3c9634086b89e47199421b4f218cc6085278fc4f30be51f9e2d887e69e3b0ea40d74f1b8272051400b41af8b6e06ba78cc66108753c5e332843a9e1306547844f158cca085a783c1951e0d1f5e45987d6916323044584f138b5a12f2443c8870fa93c463a687689e1f233442b4f0d8cca0852785c4091162230442c47b98f7221da409c8d31025220e46f88ce8f6f1edc4414ef9832a3be2784c5bb1e0f0e7c0d84f0590ba225c4004f0390ae221e4668886815316ec05447e3905a23243f14f0182da062a77cc5bd1df11dfe3a7877e9dff19c477ec857119a229277dc1970336035a77cc3ad03613bde41688c911a93bd611082909de7182c30686b89de3180c30286b89ddf23744674eed873a0fd2760c3551d813bae1bb82989dd3201446588549dcf0da414c4ed78e8a3b5a76cc3b31db11f8646987e09dcb3b741f5482b91a620aa771c65d00aa10da770c2c51dbf08841d183829dbb23444274edb874a04fc75e4ed985860c8a76bc5a90eb53b560a3818c9da7065c0b581c2913718d421046c18ff21afe465880481bb1afc30486c081b7036c00880dc90a323a41f587bd8f7a214240fc7bd103d1ea63d4889b0c013b3676687729da322d44724ecf82de062a766c8e5103b22d440e4ecb8232005a764c19703893b1e283853491a3234c4684ec591be1faa761c8e70fe722643f948dd91be2372760c39b07e93afe46e88df109902a60ca80a90fcf0ea40d847bb8f761f9a0d7c195028206ba75ec195035d) (ReplayFast.packedGroup 6 0x1cd43968e591cae17fc838505f8a4a15b281fc6890d7940ce07c8064918b150c46250218c4e41927f3ce451c9600ec0c58053009a38fc70e865110ae395c3948e5901d617ac1f380650f8e1f0c44b88c1101a1fdc10280c303c13f7e30686bc918b19444628fa9862e413a29cc71b067514de29b85790a71215e025885691d71c6c2af48c5a06610a245dc5b70359227630286bc910b0ddc14748219fae3872383c821100917f642a856191961f62031ce4f00c617f432b85610c221c1c3998e550c4241bc72347079c8a17f483086570ac217ec07580f91c3a3904810907b1c7e01843e38897101a419c1038e5720c61c9421c8e5508ca1884723464d862e081a2fece4b0086193472585fd1c0a404c44e45fd9c8a392c02185610bfa38c407c8fd30e0d17f630885fb0a8617f42148e5710c21c944658e55110a186c310856d1ca2391c28980310972108a44ec0f50e0f1c1c72047b380623ea22fec5fd0bf6152c808831b10ce1ecc384488b84ee0e0a383c5610bf61c1c45d8e3e90af40f481990668e0f010c07080610f7e232c7ef8e1d20d601b483f464d8e5a395c39a8e59207a17fe2a088611196221447545618bfe40842b08e450e6a1cb43998e591cae3954363864d1c96418403087c10f922334425885711163f9a326d03d0a8219344318867119a225c44e880d118a1c1c3b6876f1ca6194c8158e3f040a1804131867d0d754086020803d20fa38fa2b0c5611c96418403087c7112e20348108e5720ce38fc81f85fea0431f24425888b0f82233442b90610e4a39547f3d0212046417a2b0c5ff117638fc83f8fe70ca2010c070806d20d6018400c8003003a15847168ecb1c61418e18c831720c6395a841c67f0d2942060168ecaa0ff03cc70250618cae0084830507d9c3a41ee13d8f50a0d71f1c44b880d20a7081413180d8a0870c7c808904f206740cc433503f9ea209ec7f3c0eb1c393ede313803108ca3ea625c841e8a9f153c2c945618ca2010418b854302ba40043ed88b30ac117fe07c8e4080c7393c03185fe91d717ac2b740638bfa17ec7db8e5120a6395c4758e3f00823ea472287350e6640fc72c8e550cae018c31087c90f8e391c425889708ca231c4068439040a14ec13187070eda1dbc7f38e529f53010418c8fa891d7414c47590431c8923ae4758e4b00ca1f1c44b883d20d541e60b9818aa0d7196430882150cf60c4423283471c8e41ac39786211ca912ae255859291d7414c47550778d0241d635c90738e16183a7dbc5fd0bf6186c30e8e551c8e1c943998e571c8a01943e487c71096225c43488c7101a41c4725846520e638fc0208fb6a0e7196421c853b0e120c4410a5071808640f2837c4650cf5410e3998e551cae196410a8f53062238c48218e4b20c200fc83750438c9a410a42ec8cd113a18023d9c89711891b86010852120461b843d9885ca0df0084811906d9f3e017282fc62b1c8d410e02185430852218443288cb11661efc3ed9042a0b301b407f80d8a0870174001815c8bff393c2ff862720b2417c72287331caa410c71f804100c61f043e488cd1096215c4459020a087195c821505f8c4e01943e087c90f8e2334425889710ae222c406906d1c7e01048108e550e4a419c72b50218cae417c2328e470042408282fc43920be3cca836c65720da085282fc51320bd41b603287c7112e20f43e088cd10ae195c3138311068e19ec2328e47004241ac20585210e5e3952835c3e71cb141a602090678c9e3eda832c6810d490196031800100c9416e1958214a0b3393c81f90538e5239642fb85eb15893e2634086bc9177414c7a8479187c60d1a2ffce4f1ca21e4482d8e3f008217fc72280630f82233445d87350e5a1ccc72c8e571caa1b1c3ab86e10a2614842928e471f1238b22ffc0410cae018c3e087c7119a225c42b88bb101a20f42ff8317063238c472b855720b117fe10383450bfe193c72b87290e4a396472a875705c61b8471685130a42391c7c4c4650c563e22831c5571c61416e32b905b2086391282dce5120b63c3282fc5210a4a391c7c48e2c845308a41c1505b8cae0c4482d8e31065e0cc482f90619c8e119421b505f8042417c0328f9f9f3e215a82fcced19d6008420584090a460194289849b1c5a1f1c7028119112e00b441e8017068a01bc169838320bb069c0a6505b862200fc03187c10f921f1c3df88cd1096225c4658857111620f43ec834720b6395c2a2856f03a6057a82dc6570e36416639284391caa119472390578042408a82ac1b71c391e463c88e4ea0a740ac13d90519ca6135c70e504f8ca2081a826c6591ea5412e1f282a8a0930c5c7d4cfa900c5411e13482048f231e44396903ea08b098c06f503f9c9623ae0218e57207a218446587bf00c51e467258e51207e38fc328804300c61f043e487c7119a212c44b889d10d223ac406903d0852081c1028e570a760c4413186551c8a1ca43928e59208a39542f583e70e421d5c3b68790a08b183436286bd0c0219fc729504386a6085281fc6591c96010c03187c9109621a4445903d1cae40fc7188333042941061f182a8a07f392c81e8e570a8615bc2f587291cb140f63268541085140ae13e8f509cc33984075844d1c3a01447254e61807603ac70e804f00a201347308e4b205638c281dc8a30cdd40e61ec85df0385)) (q (ReplayFast.packedGroup 6 0x1d343b54e5587323b5a2aac0530aa9394e33090869ca3014c8264e4b809e41ea723c3d31ed902d63a780b49c8b015c78a4e418962107a71fc5070ab138c60b180169c5b031c00b4e1d88aa1c7a2abc6450aae081a702c2f5070509861888f0c84b7096c1b48260915b15d41b188ad112512de22a84b699db00a425b4ceb802a02aa59ac65d086d1ece31887b2918f0f3c77048ad9132211a43ec65f0d71203e425880e90c315e42ac4837804a020c20448219e9e09ac7cc480584d63e6a3eec5db1eb91f661ee83488f8f1a04307471f80523ddc77e84b68aaf3e5c338455586663c82255c32b0cc60842031c06308c2057a10bc8d310f9057e0af8e3f0082018c0af8e3f0c8a218441b871f1c5a085c71885510aaa12ac8068062842f085c0af8e3f00c619148198e41201a391c3e38671205a184430a8e511caa3d34809855700c11f1e031883702be38fc322853b114622ac46588970fb220143e3820500c20194131800320260384410815a8e3f057c71f80630c8a424a2abc7c7112e203480a87271cad057e4308217106e14ec0af44b78c2e406210bc8370a7640cc720806310c212dc01d8041007e00f471f8e311c3a19942ab827b1cae085c188817d118e212c3e4806501c203cc7eb8e04896f21840318837115a1c7c2a885570aaa395c320900d0957391c25588ab112e1f1c7e944ab806a018c6768ceb0ce240b430886151ca239542978423096e12aa38fce4510c2018c41b8e310fba395c38f842d00ae38fc831871b15251c7e41b80631c8a218471887dd1cae19848198e41166a392c31f86451ca638fc13e82170e3e0372725c063201a42447234b3580c638c445188ab1196225c40287c7215e018403290b31c7d22b64308063106e38b485187c9109622b459a855721552cd641b853b1c8a018c71690a30f7e232c3ec87c7112e203443090331c8238c43ee90af02ba044c72b8e3f0622056c02b8fd104f64152430c063106e14ec3348e4b08e2190c0218429201a219c4308e47112e232c45587bf0ce240b403086111ca21ecc8094837906e2cd40c08e609e3315045564e619cc2395c59a88371c5a3c64725909b1c7e010459a8e611cae38b478c8e4b00aa018c84f90a29e9b018c12984b9205e1a9278cc043207a3e4c8514e61966a20dc8538837166a018c7308e4b0cc201543938f531caa38fc30a8645008219c472790a29cc30074031900f0c2a419a59ac0631c6200fc81b8e3f166a395c2a2831f1e992cd67188837007e40dc71f90a100ca01848098e611c623c6403186691669428603186450f921f1c4258897115a203433890150c2a395c833c7271ca940de41b80630cd2429459ace4b08e2150c556483780c6391459a903700aa42b471f8645008220dc72b8661214120de02080630c8a40cc72090670632203c402884b119622b43df8837205a018403283471ca2404c07090b4a143018c8068e47212222ac44b87c721414036010900d1eed1b3636685930242144281bce4500c640cc7208e31007e42b471f864520920c5c857903701c2201472888cb0f7e20dc0308347202642d61ee8253057d1f762a287dca167404c07090331c8203ac70e827b1fb142b659a8fe980ae3c5a296c52d1fd142460318671205a18547288e55203640be3408f4f1ca52cd67228e4b00862cd471890911fa701840328fd301d6013470e4b359c96010c031866908e240cc72088c50a8638fc856902f16691f7618d87dd118f190446350b18a4e102a857c6450c9942b613180630c86010c214886111961efc032806101c2000c8099001104339840da80b9104142460318643212142a6071805ea0a3014c1998fd0a05f09ec13e90509cc303848198e4100c640bc7304f4d8c8a081c407884b118f22b44638f4c82bf018c2308f0d21360c440af8e310fbb212c3e487dd202d40ce0318461215240ca855ce570c8219ca854c06308c21f2442588ad215217ec33a50a98ce6018a0afc8c7115a018c188832b1cae19047a6415d807e428c0af815ca14f060471650a586a63c32851c01d00c142860328fd300c1427e3e4884b115a3d3c729865d087542762a18428a1270074849509b86523c3284cc645208d425e028843aa12b185c31f866ea1270184848c7c9109622b4339508f8c2a3fba82dc66320b53eee3408fbaa0d71a0c2c94fdd8f923f743374e4f9fba1f2241fcf9f00c1018e727906b0cae018c21e8457107d0576089815c8aa73e9c02d454f8aa6153a846c7c7054e225c413508b8cae422621e8436a10f01542ab8438a10b16cc29a507f80ae10da83ec6530cf520fe41f8e46915f2334457506b9c96112c031483f8c5619ea405c3191eea419a3e8c8cb0fa11f6e11c861d0936420a383c707054d1dee06f8263054d1de600a80de8bff001c0ac420991be20fc1b1415f8fb622cc3e240639c9e018c01d85ff00ae01540288e3f1c6238743bc872d0e66395c72a831f0c9e151436387091186231c459884b10161f143ee820902ba057c00180b900b91de602b8e3f00a2387402a8e310076391418b87790406201446587bf01d601923bcc05500ae38fc722803b00a23874718906b0c9e395c18b864b1ca633ac13180dd0e2a1de43bd81c70186287a835c0eb20914186076826900ca3f9e7d382029cb3148c01481308bff393c0318fe71c96) (ReplayFast.packedGroup 6 0x9e688a8457226104c61778e2f003a44cc082835b057a0afc117824d0262397413c827f1cce38ac020911f048b03ac02d4131a26604141ad82bf04a23f9489984b305de38bc00e8105057a0afc117824d048a04c472e8e3d1ca2399c14c8041223e3f1403085b1087a14027f2c2ef1c5e0074899810506b60af415f822f049a091472e81311c7a394473382991d7a010488f8fc500c212c43ebc4571d3504c61268e5d045e007408987331d72188c29282e503da1f5c0984f8d8a4643ba177c35b05de44cc08282bf049a397400f80a9045e069c0d781811c7a00fc3998eb90c4607b4400833d00c210f422b87ad1d350bbe89981051d6a060471e803f05de0fb4117824d1cba007c399835b1d720af431182631f1a07b407587f91c561afc7258e670c9608121f6c35b22450bbe082818105de448c7f283ed037d0bbe0828de71bd60604117824d1cba007c1ad82bd07aa40d40df81c305de046c7e285d9029a12c427f85131d3610f48775137803e203419e806100b610f487991371d5143ce879844100623a6a89bc657061e44d60758e2aa2673ab475a80fb09a238ac07f892ca23f007c3e08f3503da188c88f51318c563a6a897c64b008203bc896c2732257017c894cfa70409449e2658eb4a24b1f047879018a247041415f511b8996446c7545121a046447e3998eb8a23b119c187511b9e623ab488cc495213942c68588eb8a22f18b488ac43d0896444e75491118cae19ea887c4670cf54436232841ea217199410950f3887a111c22090f2a21313447565107849a17fa882c4d71c55440e222866ea20312545544023804608d40f6464d80520b7c0f74047808e193287fc63703f53e761538f9d0ce543f62bb855ca1f7059c09145ff8c5a07e2022c0450fa215842ff80c4a1f316042f950f78056189480c82df10be1ed40f750f5833e23c2879cead1d3618ac72050f18a86110c21450ef8c4a07b4782840aa1db3cf47aa48c78cb218b410a821303f6231c0fc50eb8c7207ea874c39d07ea439e1b8825ca1cb18e40fc4f7d849a07e23d7c7af10c9039670d8e2f035603947be50e3a1be3aa2870cf35114a19b286fc4cd1d591ffe2668ea88faf1f5c3ff50dd827e0e942dd8ebca1b7186433850c99cee0a0c82c48338f821efc79a86bf03de07b41028207071e0b6410c83bb0f9620cc19144c58082428a25fc4bf0af6131284ec0292191414e328804b0d7e414a46fc28b11bd223e4528f0f09d23dea0acc11302b1216e024909c8e131b1c8118709111e216a86cc34f07e9435e1c1824984921a1634290cea1ab0b1418250d38a5e108a868c6090d41433e037822ca19b0f2c1fd50cb89263dea864c523080d431e1e98382a18b0fcc15f5087a07a150484350c39de61c82860c5af0ec542fe13182bca17b0da40d850bb914a19aa33ac675114142e678788a50ce542de1ec85df1d9142d62d684baa1673cac2b8501b8d02406a856c8ab0ce519d635f8674a157185c2ab50a79e1e22947bb50a58c2a19c2800c02520014286310840aa13f18ac20f5099873e3af2849c3cb037d42460149022a10f2194795856ea0f70b2c09150718b7606b2833c5fb0811418e2998589097941562c185f2a09f3cac826c5e90add410e3fa8574a06f0d4c19d4675914619ce33a85fb0ce540ce2ec81c0913714bc44d41c78bbe071a817c47f00ed40a66738ce90b25404e24a8408a01f189c33d50078c8a0812802c6170cdd400624a8f7a9fe71d04365873e9fb7185433a4fd38c62107a7e8c6530cf61e5c7784aaf8bd22aba7d5cef120f93ea604680169f3317647644f718f460ff27b6c7970bed3dae18887209ed316c40d64f678b0214d276cc5230ae133b613e88df8cbe084a469c6650871233605f87aa919700fc7d548c980924002370c4570dc1231632290069187010480248c1889a403a402c6451009208632288209017010440548b78096231245ac3971fe504ee01b813a9167112484748a1807a426244fc041208d226607f9028912f012c821489580963ea2449c7451ed51da63b484a49123139c7b8475f8e8a1d7a0d2c191034921e61a18ed88377064c0dd47758e8e1dd23b8c7470ee11d6e3a2875a8ebb1d143ae47738e8e1dca429c45519d901ae429806a8feb214c3fa47e990a61fa2421c89910851e9e44c87a690e3226443c484b913221c23e4c84b0f911ec644b87b090cf225c433486f916a21ba364c8c90d91045e4648116905b2324416484191a621023e5c8d30f9521b6469886c908b237c422483191be20c2447c8b311851fde46087f68f9f23343e7400991960022364c8b70d9118064508600911b227c3004575912a15d2423c8910ae9211644685749087224c2ba4841911e15d21b1c84706c51f4e42183628f9b21141b147cb90820d8a08bc7d3022d01ae3e6806a8f4f1f2c03540098f4e00223d8c7b100113d8630686a29177065445d4f5d8cba10ca7a9c5b11f8d3d36025904e9e43112c8384f158c3e3f6a77ec74d1ecd07161e581c49dc30f247b04ed78e9e3da2730c0531ea5395e32c8f588fcf06543f341238332048a36bc7510dad1df63a7877c8f031d3c3c047838e9e1e0a0d5c195035506b60ca81ac836706540d9468b8ea61a2a3b3c74d0ecd1d963a687648ec71d343b141c1832e07020e3c197038d06fe0cb81be8ed7))) (q (q (ReplayFast.packedGroup 6 0x37ac6f38e811e1a084c33783cf065e0a1445288ab07063cd419e8f551ef201941178e2f01c200b48134899808e3acc0ad8e5d0c32000475a863f1fba0182130c4850811056e1308e2f02b638ac01e90a302b638ac09d8ea91d6a011c759863f067a22ac802866f1d361844893910882b700bc000813b1d52011c759806d00a2005c0888fc51f7a06d488280610f7e1afc2b088990a7605d40ad8e3ca20b00fc0208e3d1cce05d478b4fc59d6a011c75980e111170194177c33d11563d3a130c02f000204ec7548eb5008e3acc31f82ef1c5601b40288017023238f401f888b00be0cf44558261200a19bc74d8615220a3ae2130c02f02763aa41778e2b00a201b400b81191c7a00fc000888b00be1efc2b086bf0222011c7598fbd01b222640da82630a76401c0b082611ccd226602880d90876098c3328fc4911700bc028806d002e046c6f58de701c23ef406c83d501f239dc44c888a85df00bc000915505de39da8aac03d1d6a011c759863f04da03b402f87c3067a209445582a7200a19bc1178e9b0c2a3fac1818eb885df00f400082ef22a703ac02f42ef805e0cf445582eea2a309cc8034001a2a204ec75480211d36007c72e8639224e3ab400080471d663ad42688e2b00da014406c826322a6228c89b86bf01fa401c73b827b1ccd454e75a80471e9e3aca8a8ceb5008e3acc0108e9b003e397400e8e2f003218fc07091051d7218548a6c66f226f22ac19e8064a24f118c72051058c7214bc1818423014207f209dceb50276135c2658e2b02023ab209dceb5008e3acc31f813b006200b474d871f1c5d3f168038e6682773ad409d910485df3ad40238eb30c7e09340fc86110ce104ee75a80471d6618fc03691271d5a0bbc8a6801f0042007472e8e9b1c5e12c47e2813b009a44da8a6ceb50086011c759863f05de13542698429224e3ab403c8de51bd2453403087c11e1e3cd48a78e9b09623f147ea822f07523d5475e8e5d0b6e18e4211514d85de01b48a6514f8c2e45128a6ceb5008e3acc31f885b1c7a3b2e0268eca85df449c756804310d2219c3e488ab00c2011c759801f0042007472e8e9b1c5e18e425884230a5e22cc75c4047808e39dc07c82eea293189480c51238c4a10240f68485045e3f52840c62b08d23902177d0811d52112c75a90811d52192402180471cee448c74d862b05de399c13584cb040a3ab44068469067a390402f801b1c350bbe8918e9b1d6a420475482ef008e37ac6f3804f229645242658eaca29700dc46351498c5611a47208e1b1cee397412d823514ed451e01a889a9c8300c472051239d6a4204754864900860bbc0238e770042017c3df87c50d7e3e0c41d90252246399a8a2c40b0812167c2829143894644fe4378846a247448c89bc85b1c79448e32c804f042a0c4488dce510f231e44740508185de3ad46f58de700a20fb47569137000200fc0208e3d1cce117403287c1227e3c3c79a8e9b21023974463802f0066386c88d8e2ea1030fb4756845d00a2404c8918e1b1c5e01b48405141846a0a9a891c01d0c4a07bc32682e5224544fe0288f3ea27b188c011513785de0fb4756805108ba44dc010913b9e7e3a6a89bc05f0f7e1f0c35f8825226d44e68098e9aa26f3ad40238e77204a399c17780510cae44dc10950258c96409289bc0471cee098c15483e307d23a0439a8eba85df0bbc71551338c5a445e17b81fa85df011c73b80ed1d6a445c70d82ef0032007c0108e5d1d3618b489987bf00ca10f422e8e411d5944ce35f912d09ae399c75480571e7d0bbe1778eb4a25b192c44f483785c220da88ec72f1d75445e75a801b05df134426b911705de3ab288bc0471cee03b401e8eb509ae3aa4797805700b6399c3df864b0d7e227a889c0551e5d441e24290ef8c4a10221f6c657223904c6325801b01c644b2023c04702623ab488383ed0c563ad42659112906f188c0f743ed9d5a386c74d84bf08a64402098c279008e386c0988e9b0c5643cc32b91368263011c70d801b07da20fc8778e5d0c4a441c0238e1b00360fb481181311d721f043148f350cf607b432b8837222e3aa2883d0ef1cba44e421e80471c36006c1f68eb501ee017c3e08f0f2026441c74d50138c4a404a877c0471c363ad487786571d52132c8998eaca1df18b433d90ef22733ab40238e1b08ce44de754913381e6445a891ceb9223f1ccc74051179d6a135c7158103125943be8778e9b008e386c2718495097e2ae2877c62d1d6a43bc8798ead0cf6441e23284cb1d5143ce234867aa1df445c0238e1b1d6a195c75484d71c56132c7568469020603cc4924fe5858a0ce241cc85510be414c3e480e100bd094608182b88263006c030805b087a11040718ea91c56195c1874047808e006400f91071cb9011e1f68eb51072399c32580470f7e018421e90f31d52195c187867b1c5618b41398e5d226e0812023ceb50c9604c47409133020a0fb435f8047040a38f41318273057238ac1268251009a3f3241cc1311d0244cc1f68eb50cb2392c715883900c21f1441d84d71d52119c7868e570cf60c4472e8629068a0b8475c48398cb210f48798e570cf63aa472e86110c523c3475c831105c207bc259c83906890fb6020803d1cce392c7154131a26609e40988019006200bc0168e9b1cba38bc29190ef045e0fb2177c4671d51) (ReplayFast.packedGroup 6 0x91622b872f1d7617ac76c4087808a399c0608e811c5e0074715803d01ca038402d87bf0d7e411c73b80891d66081c3e08f35010e397441b8eb9099e1cbc1f38eba810f18ac0238653010e19ec1978eac811338ac71780c11d02011473380e5007a0074070805b0f7e1afc10390471cee1f0479a8f791cba091474d80871d5a117c81340878c7200dc00e803d01c2016c3e2883b0f821f543e781051c36067c0338087011208bc242848908460d0c24b42459c5e0074715803d01ca038402d833d11563dda0acc7bf0ac21afc3e083170226080c466815881cb38ac0758e2f01ca09141ee80c11d020074715803d00b61f1441d84cf1cba0d2416982e31d7218dc0fb4489806e12247f544cf8f8a20ec16f8348892f144c099448985a60d22072c2451c5e0304740801d1c5600f4117839d09123ab44198e7701d6016c3e08f3503d6039472e4489845e09141ee8e2f008a399c00e8e2b007a03bc02d87c3104a122473b826905491226717801d01823a041178e2b007a03bc02d87c11e6a07ac72e8245073a039612680e4848b38bc0608e81008a399c00e8e2b007a09142fd90af1d5a03bc02d87c10f7e3cd435f9047040a081c73b826304de09c418982bb045e04540f58e5c8347117c33941159c5e0074715803d01de016c3e087cf1bca37a4117824d1c36019c04580870f56122424b81a3022a21242678574a15f09142fd8e2f008a399c00e88331cee42bc85f88c283d70b7c0f550af848a1844023843d08c241f475942459c5e0074715803d048a011473390f31d66191471780c11d020074715803d0f7e0cf435f88ab215e38f488d88c11d51446e023865d00aa422433850f3a1e63ab44198e771c5e0304740801d1c56446c3df86bf057a098c88a511b807a091288ac0451cce38ac01e9115040920ce71780c11d020114733801d1c5600f407682691066016c75987bf0d7e411c88ac2030ca20c5c7548e3d08ce444a879c45d1c5e0074715803d01de016c3e090f31d66011c3298f0f099a3aa480c8e9b20df18ac83750f39c5e00740228e671c5600f4077805b067a22ac322845f0ce10306717801d008a399c0608eb30c8a118426287c1067a3c3c45584b71d36438e3388e478c22186430a8e5d1d7200dc7e248998c722262419c0451cce0074715803d01da154c4504279867a016a060c01d1c5600f4060827900c1030613c80470f7e1afc3e08f0f008a399c8718e5d0ca60d0400e8e2b007a37946f48e471d52194426682051d5a098c06086bd0f56181408990f31066189474d4e47803a4454308862b1c8d445602386530cf61ccc2328eb920463a6a871c0470ca60074715803d0c5a445439a87331d763ae429280eb00ba1f043e28f0f1e56408c2b88e9b0bce43cc7564e47a0323a6a463c62305ca016c3ffc7fb03dd0a1e0199132808b01147598e2b050e3a6c31580470cbe19ec192c46508d2438a143ce2b064a39dc076803d00420a1c75c805b0f823c3c22b9022850f011475982870e66062a3c8c0210a26115c2054287808e197c029828704291b3e36782d086630f941a4432f88ca1ffa143c3251cee01147598e511d02014c71580ed007a37ac6f38311050e0cc472e88c700320cba198c03d003e0cbe02d87c510760d12143c32f0662011c32f8deb1bce1e441c18287207d1e460b28311064a39dc0228eb31c5603b401e87911d36008402d87c51076446a3c8c36905a601147598e511d02014c6f58de70c56452c72e82e105be3ae471780350a5e417400b902f0845011671583251cee03b4023865f1c8e01943df87c51076454c109821504c60c440228e3d1cc21e4282ec02d20b901160db8044a2a7391c1928e771c5603b403287bf1f06015c0298ea91c7a44c6321885aa2133c3c00d90b10f9e07dc0fd822f006e021c74d86170816049c3d550b18c2218e431b90b11d35391e023865f1c8d44160198637060607ea86fc031083942b602f833d1156401227fc10709fd42a630c8022a0ff18e401b8422a057017c813c33d21593f7641282a69f63190c226801f07e318640ad422d8d1208b2192c04704fa197c71583251d6640ac005805700a608447548fb107e21f1441d8fdd0d7a037434483d3204e0d4c740502786220d0419c834706ce0b141ee81fb056e0af412f810521bd3f7644e80469f6310f422091310cf50c96023865f1c560c941f88e47887a113483f8ea887e300f409d8e1b07e2397400f915287e3093401781f90c723a6c193c02100c10c96023827d0cbe37ac6f383251cba084c108800b01ba1af41e986050d1207e40fd824b1f610c96023865f0c320c9c75480572112011c13e865f0c32007c3e08f3503de0b4c1928e81106e3ae41938ea91c8a015c3e28f2b008e10ec35e80dd0a7618343028e470ada144c3c986fe864f0cf4455844d1fdd0c963e08f35003e3d54117804704fa197c6f58de704220c9c19286bd056e1a241f883829e7b186431f8f3d00453ad67ee813a84a309ec128413b803600f48544047808e04ec0008e1b05df03cc032404782763ad402382ef1d653f1617c81fa913300dc2104285803618fc07b815b9fba017a09dc04708c23aca000c0471d66118409d8ea9113200fc0208e3d1cce426c09d8ea9113201047338665007a38ac01f8e3d0076011c759815b1cba18640008eb50c7e)) (q (ReplayFast.packedGroup 6 0x1040fd800d006e3a6c3998eb9107204b20eec10f124d06f608b818c825b149c8504117800e3acc31680470ca6030402280bf1cce0104019913303f6045c17882fd023204b43df831500c104b608c8047008a02fc7338651008237ac6f386bf1f063d3410284290622098c29d817f037a40fc1c14007825a001c7178033220a0bdc75c81fb0c2a0772003c12d008e011405f8e670ca2010400e80610f821efc35f8f83040a10a4131800705f23ae430a88c0800f172400e8f0f216203040238045017e399c02080b70d5a37946f481fb001a00dc01780d91d36386c0708617081640048848505000e0c4a096c047008a02fc7338651018201046f58de7022e0c94717801d00c2230c3e087bf067a098c78787d50d7e3e0c45590b11e9a10a4188853b214a3ae419d86171d3600dc0fd81f905a60bcc17f812d002a0cbc0de817e825b00740228deb1bce037c7a281bd02220e0c0968247033e386a19dc117064a38bc00e88c0865f00340398f4303f50c960608045220a046475c861511820c56010801b1d36386c0368f4483bb18e474d80211181030602280511d520304759844d008e02fc7338651009a38f40ee826f00c90c4e78780410042185c3d5840b081211ec2cf84dd04e31ee442341dd808e011405f8e6700a23aa43288041009a38f40608eb3089a0774406820504c6038406d81b504e2000c2a188c884e31134328804100c209be3df8f8310b50776433885a822f011c02280bf1cce38f445b8e808183011c02280bf1cce0144754804d1c7a002c31681fb05a603047408895062e3dd2060c00b0c5a0d640fd40bf809e237a043c6450ce101161388e2b007a030474d8021226a017c19e88ab008a021c8028eb2810f38ac01e827101823a6c010913500be021c3e08f0f017d011604382711c5600f40608e9b004244d402f87c11e1e011473386451d6602fe0109120810f0114043831103ba0cea043c087031604640a78e8104e238ac01e80c11d36008489a805f0f823c3c0228e6720463ae424b83250f220cbc0ee8315062602fc89a82711c5600f40608e9b0042017c3e187f70f823c3c8118eb9092e021c08c8791064a0cbc0228e67067a22ac2448eb30f8a3cac3df86bf0ca20804754911500aa3ab42f481df0ade06d429d817e817f011473380c11d3609c4715803d004244d402f833d1156122475987c11e1e408c75c8497081614543e187f70f7e1afc04381251bca37a4102826f017e17ac88e40bf83be078c05f83df022d12263228f7683bb021c1388e2b007a030474d8021226a017c3e08f0f20463ae424b8791064a04640ee87bf0d7e01147338f4d040641848558ea904c639dc7598055057a0d1c7988108868f00b47d4814c865f021c0ce84890299077602381dd07920f3406e4325892e09c4715803d01823a6c010913500be1f0479a832f010d07761ee82711c5600f40608e9b004244d402f87c30fee1f0479a8f0f010e07741928347023217840f1819d20463ae424b879109120534197c2d3065d12260608e9b004209c4715803d226a017c3e08f0f08123cd40438033005a397470d808503d9077674082711c5600f40608e9b004244d402f87bf0d7e011473381dd1cee043413488a1222a3aca0eece8107ba12240228e671c560ac40ee8e3d067606fc18b81b7143d07761388e2b007a030474d8021226a017c3e187f70f823cd478780870232408c75c8497220a10243c88e5d03da07bc169814d005a386c04281dd018626a2244c047073e0fe41fa82b10f3203721a3c087226a0c9408c814f1d020f741388e2b007a030474d802100be1f1441d87c30fee1f0478790231d72125c2058409068e1214244819d03c617a427e8eac892f030474d80870c4a441472e4489808a399c189831501823a6c28a851304e238ac01e8021226a017c3e2883b0f823cd404381251bca37a41a482d3029a00cc0168e5d1c3607b4118823b00ce045e3e981170f550cbe0f783031cb90c9674080451cce38ac71e833b037e0c5c0db890a84e303043eb424582a21eaa08ac619003e191401e87c10f7e3cd435f8f5503de2284803820705860e3c137827101cb0824408823e8183030470d8e2b022a3acc8408ead01de117407241159c56118407580e580ca01147338e2b007a1efc19e86bf11560914759864508c203941038e47022a3a02122c7c51e56030470d8087006a38ac02386530c564204756845d099a3aa423284210a263ccc21940e5867a22ac0228e670c8a118433840c1810e00d40228e671c560304759864501ca226c75c861508c23ad2072c0451cce030475986451c5610f409d87bf0d7e00f4103833d115604540728e8082b3182c7ef4115808a399c3228087006a0c5c71e86710232184430c86151cba3ae4181852f03fa41fc054814c81cb01147338e2b01823acc322813b067a22ac87140c19c560c94315907d008d021e0228e671c5600f4717801d01823a0407280e100b61f040ac8f0f1c7a021c2fd86510c8a3aa475980552276022600e84572031021e715803d008a399c717801d01823a0407280e100b61f1479587bf0d7e1f043ea8f0f208e08141038e7704de09c418980891d66021c74d82451d5a114c87b9019213a39743088495022a386c171c02f03f1091600e81051c36067c17182451d710b8e29382e30265) (q (ReplayFast.packedGroup 6 0xd8e3d1883285bb0e5c34885a50e8a064404284a310d621cc10487e905ba069216dc3970d2216943a28477115a0d8c04284a310d6225416d820886c722b44f28a17139e269416185cf0d66030c1b1887109b922b60c881931349226e2d588330b0214c244ac3970d221d14435887310320904042852713ca064c161820886bb0e5c34885a50e8a138c2d8839f036201e40808105094621cc437884b1032235c3af88930f0e0fec1d883c901ba22541ae82db04812256544821906c608fc6ed826d18f9206e2ea85f4894314c429a8401024a206c250481f903e0f342eb879b0f0229f427b84f909c61c4c419883f157a11dc2cf87d316ce276c5bd8b73080606443a286910b92141489f849c8fa7167c1c787d30d221b7c3af88d711b221bc3dd849d10ce100c4ff47d38b3e2f8450a8403010a219c3e9849e90cf0e3c2cf8085108f04ac0d2483f97b22fb42b38be69073033c7cc48338b5617d240fc79b079a16c41cf81b1020a0fea40dc7d303491f5e40f887a8fa721bc3f247cd909623623d3c4830b251e4646b886f09451de604e81b08d93095c11286a08c0314d429885e5806a3f4a23dc60d0d4107d601981f486a311ec1a88f708adf0f140dd8771029e1c0419c4527945e02144d2449781ba2df458e8add16f6030c35986911c5111ee1e381031f3228943d18105096626bc158847b092d147e0618b4a892f13dc55c82b314fa13dc15983c706a20fe41d086a7020a040c24b44cf8d222b1a263c62d03ed12ce2d88f06892f2b1c244c0850d2237fa23dc0c3151111e62d881b087bf015421a434f86b6062a19dc3c7069e0fe2197c041089619440308f930851008e3128022864b20dc17084b2862700f4076805a85fb19343fd8064835300b40a681950352164a179c0f900bd08ee328820483c7008c07a8fa083c3046c168406b88f601ac3d3887b0aea0d8c26e85e507c207820d3c04d0ef205fa0d0c619003e1f043df8f350d7e3d540f79007071e08640224047803e03d47d090a8808b19140209007064a081a003c045016e011c3568de51bd202fc7338041000e397400f82f3034201440f1805f0f821efc79a86bf034e0bf473b90591c360c4c75986450c323d54803820703de08ec118832585860eec18ac275103a1f32189c047008a06840d3805105fa39dc82c8e1b05e602fc7338041000e397400f81e300be1f0478780c108ce119489c8eac85fb0bcc0238045017e399c02080071cba007c0f1805f0f823cd40d080c105fa386c01190a90c4a3acc2328e9a85fb069c1798047008a02fc7338041000e397400f81e300be1f1479581a100a2197421d853b00da0364080904d1d590a3632290da834f0bcc0238045017e399c02080071cba007c0f1805f0f7e1afc3e08f351e1e068406080511bd6379c1318283051a0a2480382051cee3acc2fd802308ca07b40f78e1b1d3608bc169806d011210242058e2f090a144c01680b3015e069c401834683c7011c02281a101820bcc0038e5d003e02fc733804101c2078c75683ed08c63acc74d81bd1c5e0bf41318283200e39dc40380f51e1e3cd470d802d22450bf602281a101c2014406c806d01e6386a0f1c04500a2011c07b80fd2192386a0d0cea903c6011c02280bf1cce194417980071cba007c02080b70d5a37946f482fd01c2017c3e087bf067a1f2479a86bf1f0622ac0f681ef1e9a0814214885b071e0b0c13183bb0432172429e87d30f9620d440d832304ea20dc11a86711d721b2470d8eb30e5e1804080847903410bf675481e3008e011405f8e6705e6001c72e801f00820c4c17e8eb3062a017c19e88ab1fdd0c560f18047008a02fc733865105e60c9481d42fd808e01140f182fd05e6001c72e801f017e399c0208de51bd211a474d8315064a1efc0304325808e011405f8e670ca20bcc02086bf1f06081442d82631c7a03e4079804d1cee416470d43158ca2007c020805f0f821efc7878f350d7e3e0c204840b03da07bc7a68205085211dc282851f071e0b0c1dd82190b9222b2189cea903c6011c02280bf1cce194417980071cba007c0208de51bd23ab407d805f1f4a132426387c10f7e3cd435f8f8303de3d341028429071e0b0c13183bb043214f42f4836301b624ac42185951f8d078e17e80071cba189430c8e9b1d6611a475680fb05fa001c72e86191d66189474d84691d5a011c3118eb90e5e011405f8e670ca20bcc00f804100be132426387bf0d7e3e0c7a68205085243c413183bb0a7a06861798047008a02fc7338041000e397400f805f0f861fdc7568ebb0bce06842fb8aa107ce447a0d0c0451c7a013405b8de51bd20f741898e1b03c2078c0dd81a120850c4e022806d01be06d40f042ff8bae1e0217ecab105e70114023843d0182112c75440c180a22cd2003c0470182001c21e8b351d52113475981178ca63d62003c1171c5e441475c8047008a02fc7338041000e3aa40608b3505e63acc30a8645006619c44528f0f20ae3a6c31c81fb05ee1cf2179c4651d360bc6010883f2045045e06080071d52011c32e8045087614ec05f8e670082007408b8e9b00c2148c7ab41bd803a428c7cf84b6822f03040038ea9008e1974022843b0a762cd405f8e670082118c75690a3209e1f12003c1bd06b206f408b8e2f003a001c759862d0182011c02280bf1cce) (ReplayFast.packedGroup 6 0x7028bcc5dd02da070a8bbc29f22eb0f0c3598ecc82f30f440bc81bea2e716242c1855ca2e323dc0e6890c933f075c0e8899ea2df1a0c241516d875a1d9a8b5c5a50f223f827efc5bd1fbd44fe2de913ea2d304fc185515f87120a748af51678c5e1a8c30686fea2cb18dc0fe51538b7a454a8b1c3d7052f1c4c2ed878085270a5c1b88292a2c3050445d50c3874a430a8afc219047d45762828844a2b70504299515982e2062a8abc5d70f2e0f5c3c151558b623b6a8a9c13f227d452e3ce85f6a27f0eb475e4efd875a3be425a8efca277027c0d65139879a1e6c87950af8b5e42ba45ac219053e22d289ac13f031944ce1fe912387920ae2890c35b223f1e7c1fc511d87920e7c88dc35b0f460fe288ac35b207d42ae2e983c50e0a42aa884c5b10f364362879c39b2141083e027820ea1c70f142e98772a1b3175c2fa50c987920ac41fa50c3827e06aa3ebc63303f109d613a87d709b940ee1e4903aa17f0e5443386df0fd2236c7f050b18186388a857c7a11e211b463688510a157055c3ba8ec3037542861ab83f8a133014c107504f8c6607da826c2d90349410e2d5881aa07f0e7c1fc4f09813e3c2281dc2b11d813f8634885a50ebd3f7e1d68f109f97175c3cb85f4912716944494fa5875a06ba7d0c72b0abd3e4e36f8894894711dc2514f758f3a207a7b8c62f20c922361058fe08f631ec44464f5787721dc27a1c3c721b13bde1c986df0eb537ae1ce8deb06a13b6627b85ad0be53aee04c808f002d3ae62c184c09d6b1304759c4bd1d5b18c42104ea987d63b743ae4e9b87561e742d787669d0311dc24e4e77828e14d272ec5b11cb9399e2eb87950be939763f38ebd005a024c09a8016912b0e4c44a875a9c8f18d420f4e3d809e0a52717c3a91c5d142e28581229c5f16c43bc4e2b86b60fd246fc5d111bd38a612e82571c3718cc0fd4e17879a1e641ce835b07f137ae77c85bd04a63c426f4c13f06110d761ce82ad06b9379604e8ef89bb702740d54c7d838a17da5f0c5af10352a8682a84c093cb051c184492b809e005a23dc60708f5242e27d85f691bf030c0dd47f18fe21372466c65b218523262ec8ed289431d1c38282c3094120e61ea883890f719842194549818617443a386b309ba21d443d87b910821fd447281bb0a921dd245bc5cf08ee210a0e2c7a3038922b63598772838b07141598350912b3bdc17548718d662a22421c77310ee1372414c30d0a3f0ddc12c44b38a0e14c2244c37104b107163d181c48467052c75e41c584660e6c27b81c50b5613e42fa858106ae0fe41b786f9060e3ce429841c584660e6c24f84f7096616c42d786a7105207141ab83fd07f2040c08283cd01ba12244218b15142a147c536484389f213dc119839b093e12cc2d885af105207141ab83fd020604141fc86a7079a122406e836f0aee15e40c68843028617fc18386f70e4a19ec32b85591129210e27c84f70466138c1cd849f096616c42d78829038a0d5c1fe8103020a0fe43a086d90d4e0f3424480dd0b2a29f434883970ebe235c437847710e2127459f8403166d12262448c0e838b0f2c0e2810307f520fe3488a14905313dc55c44b389ee13e440d883f04660e6c24f8829115a2c541ab83fd07f2040c08283cb079a12cc5368c0f01ba285428fc51f1086021470048ad903613dc27c82330736127c41486a706ae0ff41fc8103020a0f2c1e684b301ba122444ac895160e2cfc3488870912b22543488afd0ace2c2a44ac8711686159c59b48718d6638a470b80c30a4d12265378b17169a285c061848890871acc5a548298736207e37987668ed3210c473435186b60ff2119c2330b5e1e841d087671e2218bc27b86a50ed20d44306860910361c8427c867b0fc70d6c39f47d38de21d9a250cfcb0ee9127e158835d87920fea119c4f704662ae216dc5b1213108ce40f8a7d09ee1a9c1a8847705b62ea45bd8c0f05860e3c2e78233142a16c41cf81b11d7a0404082812506ba20a43d1838f181e0fec1fe83c907960d045a580dd14da0b9c35980c31c4608dc714435d877e1d1c3d183fb07920f2c5a58a6d0432064c104423386a22ea41df8747071e13e42718191033a169c04287d3180216ac1ae84a3093e100411987df034a049429985030b02141c42085f5180e23843c384978e0a1dc2119c5ab03220d445d483bf0e8e0e3c16188450412140c11985330a62049436c81a50fc60bb21aec5ab03220e3c1a88ba9058613e443588731d8a211410487e90a0608640d28b4b024a0ac429a85330c6a39040838185016e033c0a781bb14d90b6e23b881f14fa138c3a285a50d220e5c16d8b7d0b9e0d744ed8191010a128c435887310de21143f488d70a0606943af851d0db22dbc2d584a086bb29f440f82db0d22169423b84f70d4e138c2d8839f036201e40808105094621bc46b88930f0e0fec1e483cb092e28fa16dc3970d22169423b84f70d4e0d4427c84e306ba1f4c16d875f119e235446b882d10de128c24e80850802279450b8a0905860efc3d185ab072e1d1441985810bb214cc4568125041208c417642db85b60ac416ec35b1ee10b6e36c83970d22169416d8219139e2cfc3d180850b5620cc2c084a085b70e5c34885a508ee0b6c16e8085094621cc3f48819034a0b9412042dd93ca0eec4e742db88ee0b6c2ec82dd1412))))) (q (q (q (ReplayFast.packedGroup 6 0x115c36291ab0ca6196432b86551a0a0a4469c8d5100822f5c7cacf951e4146ae69a84570c4e19ec2338d39008646748d0c0f300b9467622b87c10f7e3c3c7c190571e4235343928d50a3271c2c8ce86d68dc3135c63246c582b634d422b8019000a189c6188d3d1f0212548c991a10d02183c35086c50eaa1b946a686210dc1468669a862706f216346a491a10e5e1ca46a686d71aa2188481186c70c1e191c42a867d0f51468669e85870afe355c2f8919b8bce2fc28c9c6572336464c69c519b86fa0dcc0cd81970ca6196414880dea32f34e42658d3c82b700141be836b006e095c0ad51939a7a13346324bd78336065c07080e301aa31920adcbd702b53cf62a0832e97af189c208846908ca34f469c84cb20ca35220adc0350afe16340ad84af1eb627f635386f10a69056e69e80e788ba2ac2002d19f000a3514618815b1a6a27f421e844b08c2039a4fec03719ba46f478a415b800a30c46a2919f003216440ca857f0b1a100430e849b0986056c11e8cdd0066324c29984570112148c42f8a0117ae1f2403f805d0086010401f8d391a0a32ec78b842b02e60852073c0e71a81056e2bf85910802130c0028c311a8a0dac1be825d2365039e7978d38800b056c1b5837d04ba467c0738d831892006479e8cf3006632ac0028dc908b227f48c98afb1bb9464e8d3828b2382347257dc63f0e3d27f60ad836b06fa09748cf80e71b0600646248f3d19e600cc0028dc908b232ac63f84b7807a06f2002cd83000a10f42208f2f1b3d00166c18f3d19e618b465584b70f821efc3e28f0f0faa1afc41d812d1bc200144fe8d9f15f6347432c81f7231a08541698d691cb30c441a24afb8336065c328889f233527f66558d83032a15fc2c68533213a148c24a8db508ce2bec04289fc800b18b400281f705a6396279ec0f50046200419e8f3d1b92464c6cf80430882017a79ec02310020cf407a84590276017c79e8c7f008237748d3828b1a39464e01188011e6e0cf4845813b202631fc1f68db481cf312400c8037006a465c6798cab01ce12da8c1c03f00b512de1778313089611742308c7f1b3e36d41f68dc881cf31243e08f3503da42a40f586231b9235a43998de08117019c073808a82b7056c8cf80192356464c61e865d2306311430984b723923cd421b88a5087a19ca25bc0190332066c7a280331872308422c84b710be1f248c7518382b646ac8c98c3d0cba467c2c881990afe066c79884c123863d140198c392342308421d91830a462f9a8e1d1ab188203f48cf8019232e30a430f91c90ffa2004412833d054e098c8d38313183d464e8d5815b233e470c60f844b003203b4021805f0f823c3c79a91931852187c8e451938332066c7a28033232547268cb81ed1851471e021819b032e037c1458c2d238b19448d251c3a32a010c00c91a704c60a2c61686510aa608128e0c0410c8a46928dfc43d08be03046cd51bd900246e619e82eea363112c22e8d96a35708e41b5837d04ba29f287ac19b032e0a2c06f4823a136416c13cc55d1e2d056e1be837321ea0a4414a8263233e006413c919702b6187c0f687fd104a0a9c1be8373232a0a5213cc37d06e643d41488295233e066c0cb827901c2035a13cc033033606647a282630032208c8d891ab04720a9c13c8826a35730e422091aaa363066c0cc8f452362017a411c19b03323d14411806523631f043e18f0f104a0a9c11c91939872308430e80889047010c21e91ab1046464c6d151ab887a464c61e482384720a9c41188af0fb635dc8c9c665061d056e00c85910b0e15fc2c69197185203d40ad82a7104e0cf4177805b087a010c8dc50f5a32643d41b5837d04ba467c8d89197235546ee41283e3055546e6187902882b718f4332865919ce33bc0218613089a056a8d5c19b032e29cc13680df18bd43d68d5836b06fa09748cf91932362465c78a87fd116220948da87db0336065c87a80df18d943d607a9197233e00d40cd819701be0dac1be825d032a316c08390f4a36f469c08351ab86d60df412e919f232646c48cb836b06fa09740cd8197235629ca8dac26d01ce0a9a8d8d197189a16440ca857f134e46c465780350986361c8d9c49b14f146c60cf8c4ca35f037c6425193a33e0dac1be825d0b2206640ca857f03363d1401984c32326361c6268caf093608e40cf89b8a327066c0cc8f45233e00cc1b5837d04ba46c461c8c210c3a46bc61682130c7a19648c98c44a36308e453e51af84d6192c0208205100e46b67878088a35709b406f8c1ea32f46ac8cb8c48a35708d411c8cf2a35346a413682691a4146a62c885870afe1634630826b1909469e0cd819701bd46960cd819701be3bec13180e12255468e7d3805ea343468424c849318714686620849b1af5467e0cc819b002d46763978780a33708148228c7ea33343847aa5197846e30a28cac0e11df5464e0cd81991e8a30e400c84590cde4646455833d231f066c0cb80650626038406b8c1e8f5f15043d7903c933f076c4cf518d85f207da8c5c6310c5e14c28c4c7530d0e164a8c3cef9005a44fa0bdc17502f6005a8c2c5c70e8e06442ce8840a307141c2995165860645928c0c22705291bf62cc84a28ddb1bb437e860ea2ef086405e917682fb0f442ee817d038545fe239846b0cae10ea8bec3d102d606fa8bdc5dd02da) (ReplayFast.packedGroup 6 0x37344048d7f1e8a095c67782351236042c8df81e30bf64692404c04101ea006c24a845300be1f043df8f0f0d7e10242fd889f040a476c63c471d808203d400d8199033609ac8128809101a209419e82a700be08d42298cef1e8a35fa154cdf102b61c741548c451b9a29fc4998cd31a2e010481288071e6a467c01a80331afe008c6774cd381ea06640cd8665002e00d40198d7f19de008c400833d19a631e45f88f23887a0192669d089027524ce53f8df10552056c62280f50e3a37341be819906d60dcc0cd8cd317e20a5463c826d1e463d1412b8cef046a041c4994f239be20aa453f871d19a62fc46228c791b9a35fc7a88f231a2d3d4601e845702613cce083891c99a7329c2bf858d08c614cc0ad8c45087a118c6bf852301ea01943e28f2b087a37340ad8cd3234e31e41368a8499a70df41b982910cca3ccc21d4a7f9be20aa40ad8c4501ea06640cd8d9b008629fc1318cd31e8a005c6778035046a329c225908d2145334e6cd8d7f0882478a53fcdf105521c746e6819b032e135c06f8c788553056c669837d0e3a0dcc14a82a90cb226a68d48a8885533d440ad8cd323aa0df438e8373052a066c0cc836b0552095c7a284ff000a189c0ca857f0b1a443c10991a9002e07c40198533236e01044d48a7f00be2a143df812b0d7e32bc8968c5aa36f3484687911189ae31827a8c19b03320dac1be82a904ae3d140028627087a44448704cd386d60df415482570e3a0dcc669843d1cae37de14891a699a70fb40cd819906d60df415482571e8a13fc38e815b06e603e48d382911ea2334c0218d771b4e415c42f87c900c9334e17987bf1f06334c6c38d770c9240f442d8d8f0aaa3302669c2f30f7e3e0c3e08f0f20ae369c82b903d1bda37dc324855510b6334a7a8c73313fb44140c644ff8036008461c42a982b603e438e800513fa0aa47a8837d06e613fc8f4829489ff1c740ad91b7234e13fa7a8c4f523ca3d428a0c29d127d3d460ad91d506fa0dcc14a84ff929e3d448d442a9800a0dac2bf86a705521d9c39a84fea0972cbc51a85018396273a27fc2a923c20014154819b0332005c00c89fd02b6140421e84ff1852338c67d82ef1f3e415a27fc0f909fd14061b582a9000a27f4353857f0ece1e748f481070a0113fe23391ed00ca1f0479a88371b16008c62842a983360664002801700321a9c4fe871d02b60df41b981970ec213fc21e846723d6469c131829123ba1ccc8f680d7087a038427c80650f86412c41282a91851412e3e188252282412c62c51418f8620948a051ed986a35746ac8ce1008618940f151eb820e161c00286a70ec215fc2fa84fc89ff0014353876113fa161c2bf91e90bea13fa8f4c3ed21c22ac24fec6270afe163425784690bca27f420d51e7852a084a8f2c4f51df547861b58379098e467c0198308a3bb0dac1bc8659098e467c10a86f30066398e1a683088d831b04102471d800a1a0438e91dd1cc5477e00f801b1851477631386a30ca60dac2c383730afe1ae43c987670e4a1e02731c0050e3a47246f8815b188a35fc00d80f51cc633bc011862510020cf48ee81e30276010463c90f51a2d477621e8441166a366a731d1dd23be18f432e865f1cc6345c02f87bf234a41d28efc6810c6641948ef91e1007a43d463c51e18c66419424291c91afe017c3e08f0f081218846e89165213a329a8b2c03322c9477e8ef8ab0a0eb1afc44f8c788e3b00146f8815b06fa0dac12b9075188a1a0431991dd033606647a280f50036478438e91e388de2ac238ec65b0876183c38e86b8a3c3066c0cc8f451afe18cc340858706e615fc1bc858d1baa3e546cd865d166a005c30786b900661b5c3c08533194e1d8429186a109ea24a27cac0431f29473e32986b8a0eb194c00286810b0e0dcc83a91cf0b1a194c1b5837d04ae0014319868106f21cbc36b860ea3bf0df41b9819b032e13d435e80d7051d41d6002868106d60df412b86330ca641d28eec19b03323d1421e8b3521c3115c2258d76a153116422f8d7a9be311846f84f278b22161c2bf858d2052368c31f861921c242a25f8c37d06e6066c0cb80df1e4e0c3a293c4d718d90aa60ca8197054e0aa45f8822f010a149c0e98a12a39318c48e451db84c6469a8eccd771f62338a8ebc0fd01ea31027d8c0431f61475607680f5183d474e0878efa97e306540cb8a0514ae07345f851d1809620128e7c7810d71464620880169be337c48c891cd187146460ad819903363d148e68c29003e464433951cda04e0bba8e4c4af20c93dde03282ef01fa31026f8cf7702b534a66f8865f0cb634a26f8cdf10cc634828d5c0430851463e181814c9eef19cc455833d0f8f0084177918e82b70014618815b1a824724698801b08c20bbc3e0833d1e1e3cd445591ab1a6a185c8118f772366353431e863f1aa218bc36587c71a9146ae0cc819b2356005a8e4d19f02b6350461885870b1a4724682905b1aa247342ae91cf087a11244698d38a39f46f48dc91b2a39b06642c3858d032e0ca40bf909b0ab1472e69a8d3d17af18c45eb51c988c219148de8c310ce246e68dc88aaa387416c2ae843aa383182435251bd8c2e186469a803719b946ce3208670a35700dc01a8cdd1ef2324a5ebc4af083d056e0cd819902b6005a362c04300c1056e0028c3106fa0dcc00c815b1a6a)) (q (ReplayFast.packedGroup 6 0x17cc2f48912818b00f42688ddd099a367c02a8f5f0cba10dc003843d0c9e44a409d40098fa21afc10180c502a200224a4c269129137c602891a69bdb002c06f4dbd8336065c02780de9b4f42a48568d7a9ae734f46dc90251a2535b66d18d6599a20cbc6904cd38b520e643ae4c399a82113469c4c2995f229e25b2c05722152be62688a7f899a368a411c057104529e62c885870afe163463a8c85099631c253bc197120e16441be858706e615fc2c68295123a030c6328c75190a46a4265805718e127ee1f28c58904f34746678d9f1ad236d4328844720911f3e7dd83fe8e0f09ac38390248ef71124558471d8cba3e22197c543065d188607c80f318610cae67b84d718bd07ae0f58d768553311411a8cee824f049c61c41dd99b209a462f415d99b22284677415b86fa0dcc6fb4127846a338a045c4cd18d901ee1be83730336065c154815d00f6365c0938db901160a4406f84d718e9022e0ad82a91be205740458659024e0df41b9821323a60a52093c127000a1a040ad8df10552057404586530d7a01ec6cb80430ef60df41b981dd051e471468941dd800a056c6f882a902ba022c1be836b0656077412b432b8d02189c19586a2824f0aa40ae91b080f71dec03d815b1be20aa40ae808b000a139409387cf092a30f4310871c8f9f35dc02184cb099a361c63686810ca61af414591c51a15049e03d877b09ca056c15491d7090a37c40ae808b000a16441be819906d6161c2bf858d03363d1412b90210e3a1f3c8148da3046a049c413833d1eed1f3e2c885870afe16340cd81970086132c2668cf7190a08d406f805f04c6423238ec71d18791dee0cc819b23be3d1427f407b855205748d8807a824f066c0cb91b5054e4114638407b82b60aa46f8815d011601ec0938c3c8e3b132c62641278332066c0938c291e8a13fc2658c4d0c4313348e38c1e824f010c002862706fa0dac0f2801f04ae132c62686810d460cac61684cd0ca2469460f407b855201ec093836b06fa079412b8199033629e453b91911f01049e0ad82a91be2057404580050b220df41b585870afe163431082572052006c31384cb19ee1a04351832b024d1886154815d0b2206642bf819b1e8a12f40cd81991e8a11ac55444078b220df42c383730afe16340cd8197052246ba0eec19b03323d140ee41eb8996361a0eec46b1cad049e021840680f707ac3e0815b046a08bc00d82a9000a37c40ae808b0c4e077409384cb00f633dc34086a30656101e66c84cd0ca2469462f432b86d615fc1bc858d1ea23eb203dc4cb1e1e08bc00d8591033206542bf819b1e8a12f48108d87081218846f6916500f632ba093cf0f046a08bc2c88199032a15fc0cd8ce71e8a12f46bb84090c42369c8b28c9f00f726b403d812683bb056c15491d702ba16440cc857f0336010c6738f45097a07720f5c15b05523dda0c4ccf71ada0a1c657408b8b2206640ca857f033631146d88d9b0036475c22380430312022c11a8cef1e8a12f42368d7f13f601ec00b8033194e049c3e0805e824f3c3c3d58127080d022e6228db11b36475c0c48043088e006c2c88199032a15fc0cd808b19de3d1425e846d1afe27ec57c8017006607c46538b65025601747cf84068117062402184470036066c0cb84cb00be078c6e687c10bf61f3c0458c79234a037c1458d168313010c223801b0332066c0cb84951afe3d14677823500be1f0c41284cd0ef631e20aec2a91be2056c0cc819b0e3a005c00c8189188a36c48eb8a7f1e8a00d46778ca7046a11747bb87c10f863cd441281eb054e35941318e4506220ca41958ccb1baa15140ae4a7f82b637c415481891afe066c0cc8017003231146d887c719de00cc653849508a6334c7bb49338dca1d9a3e3c45314fd062638e82a90b0e163479f81892136416c2ae917f1e8d062684581888557115c22e8d7a8313056c15491d70b2215fc79f84bd06d6161c1b9818907ee17c43e382ab1ac235646b9849523350aae03281950f8620944998dc507ca0aaa499c7c3104a065415583e51266364a155c9f51772021415547c78afe161c2f88c41186a31641f285e71795062679f819b0332005c00c815b031230e43e387c11e1e408c3978c5083133cfc0cd8199002e0064154815b031235ec3e387c11e1e408c3978dbc8313056c15485910afe3cfc25e819b03321c7400b8019000a24cc6ac8f770f823cd484480331e1a062478b508986fa0dac12b8ce30d4e20dc3b08d8a9267125455c418982e6062248dc62706f21634340860f0e661cb436b471d82b60aa48eb871d0cae001431385910afe24cc61680412112246c25e84ff1872017c3e087bf1e1e1afc8128c4d0d021a84811860f0dca314284ec05f1f4e4092844c9330552117462049338e3a422c49945538082154c812493382b60aa48eb871d0cae0014313859106d615fc1bc858d123612f449986810d42183c7a8c6e50dae1ca43b34933803606640cd8933002e00cc7a8804100be1f043df8f0f0d7e40946dc8d87223232ba7a8c9330336066400b80331a26342c647849500ca334e3e08f0f213924ce00d89331a26342c66c8a7f80463c1480949338036010402f87c10f7e3cd435f902519ee008c6c3491b9e7e1c72404c65720dd1c7621282a91be2056c1be819906d6066c6228db11a2e006c07a80410e3a) (q (ReplayFast.packedGroup 6 0x3e0c82b8f2100d100062438d8300ba33cc01580e9087a0014030805d19e600046da80e908ce37242438d830c4a10f43e0833d1e1e22ac82b91b31bc2379c7af87270315038e0818efa800b038c65580011b6a00ec020803d1a3a31fc0948efb005a040c00240e380ba33cc0008db501d2119c6e484871b061894015843d203206f442f803b007a1f2463f919500c901762438d8301d210f40008db50922002c00c802f00660014655851b1b3e119c6e4885301c6217c3e484c500ba347401e910b04f631fa071c491001600bc62480e101c606e228dc491008600bc624801901d210f48d0849101d21094243846f1b0600cc65585230086006421e87c11e1e04b42f18de08923146c88280e9087a12446e480011b6a119c6cf80430a3632ac2438d830a46178e39287af000d146e2488dc901d200046da84671b3e10f42438d831bc2415c42f87c900860c9a248c4871b06185c074843d033206540cd8021002e00ec0de8cab00c21f04787840b20ae144c8c78de08627098c189448781d210f40008db506fa06641b58195033611a42318dc91b3e190c2438c49096204ec01880b301c204040828c7f1a8a09647a280650f7e1afc7c188a110b634740298cce890f00046da80e90922121c6798639006e006c2318d9f008611a46e4843d00c20cf445588b31bc23f140c64491890e33cc01b80011b6a03a400d84631b3e010c2348dc9087a06640ca8061067a22ac4598de10a5e463a243c0011b6a03a400d84691b92186423188c11b3d03a60748ab1092231fc028848689232ac40748491199e01542434491832e06dc51244878896367a189c6bf0409002600487be85b3193c46541df84d20c5c7f3831283733bec63f40e981d237240d0c461156104ee01884b11f8503a60008db51e62367c03ec44b156101a66f087251bcd000622e806900fa3124018813b025234740008c7f007a03bc0748cf3003e30640c7805f225e04546ee8dc90cba41ba09dc001027504a60cc819b00ae005a034c0e919e6360c312802b09c615fc2c884bb000231fc03e8c491832063c0ca819b03420384229803d00be03143e087c3045e3c3c79a87f7016643bc20581ef005a1244243838f1956146c16c812b02521eac034810d0536039411f81b91022077c2f188448343138c6c1800118fe03a4679807d1892068411780ef08a600f4062c62500563e8a000c0e919e601f462484e30336065c0008d4501fe068411780c500a21f1c06a8d8304c60a0c13d802b0c4a377468e864b00821b040f640c58002351403e8c4901fe065c06288278506036a062c0c51b3d1f1e03e8c49006206640cd82fd80a2005a000c19903360004028801701d233cc03e8c4909c60df41b5829b04b206840708031005a360c65584530c4a0a1603291ad0f8100060748cf300fa3124271837d06d60a6c12c81a1003e03840cc819b1b3e111c55882850086017c68e87bf009e3e0c00b8031005a360c2368cab0c4a0bf46b48e51199e02fc82d901100010a1603e8c4909c60df4074836b053609640d08447156233cc00f80e10b2206542bf819b009619448d2805f00161efc19e80b30d7e3e0c45584bb152a0a346e441a18b2206542bf819b016202ac01884ba81d301f46248199033600bc00b82851b3e03a44ce8cce81d30a146cf80e900fa31240178195033606846a280ff049a02aa0d0c14f034234741428d9f0076117427180fd104e225c6f380651562068468e82851b3e11743e3865100761efc19e86bf1f0622ac54a8dc90e4e19bc30a8de08f8f26b43e38cce935b0a146cf899d809a03a23e3c07d189200bc271857f0b2212ec7e180e11b060a1401d845d0342053c4138ab108da18b43e381fa850b0154667805118fe00ec22e81a11a3a01f462484e306fa0dcc0cb8285049a35141478269143a2a0c2168a8702ae41820d0c1a1009e015c09dc13b18fd1f1e010828705f232ac6f0906d02590a160178591032a15fc0cd80b321ca12ea0d0c07d189200bc8cf40e9899a31fa062c4cb1bb901f603c80c518fe117403e8dbd1a3901f60d080f7018a31fc27185910afe01e42608199032a066c03e8f451b0612544d68017006603a203ec01b0082017c3df8f830d7e1f042c8857f00f213040ca819700a201346cf8ccf0ca23d34214815702a6288c4ce807d0f55068600d80f7018a30640c78cf30f8e372422f86191bee3474020828500be011c0d04df7818a31fc03c8dbd809e001413d8dbc8f8f031463f80790f8e3474725804f00f51f1e67987c71b061174020801b01ee031463f805f0f7e1afc7c18ab1152b065c2328d9f0ca23d348788429040a0c44667853b04c6069a3e3c01b01ee031463f84530f8e404c6a2885f1c961f2468e87d18082017a074c19f1955031603c80c501d201ec02b813a8403394432c85870b1a015c8e140e9818a03a413e8b65027713346cf40e989a23772062c45d02763e9c03380e9007a34742688ddd018a333c00d84e30b2215fc03c84c106e60de409d87c10f7e0cf47878009115613346cf865d0402081c801864f1b92001c396833520de2a5424a8d828403138c2c8857f00f2130418b8201063e35a4003872d1b9240046c187d121b633ca3e8c57f0b1a00dc31c907f04073f140fd82f70a69031668e80c501d202dc03c84e30b0e15fc0cb80c30212) (ReplayFast.packedGroup 6 0x3ec2179c02f0062002c03c85910b0e15fc2c6822f013203547878f351eaa40a467180f90e91035606a87c105e503560cd81970086010401e8d0f18e20a2c06a474b805e00b40188079032a02c4070874b0f8201923a5c0011e6a1d2c64d8ce30c3207bc35282e50c5e362a3a5cf0f0e92214c64f47498c2e063c021864300be1efc19e8f83115610a460c87490e961ea209dc001032a066c69c80430276135402f87c1067a3c3c79a88ab0cfa1ed405991bd1fdd1ed624284b5097234f47bd8d348cfb000411782551eaa337226ac195033619f209dc043000206540cd80e10276006401080ad097234d209dc0e1000206540cd813b015a03a40558485097234f411782551a6a3dec66e885f07e31ed47aa413b81c2190c60a8079031e0654018802f237a34d466e813b016208bc7aa87f910023e0c79b8429081211dc2e484e9229d04ee0188d350c86000425a8d3d111e4012093c0470002049c070813b1a72352402184d500320fc226acd4901d2465a1f8c643182a01e4000818f032a00c40178d3519ba132c69e84b5016208bc7aa87f910023e0c79b842909aa134c8a7413b81c200042c885870afe163407680fd02760fc46428db901d2002c77d43f18c8600040ca83f1150e3f0c0588019006200bc1178ce30c3243b21f8c643008601e40c781970042425430b88a511463c3c7c184090852121426a84d31f86453c0058fbd182104ee00081951b46365c25a80e9027602c400c802f1aee08bc67390951e763d52093c047024e288c44b8da30c7e0fc489b909487e300040cc819b1aee00c400b840700760fc244bc0790002063c0ca819b0086190c02f87c10f7e0cf47878f351f0622ac2148af9183a30e460c8d87112e12e47aa8c45845e02ca60cc5c90c86185c8818c19081130e660e85c90c8601e40c78031005e361c67b861721de440c60cc47722892be600084d7099642547d88a95006200bc8ec4a95950e06540cd86c1015a02cc080825500c52a1e25a84b91af5288e000819903360064010801f112e101c26b892b0d81101e2c881950b0e15fc2c6819b2052101c6bb4897832a066c6c3840719ed1b060ca819b18da101c62f467d803219f2189c1011df5049e023837d06e60a440938d391a92135c1898c648cfb008400f8d3519ba101e25c83fb84aa02ca189c197232e040406d41eb8082002c00c91a4824f049c020804700f2063c0f58c1d0626002c00c802f00be33dc08a8406862707ac60e804100f200040c7819503360c4c25a80e90166040412a8c8319ee007c08a805e862707ac6d18001032a066c7d88cf704aa02cc137cab1097211b20f5c041000206540cd9025100a1c1c4068617045e0cf402f8019016612d425c81eb1af5049e0238001032a066c6878d211f62336412a802f016612d42658d12808f000403d86210076011c093804f009a0c4c1fd867d0d8230b46878cb90036190c137805e8d8301ec093804f0626000402383fb0cfa013401d86210c8a1b0400d8c31187a30945118c4d23a2412430a8c350e4e3142360c07b009a00ec310805f0f7e1afc80386c104d634e41978cba8d8301ec027804d1ad919f603d803b0c4235046228d171b9a006c84e4313808e000418983fb8cfa112c3608d9a8627049c000868100f6013402780470076188418983fb187a343c662801b00be1efc35f9007202a098c02e8daa87f7188403d803b008e049c027804d00021a04189836b032a0dcc0cb88971446196c02e8fbb019a0fec7c5489780021a0400d805f0f7e1afc7c191311972401c131805d1f2a3352189cd9b188a345c665801b0ca2225c02f8dd50f7e0c4c02e4a23988a30946168c55089a225a465c9ad11960ffa4d6c58706e60de42c686d70ec21e02360c45f1b2e10f422c86c11aed267630b840891971a043bb86ba8f8f406c6e8467d9f5e30e42258d9b187a117c22c8d971aee472479341278c42041c49640478c4201ec0288047021624b2023c07b00ae19f41b9805106fa0a3c01d800b00021c7415481271a2e33646828c2d008e342a154c46317ad049e03d803b024e35246e68cf7189a361c023c459008d049e8ef8faf00f600ec31088bf101a0cf402f87c704e629cc465812708b20aa2465cd4108b234d245fc64b204a08141398c6490cb345c69090951a15204623186c08faf115c6bf47c798f21164636400998ea33246208d1300ca006c0338269001119f603d80510c421f1c6a087d7021619f453b47d7986201ec0288c6500ae341401d80010fae04c433e8d488faf10f422c86c11a691f1e03d837300a20df402b828f0c4219f48d48f328d8312bc79c467d86e601ec028837d00ae0a3c38e80008bc70df41b9804f052a0842243c02f090d152e1be8373095638f482d42018cfa355c6a48e511976196431383790b1a354410087330c8e1dbc69c8d4d0dae152c36386230bc519f632c891a8bc722fc33e860e800b00dc002451b8c6211842c881990b0e15fc2c6819b006a04a400b902900a6190c65b854310b621947958f411d5a108c2578470898b037c08444918caa41da243c63304aa07e20dcca7915f2135c6dc40e9896a3f0a034c36b0afe1a9c352862f0ecd017632d86bc800b093c3eb40018002367c02184871b060174679802b01d210f403080e90002121c2378d9f1b0610f43e087bf1e1e)))) (q (q (ReplayFast.packedGroup 6 0x3f46bd8ca3024e148c48d854b0e6a1e0c6dc8dc11b8a1dbc560412d808e002c03d802f00d20454018801902ba06f403287c10f8a3c3c79a883b025a35648a48ce0825b002c03d8031005a00bc093858d0afe14cc00c826119c6148c0968cfb0e5e0dac2c383730afe0fdc2f88d0107ca179c5e0426185be07ac41b8d8b0e5e0cc46c941eb8c4a19320dec58d0016195c000858703790576023800b00f601a408a8001005a195c2c3858d02ba325c0dece511236152c13c415d801601ec017802d191600c464d862519460064023800100ca1f043e18f0f1e6a209487781ed090a08bc810800b00f600b4657815d09a2316a0aec19b032e037c1319040824f35ec651806321ee358208ac069008e002c03d802f005a00c400c80011a16323c66c862501aa344c07e912500c9035632b8467201d01a6005908b008f01a42308069008e000421e87b30fad01a602380691a8203546bf802102ba345c08a8d9b024e03e4328804100be07ac83a87be824f01a40ae8d170082011c6a08001024e121c677411580d2057468b8041008e350406a8d7f004200040ca819b037a002c0288115024e31e402f8cef0f821efc12a8f0f0d7e02cc82381dd890a419a0dec069008e06640cd81bd19de00bc00b41bd808e05740348d171a82010406a8d7f004206f402f87c11e1e1894093802d2032329a0aec069008e350406a8d7f02ba04a402b802d005e329c6778625050a06f607080ed1df631e20aec0d5000206540cd8d9b02ba33bc12a802f016612d4179415d808603546bf8127005a329c07c86250086008409dd12500bd049e06a8d7f0c4a008400081950336045402f80c50f8208bc78782610165045607080fd01d236c206ac001033206540cd803109721ecc0598fc3045e09540708cef003e035468b8129002e366c01d804f00a6017c63c8ccb0f821efc79a8f8303da135c80886231b9a375469487c681ab007c070804100be1f043df8f350d7e07b42fd889f040a31e413181011be211c2034c047000206540cd80d5027601a400c8021003e2a1c09380b303ba09540af406982760354023800100d204540ae81bd022a0004543812921ea00c4016802f18da34d464d8ce3007a03b402f87c1118e3cd41f88d8a82bb011c06a813b00d204540ae8129006200bc69a828d01c203b477d8c6c82bb011c06a813b00d204540008199033605747a281dd00c636e469e8d130c3212da0aecd0b080e010469a8c6d01da057402f41dd8c62449a0aecd35235214ba08ac001150e01e40c781950336002c01d805700a202cc7e1831304aa03841548ce300be305c685811518d901a609d80d5008e00041be819506e6066c200806902ba002c01d8051051e0c4c25a871d01d202cc070822f04aa017c0628cdd03ba14ba189cd3d0cfa344a0aec06902760354023800102ba06f61898d13008206f2189c37d06e61c74189828e837b19140de467d98ea03b48d188a0837b00041be83730e3a4694147415d80d2185c200813b008e05746828041233e00b40de8c928ceb031466e415d880e46a40ae803d0a5e03b402f452f8f7e0cf435f88ab200e21920aecc6102ba12de0208804880f02dc77d815d01c2040431f8d130082369a034c13b01aa011c02b8129005a01a407084b701da101c77d8c5a896f038402b8efb01d63192203c40700ae03b457d815c880f04a4017802d00ae43d420384b71a7a146e0768c74896f03840008195096a02c411784b71f1a317a203cc9301da316a034c04701aa04a4017802d0cca015c30b813b000244dc2038c8b1946425425a8caf0d0243d462d803d23660314659822f1f7601a2203c0650f823c3c42943f19eaa18bc117906482bb16442c3857f0b1a32141898db88277011c09d800b02ba44dc339428d99c618646c3863f229905760cb80e101fa03bc7de8c648277057406a8047000206640cd81290276121425c851b051a0fc402f87c10f7e3c3c35f87b51ef6342c450801700a21b02146c04702ba04ec28d80d502520a34203451b800206540cd80e101fa02ac33e8f050f69101e1f8805e851b000425c84850f820cf478788ab1ef60a3468543f18332066c137413b81aa05740238199032a066c0598fc3045e038409d8f5510020cf402f826f8076005a09dcfc301c200040cd8195016609540948cdd19b20104322805f0f7e0cf435f88ab1142401c802813a82bb03540238001032a066c00c8021003e135409480fd024e12e4059822f04aa336433a8f9d02771b041318df0824f121c67140d5808e0004093813b01aa0064010801f003a101c0ae84e304de06540cd80b304aa1fe4671415d800206540cd8a87152a02cc12a8ce3191618c4211852f0a3633ec0ae8f97116503560008195033603543a586eb01c202b407480ab111e08bc12a885f07e2057a375c74b01aa01e4000819503361fec021805f0f823c3c79a888f01661bac1178f550e922a52447c485133a2a1a375c04300be1efc35f87c11e6a3c3c000868100f206542bf858d033602cc11782551eaa1d240ae8ce30cbe18c421186a10a361bac29a47fb800206540cd8d97096a03a408080b318e208bc12a803d19ce017c3fd8f548e971d2c27180010ff311c43d9474b89c60bce2368ab081ab0004340800b006200bc179874b090a026c06a8f0f133a35dc5438ce301fa) (ReplayFast.packedGroup 6 0xa3c08584ff00be1f040a98067185a309460f81df1869019e1bc8373066a065c0558d0b1972318424a8067121e09144b240ab827602ac660813118b9054e03d86210002246c53b413b9ab231a4098c495129102ae1b9837906820c5c0ef833518da12544b240098076365c094805500a20022045c07b0c42029c00c8001008e189c1be83730156022c32b812900a20a3c085894723521a0435d81310c1d022e03d803b0c4201ac0538047000230f409d801b00be1efc35f808a81573e0403d803b0c4201ac0538019008e00042328c3d0036017c3df86bf0312022e01d8da3204a343c0278c2880d7029c00c8047000206640ca804300d6006c00e8089011618848ef8c2118820a1c61a80650f7e1f147c1883b207a315432a80ab029a0b4c2658c4d1f7627ec1a440ab808e022c035801b0086188403287bf1f0640f462a86550f8a3cac35f800100320224620807b014e144c2b685710a86179c6128c59009a014c7dd815c81170004023801900d6022400f8021014e189c045806319c603f425c84230a2602aa089c6b90d42045430740ab8bd2019485987c481170004023801900d6022421281950336095405984b904c1022600f8021032a066c09684ff19c612d41fd406b808600640238001032a066c089808b00d604b425a80e9020202cc070822f04aa0cac06281fe80d7022c0898425014e006403581b9009e467a035c07900860df40c78373032e0a440de8089016e056c06d804d01c2017c3e087bf0f861afc7c187f71ae610a426584c9183a3484668823b1e9a151c1338265063a054c0ab806b0f5502262128a7918520224689408b8226029c00080470c4e1a0432980ab0d421a8c25a822f04aa057c00084b9096a194c34080430d7a098c0f1828b03d603140458d7a83d703f428d41e3800212e425a84850086078c07e8d13150e08ec77490ee83c7010c02f80c50f7e342c35f823a82bf010c0af80fd00be1efc35f84cd0d7a317c131828b04763362055c0470ca6000434081130086109400c862706fa0dcc09380ab01c2017c3e087bf0f863cd435f88250d7a098c11d81e31f5a0a3a0f1c2630002006405580e1014e040414581e3045e09541528cd907d207b469686230ec234920f1cab1032a066c05984b908d502ae0ca819b015a1a7c05541278ca6049a08ac68106d615fc08a41138002011c00c81130313189c32986810c1e0de42c681890dae1ba437281fb1f5e1a8a0c4c6270921044e021862100be1f1441d87bf0d7e1f0403d80a70032000402386270b220df42c383730afe16340f5829502ba196402982010bf619246268c8519a2078c033832b0f5607ec089821105a639640c442018086017c3df8f83085208042a18cd08403135c2a18c5c83d7010c310805f0f7e3e0c35f807b009e01340de842903d640942a18cb883d701ec027804d1ac906f632486511a41057621291b7235208ea09dc6270d02194c30786b90263161c1b983790b1a464a053c001014e04c206ac4091e0a07b2053c13b1a7a000400c80a71a720354023862708d605743108c310036132c7ca8d49092235420aec0010032029c69c80d50086011c0ca819b09aa12e40598fc3045e09540708cdd00be3e543e08d511e6a07b431187251a9904ee0008019014e34e406a8043008e06540cd812d1a6a04ec25a80e90166038411782550ce904ee0108d39008618848ce805e826300640538d3901aa2ac2096c46917ad035621e8441088e472a053c0190002029c22e84571a7a0aa469a40a7814e01446328373003204a41be828f1a0a01040238657000204b4618813101a904b60538373003204a41be8051051e341402080470cae000426a80610f7e1afc45f80d59f123522053c019233d01a62428c448033002c03d803100d234d422b800b00f600b40348c93005e33740188d35008e000400c80a721ee34c200cc06902ba34e4005807b006234d40178cdd0c4a00b46498019008e000406a8d051a7a01040968d49225e319477d80e1027504b632b800b00f6189c340812c82bb002c03d802d00d2324c0178cdd006234d400c8001008e189c02181eb1a62029c0ae8d4902b61b82053c73520b60802034c00b008e0df41b981bd0cb2029c03491e683ff149c6c341eb83d6402c4004069801601ec018806903fe09e40cb8fbc84f30404130c46b156107fe005807b00624382053c047037a1964005807b0002189c34080a71f5906f60de8069001601ec00080470c4e05740058d0f1a42056c88841bd80d2002c03d8031008e00040ff804121c206f40ad91a904c21efc35f9025040a19446d14261803201820dec00b00f6189c0aec6810ca604b630780a7814e049e340836b0afe1ae408ac7cf1359022602081ff01da017c3df86bf204a29fc6b94069801601ec023800100d203540208657005e00b401880190016000431382ab022a02246458ca301fa017c06287c10f7e08bc78786bf21de40942429021195d022601882ab0082428c3e087bf1e1e1afc8128089005e00042fd8625040a33dc131862706d615fc340860f0d76232c053c6a1014e1a8a08ac2ab0082000464d8ce31af603f48518553118e1efc6c38d8b0d7e1a0430786cb1b1e193c44f91a518d901a6023800b1e62045403480470cae002c03d802f005a00c4000858706e615fc2c68533025a)) (q (ReplayFast.packedGroup 6 0x99a460c79921e522fe1e58ec8916716cc25d48ad8f0e0aa2133c39704ce3fc41fd421384260ce2450c58b0afa14ca3c2c6530f09227e287855a9087173c421488d82de223244ec3cb07f1225e2c1809300ed17ee286870d0dd217ea447c0b50e561332432c1c3009a3b220a4c3a30292028c0d5484b919e23740dc47858caa1e12109c663009e084a40bc5110b25203628891888ffb0f341fc47fb887a19c23fccec321c51fde2908e7c8fbb169424c875c8faf0e343ad47cf86de1b023e3c16d030d1f0e37c814706151ed626b854c8f57196c39047798d1a08fa3b0c5cf11591d2e0188532885b0f642ef86ca826701340c2412f82e210b42af40038266000c09747498aee3ae238ec753044a0e0a38cc3a303e61bdc183470f82d238c237ec1630a151bae2838ff88dc306641638ede8c9b034c32646db83e2050c18546d791261f3425b46cf83ca0c12365c6c121851b167eb800b1fa91b06764806d0a351aee2ef8ed2896f169434884b68d3f085414c467d8c06227233ac37706d20c1a326c0d1002d188609b80168bf70b2436b45918b221a8a2f3c307061200cc0fc45e38e261f722c8c62f0c4e1cf224ac5b3081a125429844a3853e08641cb85a50d22020c1fd88171096128a232c14708c915b611382988aa700c4239452f9d7a14bc0d8454b805e17fa297c02d015d149e0d88ebd005a3f52220c4410619147e45887fc8a37070c764804d01b113fe018842289ab054c02e80b489a307c412d44cd8bbe0f643c244c98d6e183a25bc083094713a425143fb8d220fea25ac81522bd125e0178f7c84670e9411944958b1212ea248c1470a6d11962068536888f183c200820d066d11061bb825e880f1b6c42e44018e1e1c6430743fb810608fa1f8c3a51d79022e230808a866b1914816406b80d62fc2198c04100c10cae22586c4863b112c7ca414b8df2052a189c63f20590bd630a91b2808f188c02342f38742448216fc50722b50aae27386fc8553173c8bb42a5803a460a146c3a51bd10a2e0209150805300a480c41bd8ba606f20dcc3bf037104a61d38128850b00ac877423b809608ea13cc637231909be2d08ef684db115c82b4267872e3f82132c3a90ef108ce2db823284c316bc733425587963e62122c39f035d03a631980e881570bd405540898c6a0222108c03721c908061d090ae83ff16f48b641fd80ae234a0f5c0371fd5078e1e5917883bf17642fa41dd9e721ecc12b41c78362461c057414b858a052c73141bd878a1dc20dcc5cb092d063e2eb83d30f01062637c853482bf0ea472e415d813a430a0adc09f22c1054e2ef83d90f0104ee23b859f0ae904c637c8e76825b05ac1e8833482531bcc3b2412787420f2c890411b85220a54036892a822b0e8c28f8306822716ec0d8410b8e2241ca076c3d9038d03a6017825503f9038e01086171181035600f8619118102ae08d86ce814f0104803408b8c2e3bfc82b4089806a434a035c05101c501a634080678cba1ae2023c2e503dd00ee18b85568047013406f40098c4a002200cc17f030d002601580d48003000400c80090046011c870812d2361008e0538019008e00041be8373025200ec03d862100a20a3c0458023021646a44a74023803204a40008047001204b401184571a15008e02380a700120064094803b0c4201ec028800106e60df4147808b025a022422b80228077006405380010076038407e80ed01d231d40288efa8077002421e80010f66011c01d83ed055500ee00080190252011c1be8373051e022c00c8009087a00043d980470076000401080891af631b42688d868077002421e80010f66006409480a708ae342c011c5531b0d002605380190002011c1be83730012008c094846707da0a3c38e91a9166d008e000804700320024044812d00d6029c3138d7700ce01ec310803b00be1f043df8f0f0d7e008c0278d0f204a368c34086530d72183c35e811504c61a840ee82048047161c035857f0b2216340008047003200240968d7700ce30f405380890c4201ec01d805f0f823cd401190290f8a20ec3df86bf0c4e06246d188bf1a1e19640fd85e305a60c441a683451ab9019e0008195033612d40748101016603846388255007a01a4673400980d6029c00c80010332066c00480671b2e03f4089848719ce007c0558da3024e35dc1378068824f00040cc8195033612e400b80b30076013c117805f18e21f0c1368fdc8157019c0358001008e002408986590c4e1a04055840104c1044e0048001090e019c0358d0f0082029c6cb80fd0012006400080470c4e339c00f805f0f7e1afc8128da30d02194c03480ab9aee12e435081270c1d01a600f805f0f823c3c0ca819b018a01a48774067803206640cd80170012011c0008fb7003204a4053837d06e600ec028828f0116121c033408b8cae3e22033c1eb0116019c6bd8d730042468a045c195033633dc6c3801f018a017c11787c101663c3c8834067832a066c033822f016612140459025101a0cf402f84d1004231b2045ccd91a16007c83690ee80cf1c1c66c80c51a1500260338019014e01ac03d86210012022c01d8001008e189c61e801b00be1efc35f80ab009e343c8128da30d02194c08940ab831230a2033c019014e01ac03d86210012022c01d8001008e189c1be83730cae04a402a8051221a) (q (ReplayFast.packedGroup 6 0x1ca4392872d0cf2189c3158d59158e1c54564878b1aee0b846bdc4571cf935de315862d08ae39226b9c3f7154618ac39285370e5219e43138d59158e1c046b98343152e1c6c38a814115862b244d785cb0f1639547778f569ae718ac39687251ad935a639487250e5a19e4313862b07ee35645638aa3157a1b7c6b48a97068635b622b8e7a9ad31c6c2b38ac29acb39ec73e87571cf1356662287630b5e2ac46ac8abc9ac31e345be4d5d8aca1e246abcbe30e262f726a6c715171d35262c4857b0a61236e583869117cd22760e881d7134917c644e83fd073a0ae2259c5810be112960fe871b1e190fde31586270c5a19e430286070e5a1c9432a87291aae12cc1fb8d4909ee16b416e82b91136354440d85f5079235742c191150986236c0c643f79aae16b41ce83f707f20f1c6a643f7873a0f3425283f7055a1af26aecfcb06761c82259c7290e4a19e43158d5715622b142b58569157a12cc5614d579aae35745588abd158a15a4561824503c626bc0e68a249abb2ac46acc56b1589355e7e781c51215354668590f29a9b206c3904d498b5a40c42f844b38b6612ca3b3c7a10ecd35162d58ec69a8300340058c709a7b462c350875320d534e6162834b13c934d61ea85df216e34c60e181630c99343e3798d0e991f1e7c6474cf38cae10ca651c3c5037501ae060806a8657007c195438b871633ca60ec3ab19450ef61de8c1c8dfb04e437e476187861d820a5c3a50295011e2d581de804f009c0234d2d86fa0004346836b04b915be2e9856e89430efc2504549878a1522694c3bf163d2c9e1dc83b507662c9a475c17311d533ce1ca8cf29a4b07c466547c386b21f0a690c011001602ca163c137058d34761ed8382975b15945d6443980aa10e268bc6650c1d13fe532856514bd12e625c84fe9a2715542ac422b84561a2a55dcabb155615945564abb8ad615a455d444188821072687c3a70ed5342e1b78365060d341602088c49a03005400780ae99f716f43b54cf787363ed2679c39915e91aa631986a8858f143c1634cef8b32165c4be4ceb9e72106c3d686350615071e2de8ef900da071a673c6290c5a0c1a671c14f0ab51086315842099c325044a9829d12f533762ce85990b2e2802220c03708811bb61d386ed0ed5232e34882191195336604d8016858f0b1c87d4a8185ee2a024b7c59b0b32260a47cc8f912de075c4f548f983b6076447c4cd591de334649181d7135523be0ed81d911dd333e26683d91ca6070a310c02d0c4120a61d18828944318c420d44ff8c6213fa50eca1d1441332e0a1803899931d3c16290c694e7061417b818a88830e8c01880350881267e1a0818a91db267c8b881d903a623b248ec91d14e52a0679c82f90a6d29ce5408cc914e92476539891c8227027c0894cc9853e248a662c59b0b32165c5f44cc18af2048a50eca1d053a286a48ed141123929ce15182a114e532ee348839722d532e6009800b029930762e6815703751b9e3738c1c988b16d46224cb783fe3dc47ef4cb384ba00cc70d4c719e360632116c22d18e10c8641a8320995f3bbc3ae4cab858631d22dbcff503ea06aa16fc5b705bd1ff61cf87fc994f04fc642c35903190c5610c8314865b028c09e81aa845b054c1cf889d07b2177c0e1832d216e02d40ca874f190a0e0c1169035030206aa06bc00d0016035a651c69d0dde1d92642c11f0da71b4c1684c6d8b9e02f463645a38722168a423d13f026a32148be45a38b46211a645c62f0dfd27ce2dd813d1915268e4f981d5039e268a4f9c9f303922932428c8510371327e1c6834304de326e76e8f84992f1be44f24c9382ae1d625b5c0a916d527ee7de894685ab0efc4fd4231a2460fe2109c38f04620b8416a8212991f0e843e942eb870e0baa645c0a5035932168c3864c84a7094c15d4c83871a1d7263fcef9230e071c7ea918098f319847c748d384320a7c4694c7584320e3c3e54c71873e4332636c6b309b91d7e1c9875e98d303743334933875624ca632c6330d41318600a801301b1317e20c803898bb1c4c80e46d58daa143c16842cd859a0cda174c2c305d11bd629985350dea107a167c2cf070527ee2e589fa98b71b7442e47d38b6a1f4a62cc3cb1c55137623b84e909b93156382887898a3112c32888c2989b16e46264283816a0a0c85b4c4d8d361bbc3b14c498cae183a622c6f10ec5236e0168ceb20b921261c1822d851208b23acc3bf0e0a3f240dc42139092236c3ac412da2fa05ac109812c988318b40fd4c3d8e3605cc29c8b650abd30e6316825a986b1bd437384c898631bd43a04c2d8b5204ac7c94c298a0e3fea612c6550e41308601b90ea983f0f2415683f6983b1bd43074c1984ba096460bc02f21fd30562c184bc903f0e9c40f4c11805e00b41824bf1874e0d5c88f44c98d6a13225ebc3a70bce1daa57dc2950522013c7de4af98022002c0574ac1874a0b8e09f82e3218515b632d856d002d2a561138095205d2a1e3168629061529fe31786a294f3014c1494a779fe20902511c6330d4527ee3828774888f0b1437b86e9088d08a63a98228935b18243514949928e014c1474947852a0a3c32f821492570f64360422d80e608b2171c91b05c60c1248dc3050c6e0c22469c3c3017a1acc2e784e908ee09d2465c397047e3fc43af45e7860e18cc2f348c78432) (ReplayFast.packedGroup 6 0x15f43548dbf017e36ec33f863f0626229445188af0d261ea436386dd1b862a3c0f98c78817f07e43a8875301c6366432e860f03e636e46d986a9045e35f430b81890ce6229478785251886093469f84050c8a34545b280bf04c631dc0788f9c880b36fc6be8f0f1b66185c2be874d0b1614c42908405157e2a343478c5a8d53038c6cc8db91b6635f43a987510c6e44143078ca50c7a38720fccd7d01c636646dc8db30c2e37140c481f918861aa46db85251e1e22946328dbf0c6e31a419a8d1498cb1b6463246a98ea61d3435441f9805e07e431b84871b6e3714632cdbf1afa15f43a6858b0a62148453dcab714f61a4455f46c38d863622555cc651b6d22866f1848718a514960128d9a8a471d4c3a68c64868b132c6ef423b8996313a071c52301c608ea17bc6b3159108ee17b8637220a06246f38c9d084a11bc02190a30f7e3e0c11d8f211b210bde29186431bce10940c487510afa1d343a7858b0a6235ec5558d8d0ce2228c4548f83107622842928c9d08de2a2c79091ab05a60bdc6c8853b1ab608ec1a286031ed522862c5857d0a6206244504aab81c6148e6f38425031215f42c58d810a4614c46e98521114311bc55545239bce06243a8874d0c6e441445086ff05a60be429148878c6e441417c88a10dfd148e4508d811952148c4438dd70e4638c2443c541110e1eba718cd6706da16141ba857d1bb20fe42fa85eb07ce2f02203c407157908ee35f87530ea21d3c55a860f0cc6196c6868d890d6608ea545cab315561b7c545466b831219aa715c3371efd37de68c870106ea0dec6b3833706322a5a6f8c033222d37a66f791051961379e6e48dcc9bc332b48828de29bbb3644003849b18ad37566ca90571bf537463598be29b9b06245584dc98c5a1d4c3a8861b8cee183a0c4c61b184210f444c81470311268e6d68d111016357a30dc61b134537162c7857d097a121c25d41898afa162c0c44dc1889636726dec8b91e71204622d8d3e8c37115c6dc843d0ea6163c1c085850afa11846c0863918423ce46348c791a32375c6d380051172372c408861b1b7a374a6d3cdb90c7231a468c8da7042122e62c7857d000a1f6c260481188c236e422b8d811b1619746e785850afa1d4c2c783810c7231e46eb8c691a3218f421e8899184220446e5867f1b7a22e46e94dbd85a60be44058d669173144c16986c70dc61ea445c4db98c5a31226c7d1bb114d345e01f8326997b199402b8473086d325601090ca98d31d4c3a88d1697b714845ed4bc997921acc5964c67a17209b2445c0fd08be362c32e888b1a45068e33681a30c2618546f18dbf102236a234ac7530e9e363a074c6450082403469b406580ca362c05382631a76423c6a7872718d101966c588a31f0601946a5865d0cb634ec7908d5280cb029c131828b18ce01940748d3e80cb22ac19e88a30c8a0194070869501e630ca34acf830c72449c0368d3b10b6414c0268cbc81d322ac19e88a5115e18e402086450ea6163c1c085850afa36e40f5822f1b7a017c00d801d186632540748d470c2619fc265869510ba34ec2428c790112354c3638d4e9b7b038407b8c3300da132c69d805101b136e617b8c95003a03ec02f4db58cde393c3e84c698e9e31a26d3c22f1b1618e40208d430cba373c6d38c47224e36cc6d8c0fd0e0d369e6c5865d1b9e08bc0208d4301ea1c1a624c7530ea231226d1c4851b3f00bc12680ff1fa931ae3a9858f070216142be8d9118f235e2611c01b003a308a26bcd1f000e010423088c4889b1134020874f114622ac35f833d040a098c06e8d6f09ae31ac026905905de30da6cdc49b0811093e3a9874d049d288e3a9874f00cd093e1278a22864f11641934d9788ae36024d1c457089635e2489c45508b635f247fc8ed1346244c4ba81cb11fd364e68a804b1b31363e32e86c29b171d4c3a886390c1d361e30d8521092610126bfc7530ea235fc307863d0cba40147a78d889b07377c84a8d849aff18cc31b8d7f0c8a3f6c6934d7fa05a42946f14d7b8c2e18546c64d77913213cc83f476787421d9a6b6cf650b2535a6879814c9acb265c34889809abb0e7c0d54d598cfe08f434a4d5785ee3fd26a6c6451f35305e1d385af1ee923061ec88c097bf17641e581c2833f0be460b4003833e000a3fbc43d0ca30c2c32847db849a08422a5c24d0a95194632a867a862b0eec18a453f8ca23eca1fbc49b004a3c2c3ed430b8cf22ac439487250c5a18ac1fb86790c4e35645638d6906161fdc29f471b8396289229fcaa30e362b0c2b3853e8e371c6c3898a9715921e2c2258e911ca63c3471a83171cbd1fde3fb872908062ae42b58567158a2b0c5ecc5ad10351fde6b4862d0a7f1f0c55e430b9ada1ca4392872d0c4e18ac33c862d07ee35645638d651ad21c045d78d7f17b61fdc6ae878b17be355c5f18d4d22d227fc1d987f70f162f8c2eb85050b420e3418581250a4239fc29f8bd90b5a17d229fc1910e8a1a44245849b15fa069438c87df058220c4422853f06451fde3fb8e829adb1c9439687290c5635ec6bb8d6c9aff35a431687c29ad335a45474d738ace2dca6b4c679156235cc6b44d778e521c9439686270cf218ac6ac8ac70eae115c73c4d738e4a18ac394872d0cf2189c1fb8d59158e2a8c6b98d77152e0d0c6bd878f11362b126bbc3f71546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341461b40e389c60084108822f1b16038c08d8da702ee067e2388dcc82ef194c32a865902ee067c0f984cb1a7507ce0208db0833f132c68841778b0a162c2ac8da51be605862a08ac28237008427188b920fe00a46de80e31b1618e433b87530b1e0e042c2857d08e231a463c80f59bee375a071c4e30b0a15f46e685f3004208440718ac509ce13b455c80a11259038e2c280210c7215f43a9858f0702138c334847118f21a3461084c120fe3d2c014c0210c7200dc2be858b040500962658d4a804300a427180e31b7232f401280e31b7200a40c4811b0042184c0b08d371a1a010407a880504c61a546c44161805200940c480e31b72046c0108c951e1e22946bf40219b02350c68c80210c3a124c07e86930811046e01280e31b7200a40c4811b1b023464010861d09260104204885f0f92017c0718db90052138c6e280ef01ee31ec6cf8c468237009401484e31b8a06243a9874f0c26046c686833501ea228c13186bf02c2126461d84971b3e180c637828b0d8505860718db90052138c6e2818908e62aa208dc189004a00a485c8c9481d3191407e8db481c700a42718dc501c606246bc80e908da046c6d08487220230fa08dc0e31af203a401484e308da37140c48493155103a60718d79004200a40c4862d01d2368430e849308122164458811b045e058208dc0e31af200a40748da1092600840c4861d0812215435f862d0ea61d44263860f0caa196408d8dad1a2236a483482f91abd05863a9875121063694329860e81d300a42718dc50a45022e81688a51e1e361a014c08b004a038c0c487530ea200a46bc8d9d0c3a18b407482870cd632846d4909110aa183c08dc63d0ca619546d28dad0cfe1b1c3d440e981c6372407441118ea61d4430740e983123d6405fcd5f06ea0dec32a86591b5a38ac6884029817e022c6dc8d81004a008430e8db9031203a468c804106620bc43e08dd31e1e18dc88285250052125c70140e99b7206245b28c6904f618dc63d8dd3007a0bc205fcdb90116288c6e78d81004202fc012861d03120dfc1ba8d4307ee311c01780e916ca1994786805718d20a5408d843b062218dc0808fbd022214ec0bb8dd3036a333401f81610bfa09b2074cd431b9e3464325826b1185022e071808b01d235e45118d8881d303a4334818923c503d60208d4c81d3022c51181890ea61d440748637220a183c658863d0e3d03a66338dee8117009430981890c7e03d40cf80e91a6e0084126866f1e1e22ac19e808b10a60cc40f98d4e81d303d4074819f0c7e00941268f0f049e009430980e30312101c33788a311561afc19e83271b1a18dc6348c6b20d23432193c613031214940c48021133a12144298331064e00f40f98c531b3e321a0f9c637220a07ca203cd5b1ae2214c8828c98849f009431f824d0cfe184c3a68ac70db2162c2be8531080d093631f8613031242ea074c19f0c7e155445288a30d7e03a4127866b1e1e009430981890ac20a2c6868d270a4a42446178c91049a355a2b0c0250d5a3c3c347866b0c26062431986a90ac2029a354cd0d18c614940289059185d1a3e309818906fe0dd41318299014e34342928021185e368c4ce46338c26349c3198263014d19ae3a8874d110d18ce6c68c870a4a014482c8c528ac3098c787863f0cfe1d343a786d90ac21cac6ea87570d662b2a2b0cf0f0c261584363885c8ac33644644852500a2416462b40e98312093c0748d068aab0094309866a833f00940718d791a76008431f86130312401445288ab1e1e0cf4292899d187e12146cf8c73007a0c9a07ac0bf01ea0a6c31f80250d5a184c0c4837f06ea067c33788a3115222ac35f85611e560cf42aa8d0d16ca1994786805718d20c4421d86370a76363482f8c9d05de405c0198c3b1986046408d455584d6029a127c5850b16208a0cfc0bf004a062430983f701ea425445288a311563c3c35f833d033e008468b899d184e093c131826b16ca30ba127c055004218fc012868d0312029c61786651e1a31a42aa843b062218dc6ee853b0e12314a0cfc74f1592062405f909500421ab407a88ab067a067c14d837f06ea093c5b286651e1a015c57d817d0875093e14d86ad06fe0dd4148887083e731a4648419f85360dfc1ba80e102021f4402f8295007a2d9463140f58c7e009430980e3031235e41fb8c3f212a22ac19e8021033e03d4070810100be00f4639419f833e022c6d440f585360db41ba8d5f07ea0f8c07c8922804b038c0f98d791b42121c61f80250c6636741278d3b03121d4c3a780f50d1e42546d2852310fa1214688899d0d273e7c3e8468f890e30fc0c491b88c67093c69d8487187e18cc0c487530ea21a3c68886590c1d1a3e07a87530e9e01043e887bf0d7e40948e78da483e706243a987511b7207cc6c08dcb090e18cc1278c4718d2183c6a180251a3218f432e8dcf0c2f09ac202c0f5008244aa0f9c7530e9e019c0f9824f1b0a377c31f80211b0a06240fc8de3220a387465641f9a14e408a0f9c1f3031236146c48d370c6631a46868041104107ce0c481f31b0618cc6348d7e83e72294787818903e6377c2438c4f004a214c8118de883e722947878617031218fc0f98523090a008420441f390a6022c6f040bf8ea61d346e28aab03f208bc6be80e31b3236e46d9861703121d4c2c783810b0a) (ReplayFast.packedGroup 6 0x335c2ae854503fa34bc19f831f08ae2e322aac331094a37f42aa91131bb115566ca803b0c8238740c08cb48663155432b8dd908c212942aa86650cae0cc46974555894a37f40018d030b0a162c2aa8dd90c3217f48d988a30d7e184c66b855d202a07f46974613894a15542fe803b0662398469743318006340c6fe8dd90c3246cc00f88ab067a0cc22fec55508c237622aac7530ea218ac30744a5956212946ec86610ea61d44307862b08ae3652252ce5319ae000c681801f08c200fc030833d11561864043901f1a5d00ee0018d031aea184c6ec86190aaa17f46d78e5319ae118401f803b094a34ba2aac0031a06184c6ec8555203e03546d745558c2637f439c8dd91aea000c6818d2f20d2155440384591e6a36547bc91471969184e309873b0c2637f40018d03003e1d4c3a886290c1e312432c8daf1e7a34ba309c7530ea21954185860e8bfb000c06a8d028ac32294043455586ea0dec3808e2a8a930c2c33d45258d4e18c425e452381223362274c0971f51135e067917c899723743b044c784420abc14a44c18bba017a24cc5d70ef9125e3cf835089231a34155446d813a095a226c789112504a63cf8128881705ac0c5423184620ff2204c2f306b61e7c8994407873e3d0a202c00300c608dc69f43a786fe0e9a1fbceef1125017e067805e87cb32bc87143a7800609621a4c39f07e90d1606790b6866b0f343cc9114865f109c26c43298f1e1f5a193c3d102d63f92189c6f909210b46168884886130eb40d942f187b245e2177c5bb22750a9e1d38308854b0d6c0c6428b87b2146a143c3931dca09ba13dc3cb2141093e07980eb1c01093623b84e90a9108ee0798dfe840713e47b641f38baa15620d1c6ff0e81067e2ea855a83130d5467b41778bb205862d885f482371c8c05a40f787aa45e2077c5771d79038e225846108ae3a1a02fc3d51d9100f63f4813a804b180c8e04021807a03bc22f805e803b010c00f8fa2803700ac20540058b5e1d9a001c58b0b0a062401086391842362c169801d0036038c6b180030a2641fc45c8d3f1bce36cc00286650cc636646e1855902c100163a9858f070216142be8d15000a31e44058dc2800b34546cc8d9310ae20846e1865b1b75000e00d801d0042362c0c480031b6636e432a86590009000e00d801d0042362c0c480031b76197432f865b000b36646c987af1b85000e00e801b01c6358c0108c2105a606243a6874f000634fc33988a910763cac1a4857107ba0f942f087a51b8d000e00e801b004a4414652802118420b4c0c487db000a310c6db8313114a1f540014025803600740108d8b0c7a06246df90a5003a006c0c480211b1630841698dbf0c2a00946dd8669114a3efc37186c71b8619843318d991a2a47440bb8d3e81c700841ac8c20804b197432f865b1b32364c0128dc280370084610801b05f227f200dc02118420d640108d8b0c7a3084169821103120dfc1b680e3113241fc23484f5096212bc12e80f71ace311c00d811b1a320cc446187c504c620ec3ec82bc8237198c39e40f7831200846c580e31aee2264234846320fe12c4257821106fe0db412e80f70c7a3084169874d0e9e1d043d283dd069220f441d833d11520bbc852902d114103de6af8c371ad6006c39e863d0cb6198c6b78d09062611341978cbe81c700841b68c2106f62792032c5f30f4900a66d285411be50096363903d1f821b8a00ec0e3004218e401280651be200a400e8db91b4e00146e5401d8042362c31e81891b4236746508487000a194c32c801d187e34ec6d286171a2100a6010863900ca37c461082f9004a038c6c5863d042208bc0c487530ea200a46d08da91942121c0028615003a30fc07b8d3b01d219b468888a711563eb4412833d1b4a0a9c8da82a504c631cc6638329041d00a603284e30042046c45c802920fd046e010863918d2046c4458d06823700846c58c210c7231a407b85850afa1d4c2c7838118f2019417c802501c618f40c48041049a017c19e88ab034501960328025004208441178d8b0c7206243a9875101ee046c32c86651f5a367469d8d5f1b4a363c7a7411b80ca03dc0128021042208bc6c5811b1b4e367469d8d110ca601043838da48237019407b802501c600846c5863d0312067c243811b187e34ec6af8d110036101402088c504d636b432d8da4823719a4010863903121d4c2c783810b0a15f463c91cd0235067e0108211045e362c6d08d471a3e197402087071bbd019601280e3004218e43a9858f070216142be80051b4235ac6dc8c6918f2135c6e5402581c6138c0108d8b084a00946de8005068a194c2384025884a138c0108d8b004a19640cf40258042362c03281f31a86194c01241f3831200846c5806501c618f43a782030ca6196c6e58d19090e07cc62390090809080e010863903121d4c3a884cb1b9e186c558406580ca038c0c48043204e03dc02f801b0476121c1a240f781c603f407b8d47090e30ca032c66901c600846c581890cb6010c0328d1f1a0e121c07e81f32055019601086690086362c32d842501c6062412682031a8e354c24388c5186634cc07b91a300c9080e0c480fd04061f42126c669004218e40c4801d03e6121c0038cad118a37c46b542038312409a0f9c0210c72062400d8c231be2046a0bbc4711b79046e6238c2f18ae)) (q (ReplayFast.packedGroup 6 0x61a18bc5d70f360f343c042f58996213216cc40309390a162ec8f991d96070a0fec5d70b5e1e040fe878284e716c486c426b89f217da11ccaa315921e2c56342378bae037211ac06d005a3b2a10fcec9041b0d940d84207875624cc60e8f11040b1a6430741fd8cb615cc788418f8e2a063a0fcc051086907be2ea8e3e83db3d9c41940fb82ca05bc29140f9806212e421180f58c6a1daa074c68300e2120a05fc4370c12120a053c5db0e261df202dc34d11110126320863f1be500fe26588ce8037068400d4029895e179200ecb7b15ba1a445b6401b807e006c00e800300522ac422b844b19ca202467440298e5e194400f80490c56202483e867b0cb200a402d844b1abd016e2258da905c2268a014c37b06ea196419b858b0b0a15643a78ab5017e2ab45498705005234ac2148c5080931cbc001837b06da0c1c024805b1b1a019622b8ab080b70b8454740498b1615f4298874d1ae20124545404b808629f2024c4571ab501160018d3319be0b846a740438006012466f8c33047a351a01fc01d003600fc5588dc101ea34640018cf1003e359c7298ccd062e1c8c1928dd2807f2ac40218dc11b2e31a46b38ccd007e000c678801f0c6a374c41b8801067a016c022845d1b65010e0218e5318d22ac422b8d810c6a1cf2021c00319e2007c6b38d9d0086370403087c10f7e3cd47c188371ba61c8c81e8dd6803b006c11c801d0342000c678874d0e9e007c0328d4307e61e94398872b0bc2374c6eb8623010e36745118dcf0c8e2ac422b8d81008a012c68c804100b61f043df8f350d7e07b4102822f04c609cc15d810318f5012e2c2858b0095011607580f318f6311c022830e810f010c225908680cb01943958dd7203e36740018cf1003e03e418e40659a321cc43958dd31bae1b1c3278065000633c43118d1900820a6c1bf83750522373c13590251506201c22b8f3510ba360489e867f188e1ecc6e54065944601f46ce40458c063902010c20d0d71007600d81fd003a1cc407e401d80360074074823903f201940fe82070082000c010808711560cf43958cff003e0182010c1fd00360074074823903f201941038561008a07f400d801d01d208e40fc8065040e191479a802110b9011603280fb0e9e1c0c55a402180360074074823903f201940fe82070e9e2f8c32280030e8619c445188ab0d7e0cf405386b1043e36ec67c8c1b003e07bc7aa8021071e0112103c0030e9e336c69186190c7e436c452872b1a56081c42e86af17c5081e36387311a4d03ee0fe8065003608e400e80e903f2000c07d8cf91a461864020855681f707f4032801b000603ec0208207046e1cac67f40fb83fa18fc03280e900061d4c2c7857d0e9a336c68a801f21b622944558f35067a3d54010822f01f630bc78a82351a3d03ee0748c63003a341c68a806501fe03ec49242078c7e000c02082070d7e228c17a82370e6233f211bc6190aad08d629286a283fb08e40328db30b0a15f42f98aae80cb006c11c801d03fa01946a141fd80360074032881083f301946a18d3f08b6019469f8d430006337c30c8d070c8a1ab433888ab067a228c35f88a51e6a350c0018cdf0c32341c60987430e9a007c0538ab300423d540f78219072e011207ec0030c32185467e40e9803608e400e8ab100ca407c07440658b0a15f43a6874f00c9012e84d804a80cb0fcc03240e99a8634fc2228d3a81171cc429a40638e561572025c55d03f9007600e82390006012c031808b19e208dc6e5408b803a012c031829b0116031622f8ab0811710146db4063853600ac53e40498006018c0248cf480c708dc11a8c4a80970a6c01587530e9a18c4351402b80060dfc1b682570f660e9a00ec239000600ac6788db31b021894025822f08a603f4062801d0082367480f8d18809708e40158d811b66113c11c802b1b02022c3a9857d0e9a162c3518a7f23162f6c6e9402b8116006c0258d7d0006018c3a9874d08b200ac11786a714fe12146df82851e1e229417a872b1b8500ae22c800300c600ac3a9874d00123d5424288010d423cdc317826d1b7d012e02584511561012e0018ce50c32117c07e801f01d23ec40258d0c811708e40458d811226000c6728d85046e0dfc14d836d04b22bf2045c57d0b1e12ec14d82390036000c0fc861d066218ec16c84490116018c202802b2331022e224800308a20c7c0458cfc8893000c1bf829b06da09646788db3046e124c58042d98ea61d4416c43318e62006a18fc61d005608dc87641f99b6e372c22887311b96000c3a987510c76378c0fc82d98c7a183a0fcc00319ea00ac0fc42398e6a006a025d01f1af1012611c8c2a8077007c16c402796861acc604401b863e36bc22580271bb20c7c6d7803b00361cb42a08dfc8037009c6ec831f1b5e00ec5ee801b1bea19240248869101e0cc4697804b040a10a63a78dd0866316142c58e510ab5012629f84291a5e01247288cd680372f740138dd9063e36bc01d80031a061d4c3a885850e9a162c3298ab30e66183c6fd86110c56365400d88630a7e34bc728830b0ac5006e0158f0f1e6a006c36f81ee804f0c7c6d785850b161124198831f1b5e00ec22486430006340c30c87270ce237ec45288a31e6a3e0c013885b196a060466b43319bfa156478c431f894a37f42c2837506f6162c1988d950aaa) (q (ReplayFast.packedGroup 6 0x4ce099878f0cd904ce4bd878912f1036644388010152083c67781750e020cb48bd817d0fa202dc8bc83b106e205b417883a90bba0bf43e38079012603648ac805102660d0439587270ab604940ff85030a320f8448f89310e8e171c3b888e110da079441582e706be0b0c420847712c9079614d81e504b2124449347c787523be428c829b1c51146628c896d12a626344b08c9f133514662e3877111d21ef448f838707d614361a1892085fb25144bd881112e1083e44381db0bd605d4196917b05e21784107872b0f8e456409a801700da3be43d2420f82da083c0c54175865a45ec0b6855f02ea3fec0288579002e01b4351420f865a45ec0be820f02da177428685bd227e3be40ff8f73040e04d404987270e660bf4333450d85e22a9c1a087d122f20dc440080a9075205f44458519112a1c9c60c8ffb0c5e143437f451981521f444458801198a0d048bd817d02da2a6c28c87270abe3fec028857920b21a8a44accc51536146628c82c310922c7a28cc51910922cc228cc5c70e8e212459584770dbe09bc6fc8895119e1464422488b96ae212458d488783c63352195c3830156078432d8607065510be33b842e8f633bf42fb41e987561f4a0f3c1e703d21ec234ec70b0991081634e820490ff0f5411083a9065a03bc3d4864d0e1e225c76440ef82c604d4077487d8c0e3d82438c5ad0bda13cc3b548698e7619443a0486386ca1b0242fc7a90b0204d483d432d87520cb23f5c35b1dc10ab61cf82b918b10626156818884971fac13742438486092c1c146bd8d7a133242ec13d01463572142c5b10509216e3b08a1090b31d8460448578f1621223afc5a10dbe1d7a42ad0df0f5a3da2429c64d1529212663688770ec120f63c48c0890771e24603422d8f3208b241bc5af0f0520961ea8d3108b1208e89f82351df11f363cc835085571f341554821816e45d2408c6b309ce22da217c42f08dd1046208917e901f16cc291841920c503b6330843b1ebe0144076480b8e2e1cea404c6831e21132e0b684ca83670ea404e81b2900f05bc05248058df21192052c095014a005a25ec40d09ea352425e4801835e0d948bc47ff86860a1a3fbc87f0a511f6e8ac8016837f06bc8b0836706ca025c04681be86130bbc04f85bb13e604d418447d9827e0b1c861818502e213a23ebc35522691a3e347917b027a04d43df47d58752376a347c16d22f245ec347836f06ca032c75e8cc109d11f460b6813f06391f26449829d19351f160b2816f09d106fe37e87bf0e1e06fa106c7bf04191f0646d875c861306c41b287bf037e087c0b483090e1d1efe0658e2c8f5f05040d789f322c20d9c04a86fd0e1e005c1b28133037d1ea61ea864d037d0d3606581788613160c36140f9875a16f407c8309006a022421186310cb50a9e1a682a6845b09ec11647a7a0723be489f8235216d1e0e3ce81de8f031e8c0b0463ba16e030431d477d9e36005c20c85328c2f27cc30b476b8036164a3b3c433086a180c005841e850b0ea43f380931d7a028c14244058b5e10123a1c4fb1ea51ce67fd855b0e2e0c3a38fc16d1ff61cac0c547158f4216bc0ef47098b5a3c7a383c73103190f4e092818c83fb0f4c0fe46e3817a02ec51a4247848e02ba153c2c5054d14262d986f11a9214c445985090d2e183a36ec3ad0b7a31fa363ca4512c607445c246c389d242f403b46bf826a13a20e3c3ad038d1ac634687871fbd1abe11380768d5300cc62046a3875206c234cc2c31f251a561b78eea8d271e5c24c46178b5a17cc2c1815b013e3acc30b468f835606b41b28577038519fe1e18ecc8ce713d408746718b623ff2337c4f31f9d19b63c6899a8cd73c3468946698f3a4302077c0ef0385188e3c986a68657183435242e18c46007c19582e10ffd198e1858c308aeb169423b85748cbf1cec3fb87408cb70eb467d461f8c52189c3b1420d838206fc2bb820c8a3f187c78a851f1ab1193e0cc8ebb1a59192651286491545192e09281a48c93072c4d746459de23eb2223c34d088d09ee1cd827a8a730d4c29c41758bba05d2321c39d183d12b62e98ca280d70144035418f8f2e063a074c4ad01d118fe0018ce48c7b000c646423d800633fa109c23d042515b6331856c888f0f3c22344a18b961282220ca2108810fee1cb83fa8c77177c667463986b2325a31bc7930fa50a5e1e68799052d18ce360916086271f0c108831283fb1e540fe446d875211b2316c4f91f8d18961618c9285d70d0c16182ea8c3b14443d3461b86a630f230cc797052d185e27b823a8c2b176476c43298b360ca2309c5c70ee50c262de83088bfb1acc06190aa8ae723843b0456389f21aaa2b0c7a318f9155e27c8fce847716b455040eb81d608ea2aac5ab1f9515160c985d10a1d14fe2cf824c8a7305cc29c45258b3e143e23b914289bf1e745f044cb8bb6317225dc4f30bed129604980a3002d12766b2893e815b004400580ac89270c4c79c87c287e7004400583f288bf0b14731436386c61bfa22dc7450b42210222cc3d51f31114e2e484eb084e137a228c3d5019e06fa145c5df05150a161ea828488930a747c244458f2e09ca214c5d5080b1e742fa43f38bb21c3c06581c0874f00fc4494331807e09ba126c19304990c961cf85b108f20c7c75e41758a1e05d42ae431f97be08d412a431d86b2) (ReplayFast.packedGroup 6 0x1004561876111c2234419486d90aca23f423286f98ad223e2200c82122f50c9e1d18359032e0f4416283270e321c7420042c986b21be431c8d390e821cec1648c24814704fc86180a301261c3c0c14c27931a06e44b34c2385ea112254ac02d020d29fe4f982ef022604d41b3888d15291d262d48745071e02143a48893119e236410487bb2099237e1e088de92930f2c26b894918b11df62d9877c92930da44a44a7781f60e8429147498d22021453b889283d73fd40f5447d881a11f47b744bd8d1a1d2223ec47d097e29fc25e4a95802e032454a412386ce048a60fc00f001605fa60ec103216d115e22e846108ad2fc601a841e898b056433e86fe801b003400584c4963300346f644d181321342111c2230b25207e0b781651d7520368bd82c70f7d188638785790aee070c0e0836f01961efc31081228e971acc16a40ab8156435a358c38f04321ac21e9cd2107a5142e58c843687a702cc78d874a87430b2c09c850a86af0f4c0d2412986ae0e845f886f302511dfe1a990788d2f19d414c449589ea1252085c5b9103d01760a980b50e160174085880c83d707ac82784c28c1f13d4084410b8f26313431b86f1188a0d9c1b28f630d2e042c307877f0ca61cda43bc7930dca3d8a16ac2d510ee0cba39cc73922f5306e23b882f8d661da2405c47715151ac635984a0847f086414e882f10562054427823f0d621122252c34b1015083604e87bf041a05a42524c19827a06b2609c08f17c30c740c547698e8e14143b482d490a30ee44284bdf9df21f161a987c497bb0b0c1a18c928f8b1f140c54205875608125edd16102821f140c34ac187d22b025ddc13703192b061f38e6890170b145604205901608125c2c3591da904de09b8143002d1e062ea878090e702ec1de48198d662e1228ec54709c112de28e81a487f71e1c40d436188ee16943a286910546020c25b914310e60d8440c83fa896b1a4425a889289cb086414e85d309c92e364258892896b12d446b4a8b8b924572272c6b315150cbe2e4847709ca0cba01ec19110ce141401e4b858186210a5b2c5ab0a691fd675d825a8aeb1fd42ba452f86d2089c2974b1b963610ca5a2c4e90361115e22b8e92963f0c3c0864b1b83f22c6632e901f05250dde239865708d50c36364837706192b2e3cb9162957f1c4c34949b18ec22ca224fc39f093d20f61cd833a907726c450b45e7907620f460541298bce04a255ac2a1132d2ace1518b16854f1bcc1534aab95562d12557c56514b92ab6569889316952aae6478b3c9293033c4a48450938b06e43b089c4903f1e7c40f47898f122bdc3c78b188f131e343c48af4955328bc3488a6c9543032406680169527100c74049b5936a224c4f34a8d912626fa545c0c30cfd2a0e05b81e493631e244d84a4591261a4404282aa94731a44607446d873e02742368cb31ab928ce1e18747195528c64cb8893127d288e36b8a3093cb1acc537492594da224c517491f8732247a2f3c36f0bcd230e49285589153273c3598a16894b3ee425248718f0e21c225ec5b3097915d63a2857489db13b44544809870e230a1dbc3b71011084e3a2821283db16ac0f64953876a0ee41db8a38844b0ed41dc89528447088c112848288930e2422447c9871a1f2238bc03f0899199e2fd86f70c1d08ae240822a8c5f10ac33b862e89231b4c248462f8e2e199a0eecf3903ba0962186c62f0619268e3138c38933b088c03b4925a0a2156a3b2c9250ab91b561c186d50da61572102c765040a1cea493c18d011211ba492d1130ab1247e1c989da9227180c86848eb8e7a181c462c60b0cf5200e0cc88028d931b2412d41a39fe6068a445c47108d60c2c21144b988de222c25c82588dab162c36a8382894b005c252807682eb088c0ba48c387260e444fb48b997761e245de48b7817602f451948b3858e0d643ed4441883618d4220480987720ecc52343ff90120ffa207c40f0c1d22c62ae855902e22cd244cc89904b51ce60b685dd0e7122be01a81849153139c4c0450d8a1a247a453c6ff0e79228e3018422914319e4211489d8d0e01d4241453991d6407c29c489789ce25f244ac57921f9222e6208c2108dd0bee39b82fb0e7d221e1dc83c31a5121b633b86790c1d1c3661090ff0a610816386820490472f44408c26f1785030680f80c11de91fae1a18a96863b05c418e47c797762ecc1378b5685cf0dc44328fb88293073448040d985ce073406c814912010b9e3e380d981b2052444e41318a0e16cc098414985ce1fac0a4881103a625da408c1490f8f036448a414985ce1fac0a4412f802e04bc39587da863b059c00b42e785ce0c743e3829707c2083a3e3c0d9063a0b9c0e8829707c20d7e537878914d90b9e18e885d05ce0d7a336c3c1018620421afc31d048a0d7c4c4835f129e0c741af829707c219b2351c167026a061a336c99712ba1466198899889233ee41c143e18f3e37aa1afc1d10152036452b80d9063a0a5c0e88a35109229ba18ec0d902920c740e98914863b05244bb42fd83b6293a173c13f058e430c049801702e20c720a4c1d103b6293c06cc1970bba05f444383a9015203641ea82211d92070c068882302f6028c0a481ab0d4600cc2be825f070611ec0f0420f93321e244cb41e58786204206cc1e301b105d604980770af61a8a06cc5eb01b1)))) (q (q (ReplayFast.packedGroup 6 0x2a5a30dc2d306aa186c1e5813322f240ec189864b1db615dc1e688be8c972b0c38e81d70aca2622317c9bb03ae24ea30dc61b06260b4c81d812902922aba30dc7d70d9e052665381d3039a27d43eb81cd062628241698149207615940944607839a26fa2fdc92514ad08a609f83a5032a0b141e7822908bd179e576856515dd178e52e856514c5165e1ac85fb0e26178c35b86b50992199c543873c8aeb1594506447f8062391a026c04d14f1111e10a8292881f0afc4a342418dd209021e6c0d101a62eea180c3011c090e6e5de81b917010e5e4da89e086bf089c064847f012201da120c6f70482132405a429f9c72150c75142979e52425a114c229088d090637b86e90e461324266420f8aea237a098c6070c061c82094c10b0d9609d40998a63039a07444c7812902ba2832094ca63039a0f040c9839b06aa04a40988b0b180e28343a290dd027e430c5f68079048104c63c390f3079a179a085c6cb04ea04cc085848506aa0a7c0e6820f081e0a5c098883b0fb1083e14f81d1039a0f040c983550736036414b890122a604fc861820f00f226644cb893f0e8e090610c8240853f0d541cd8397081e04c41af82b3053e0fd43c3836f079a18ba1afc13106aa0e5c207839b052e2694517835f07760f0c30d8a4686bf06441af8599043202141ca892514da23643a287bb0c9609021cbc6cf01b2454c3cf85968483224c1cb869104810a7e14f80d88f3f1e1c1aa91530ffa0d7a317c639134a29b45378a5d0b8e145a2cbc915145e22d4536410b8d96042c0e881cd0b2e28141aa840f1301165e86e84bf839a26ba0a4c1d10291103e09f90c3011a025c18e8182853f0acc1fe4205853e3fb2085c6cb04ea04cc40a810b14ad04c61aa879f0de60814094410b82160a5c1af90dd0216269414b89e501ba04c42cb8a6d14de0e641e1861311c21f844688cd30d1a103c558856b14b9103e2fd8355031a13d4092814320f2062c0d288b3213201e4115862f081e12fa40aca5721ba1b3e4d281d7122919ce0c684f50ce60434160c2350315090646788d70412205416086cf0481145e0c884770ec22384468845b0a2e39523c4ce451185165e2ce859713411b2e09986cb178e074c53146cb82661b2c0e98788900b28242b589fe8fb328143368a168f131e243ec87d583b624523c4c1d913491b2e52786fb0fb21b2a37dc1d112ed1b2e0e689f4880f339c39e4275963a091e0998a35039a329c4e742439db615f409f819506aa0e6c1e382c5080e090c86a406f982201bc123413384ea04cc3658b1d0d7a2cbc1e58ec105660c4c5a18565167d1b2e13a8133163a2cbc36587d7139d1b2e0eb894e8b7f40e40b185df07b2219485b874f032e08b43cc86fb06b6049c76b8c71113a16fc40b405d8bbe065c02e462195ba2db44498b7a826704cc547432991c223948c287b906511246541917a82f3065c19683a901de3b4c432892b05ce12440d58383099a05640f0417590ba05d43879092809f013c0bc41338266232c09988c1026609d42ef83d90d963342099c275026618841e58ec10566078c1898ac30aca2af2310c6bd170a0fc2229c1b9170d0fc65e38565178504ce13a8133064f075c49642e383ae25da099c1330fae078c561871d06aa3b52099c2e313ea0d648a990dd014604cc45c8789064e128c5ea4327a2a61e2486e88d311710b8e17189f911ee0fc406c832713e2277c0dc88e50f72114c63689ec88a70c9c4ef81b911ca1ee435980bd0aca114c4f7880513d50fc615489b685c704fc1f88577074a0d6405182e30d9516e67f689a68a7b11dc8c283298a7a136213ac621163a0ca431087d503b223e481c90b7018e1c3c5b6827515ba08344ed427588ee139c2e280b7076a0a7410c827513b61ab409e888f031901763c985b900b91f56194862111f203745be8d6103b21f543b086b311d21ef448189db041a3be48c388fb011a1124387899e920735840ec83dd0bc21e944ed820d0d4e007475b48fb93662b647d2856515ad1f56347917b13ba2a0c4eb420d8faa099419681350af6083247cc3290612188447c46fd8196031c37e8f1b101e1efa47cc1d913b523ce46e88f1969a06e459148cb8bbe0f6485b8865018e216e09b8c8490430a744df480d853a2c52310c32903b218844d747d1938a216a3c7c1d9142d0fde42d83f714051e36506871d8aca2822310cedb2186025c04686208d7b20340a1867f82da0612194c1db03b20ca433f894322a623ca33fc32903b2076c35e88f50f4e3e944b089590d6619fc49a871981b21c2a33fc78d0b8e0a7410c867f016e1c5e8bd870b8aca2b0a35ed15311dd10060ed8900865307640ed8329128623cc3e88233158615944a5432983b60ca44ae81d903b60d640518900865307640ed832912be24d447a878f0802258435d828b12ae14343e4428ba072058c85b82f10bbe1d3c0cb85bb0f5e0a2c232c0750b261444305860d0e161af2200c219053a257c3c78401074e255a200c5c712be1e3c359867f016e45ec56185650f5e2562194c1db07ba0d6419488ef21ba430c76d896f0aee1b04861807921ba0dbc1ec828d1336250467089850db2232a194c32908023b6c2bb83a521860d6436082e386de0b8a200c1db03b21e3448188f10e2e23ea194c78d0b8e076c0ec83dd21ba240c478829d0432) (ReplayFast.packedGroup 6 0x2be07780ae82fb04b413482b5065208fc2b28ac300ba45ec8bc83650a4e15e405b817d03c6221c09985c71ff61c043b888e111a209bc00c82cb03b62cc442487c6859725440f28982847f017409682b5038e1c5a0c1c16b06a608fc09e8182856b04b402e80190b7603bc385917b22f231841b281b1014a01448bc836502da078c780855f1f421cb415a891d0b6e39cc72180d51ce1048e359894e81df27cc077816310a61c3a077c3d50f52070c09a80ef0b02048a057c3d5032e1d3489f91871df2211c1d680af044e0caa134c12d0e16078c55381db126108fe769816b10bd04b611f8b0700ba08fc134813b02660c241c7812d180600fc165844d18010b2e66287c117d104b6096823f024e2f0a134c13b167d08fe096805d027604cc3478565059608fc6048331180d08fe3478127178d04b602e812d027604cc184868f070e2c9c17a823f16122b3c5828aff15c21d8438281e505860d0c0a488e304d20c8211fc12d027604cc184868f05fa2e6c59e8be5068608fc3e48bfc85fb04b409d813306122cfc11f82fd17422e441d38b9e85fb0a741c38343029230143e48bea85eb017434782f50aca2c2a17ac05d025a04ec099868f0aca0b2c11f82f5174e0cc45d242f5853a0d0c64f844905ea302a165c13b0d1e2d0a11fc13b026604b489f8ef9024a01e454b8219053a0e1c1a1823f08920bac42786d910261de432d412d82763b4c1a683d106a615dc096836705962d1209dc05f08a2033c2bb858302d2058c27486c31832005a04dc7d1138a273202ec13b013618bc02e80b10bc20bf40eb81d912fa225c4b98085024e13f4353849d1c250bf609d809b0c5e017450088fd0d9e1b5c17e409b81360856178870a813704ec04d862f00ba28240eb897d010a263466e889708ee08544c5844d0d221e4210ac09b027628240eb81d9024e25ca04dc13b07e204ec10a832901361adc47b89b70552271a194c0f70e150856200813b80ba04ec85b82f1018e085419481d90bc216fc5e1435184320eec3a443299412085609d90b7018e0bc402e85e1042a07642b285bf178d085609d82f10ae904ee02e813b06a2076410a832906ae078c5fd435797662efc8bd80f7016e07945954329978a078c5ff421586a2076409d805d19ba00646018be706ae17a410a85c308ee2cfc3b086b306510d5e0c8801916b22bb404283571656079435880b722fa2e0a1abc39108a2135c0a78b83058606e43ac88e106821f841ab4351827628221a3c29d02930d0c428413b80ba337400c814903b204ec0f185c50aca0d1c1a88395042a049c60390bf0a2e2b421cac1e317d90d460f18b0f17de42fc0938c0a868f006410a813286270bcc59d413b8aca2f4c3a385c706a204ec8be817d016e2ed40f28b2c827700641a38191062604ec5778491159904ee44385c70322219c3ef87e911ba1dc430987010b8e1d1c5e4813b0a063fea189cb8115d60c4c594435180320d1c0c880f7176a2bbc042886708ee1f7c3f2884510de14544484347826603dc5ad41498292078c3c6421588a2033c158816902c6041c1a382a4829305241e6814904290c564dc849113790a0e1c789cb13da278414e83431f09052607b878c80bb006402e81490322075c0ec84530d7615ac317895912e6259c1ca81270586262c3a286bb12ce42dc05b879906a202d414d82830d5a0c544a5456b80ba05240eb845305e215944c744538292075c02e898907e307640eb8191003215944c7817d03c603dc4b186b7127225544a28313946615ca0a4c14914110bf60938a0a8293026c02e814885a323d40ed89d4829324040ed89f480bb017455e809b83c61c2a02ec14903b201741788bc303b20bf202ec09b00ba05240ec8b2f0b8a04cc5e983c30d661dcc47088d1104505264fa809b05a245f435d814885a3017404d8019075e04cc4048197042a1d3c85b903907b2053c0b189cf076a208454b82c306860fac426883106461c04266815982b20b4202ec09b0626076402e845302fa0fc2229c5c502660644597845322f20ec45e986b30ad61dca229cbd3165e0644229856b91c22bcc5198b8688a7114c42c431381360c4c02ed03905e2058c02e431381360c4c1e6d17d029302dc4fa8a1707720524472881d139e208435985b88627026c10ac9f502662c9c50b814911d21ef410a83019042273a10ac3870fd60faa0a4c761139d026e07b8451019e0d7c387809b100a076454e856b1759026e04d860e80330b4c00c8149026611440b48359042a0d7c5dd42fd8aca2f1a10ac5e1003205241698133042a0d64228816302d2017c2c284d7019e0d141ea9179032e186c3d2818d028604dc11383010e7623342b6869e848f20fc502421586b211440b4805f0aee135c06783450de6343c0128f2517ae085434a4149994e052430d8233934a07645274229983e348476880b28033186c0a482d30626454c11990dd079a192c17e8019048e1ba40944019a1ba430c57c8d01027e0d64114859700310f3676d857706b20b4c09983d5079a3b22374c565145a297c45a89108c9729240ed890e85fb0c4c2f490dd22a6186c0a485e10f4a1a9c27e8eaf05fa1272189c3130c951b3e0eb81db13dd1b2e0a1818c8c97186c16988ed02660f548bc864a8d6f1adc48281d912f51ade0eb81db13f11ad646e86678372)) (q (ReplayFast.packedGroup 6 0x33c01c849d13020aac51840cf80ba1ebc057c9af00720c9a04dc03919a9017e0a284190a6d00e602f90b7018e0d1402e813b037e00642f080392072058c1ec85df10ca1aec85b874f032e16fc638809b075e0564447409b8f2602d426a8681188900e602f9039216e031c38783d90bbe219402e8f1b02c6148c20c80391e3631c413c853680bf033c02f80af0136017409d81bf03d62e4c5718a4513c5033e06780af00be026c0f58b97148a2b9a067c0af019e017c04d805d0eaa06fc0f589e9072e233c46e89c4819f033c02fc05d0276026c057805f025a04cc0df814902fa2c2c1df85c717da224c46788dd004e1dca0bec191161e2fbc1a88b46829326f41fb89cc825b017c02e81bf02fa0764165405f815e017c099812d0372238446888e50f720efc161809b00ba06fc0a4828311260a2c5694283815e1d14099839300ba06fc04d88d1029206443e58b3904322c020a4ca8d140904b6057809b00ba06fc50b8bf9148a2c5a02fc05f029204b45e94149862202bc2cd809b00ba06fc1ee838d029204cc15681b911c223a40ec88d10f7a1d741418691137d0a0e14189b8855b0d0c0ec89c3140e1f244e9414980ba06fc02f878e827745ec06580c71e3619fa057c0af03d62a5a067c4d7152d02be02e809b019e02bc0a4813b05fa323c15a8aee8277076402e81bf137a130418a813a8293033c05785c702920efc02e82ad0322076416582b1146623843b887011852301c6478bc68563144c17a81e322f2141c38f82b116610bd65558b2c859713040968bc6855b033c02e81bf055a0bd464789f1056b45e4283871f05630d943e942ad819e02bc0a4805d06860ab4611813a855b06fc0be413b837e065c4e6813b13a105f62608a0c829301740df8019026613044ec8b75191e07645ad40af80ba033c05781bf032e284450c813b8bba45e40b685070ab63fec38f874d0b6a0d941568592819f026c02e81bf019e098c099813b0372238447287b902fa05240ec82b105162baa158c3cb05e62c0c145c6b309ce09a62e1853c829327046478149136d05f602e81bf019e0eec1318133058604ec0dc88e10e8e31d40c8838f068e27d41e582f3142904ee02e813b015f07645e983cb015d04ee0df8a16819f05f402f89cf02fa06e40ec805f11c2234404d8b2f07960bcc556831280bf09a416181b911c620d447087e10e0a0efc02e809b00be1144067813b0b06053c0b4887906460d04096818d18e20494113807700f22a6c4d5859907220692134c019026604ec09689db03b22d7a0f5c353081505f602e817d169e323c7d28b3303b2274a0bec13b142e04b40ec8bd2825b0ac44a440af85e6303a04dc01900ba07ac04d812d174605f4184805d015e04cc04d812d18120f0c013861311c22c2c5198191141905f602e812d013602bc5a1412d845a13d40be409b856a006402e80af026607ac09683930612026c145805d0eaa00640f58569171e09a40ec835b170d0a2e02e8309003202bc0f5812d02660e4c15a82cb013606442cd81b911c223445198e550eba1b6434684950515026e29d859b01362384468875d0eb61a3436c84950ad227fa165c05d0612006405781eb025a04cc1c982b5059623c42cd88e111a239543ae86d90d1a12542b48b36859714ec2cd809b11c223443ae875b0d1a1b6424a856913910ad600c805d03d62eac02e801903d604b415a80af02660b2c58b83bb058606441c9859b0e8a086410488cf1caa1d7436c868d092a15a45f142cb8612285a15ac05d015e2d320f5c5b31da645f41a6816b0b06031c53b83a103d6005c78d8c5e82930e1c0a481d910410ab633083fe82fb45e48bd836f0df904b602e812d02fa02bc0998309055a0ad4165876111c20bd40c882fd14662e940f18b8885fb2c340f18af485eb27dc0f18a0e859730240f18bd2856b00647fb880d181e1d8447487bd1f0a0d0c0ec89e6855b0174057812d02fa04cc18482ad175206e44708a15032228cc58a42ad825a303a134c4f508fa35040c580910e1d05f60578b4a825b017405781330612323c0be812d045a009c5a18ba3178e0eec1c383431812184c47481d90f7a20847c2422d8a0e1ce2096c05d015e04cc184812d045a15a45c7422d845a2bcc2b489eb17620644358422d845a09a2145c56915f909a60ec89be845b0e1c14e81490f1d08561c38148825b01740578309025a2cba0bec6f1092a103427a83770d361422096c1d9139d02be02f845106be16040b481630ef9017602e80af05e208543d3812d02fa08b4600826905160bf44b9428b83b62622134c97d03b62eca11fc3430f91085611f805d015e1e9c35d817d027604cc81c8163216e1efc09e83d90bbe21942748d5d042a30045e18a9706861f24583423f80ba02bc096817d17cd085602e813b02fa2a120c1cc9f152d05f610a80ae825b0c24077828a815f09a411f805d015e05f409682ad030509a60be8c02847f05f409689888307076c59582a915d902be0be805d01de04b407b8ac3003202bc662823f059609a41c98183056a0bd419081b911c223443e043218dae2b8217ec6d70bcd0bd60778ab6859704b40be805d003202bc60042b5825a05f402e80ef003202bc11f80f7158624ec4be898b089a233c46e8183184d09a64ac8ad716d21b5c5b8423f931a301458486d717d5) (q (ReplayFast.packedGroup 6 0x245200cc13303b617ac02e81d901a624040ba85eb00ba04cc0ed8019044a00e406c898f0b860f742f08f1d065a02a40e884ed01ba13f409187a50c263be447280930f721c3c71b85650a8625f423b84d881a704cc0ed80d283a317ac02e80390266076c00c85e1015213b406e84fd02463ac20bac13303b617ac02e803901b2263c0e983dd0bc223fc78e8565122104ce2f5805d064e04cc4d741658bd60174480413382ca17ac02e803901b22b0c78e80a903a209040ba80b70aca2adc2f5813303ca2cfa0e8c28903a217ac01c8f1d041a2972144c5eb00723c7402e8989041b17ac01c805d0e3105964fa85eb00ba00e406c8ac31e3a059443f828882cb17ac01c80a9041a3c7402e80d915860a9405e8164854b00642f582b485070d940e142418bd621fc01c420d855625da0ebc343055905e60b590368267006460140d38bd601744cc801982f21d3c2f581d70032034c1ec8133216e1b84326835904821b6a069c5eb00ba0a94069828283af17ac02e8179054a17ac0eb820d007205e443f8132841b05e4152820c83af0b440ec81d712a90836106895503a228ea106c1d303b624220bcc2a50bd608340bc88ef054a17ac10682e3054a05e44fa41f5817607d20bcc5eb00ba05e416542a3854628ba165c0d30bd601741658179054a2b0c2f580391e3a0a262b2828882f30f642ef82d30e9e17ac01c887f02f10b2e2f580d900710a9670b82a4855717ac02e42a58bd600e2107c193041d0a2e2fe896483eb030c4a8407f9e5a281403f8b00835b3fd40fa81ac81570f6c0554269983e033a0f3c70f0381073621a81ab80a2041a0b2c5651655042e0b2907a813b11dc545886b1525017602e81cd00720834159839d06b60fd41b8809d0142097434683b1092e1f341458c5900ba29b466988cf11ba0b043098a6e813b00e410682b30f9a0e7462c805d039a29bc106803905660e7462c835b07ea1f3424b828b00ba073416081e7054a04942e283b10b3a1dcc04e88e105a606ac08584fe83cf083401c82b30f9a0e7462c805d039a0d6c1fa836f05560a940928a6f013b083401c82b30f9a0e7462c828b058217141ad83f5076201742ce877311c202740d5c8d10fc20e6466981a50d1a01e4874409d80720834159839d18b206ac02e859d0f9a17141ad83f50762125c14582c10ee623943dc88e10fc2296404e8a4104d202dc1c88a6503ce041a160c9e51469068e0d188c50dfd08361068aa2856b2cbc5e981e517710aae1d1863883cf01e404c808f03ce0692106c1d900b9079e09281e68357138c273810f0142295a0aec6b3165d032e3bb88b0806f42dc81c863b0196031c0b1870f1d76038c01b825a825326c45de40a78e2622c4053409d946e29640f28a7080bb00e402e809d007201741ce82b30f9a0d6c8648c59134a0fd41b78129139e285c0ae866d140905761ce835b05660fd41b880a10ce643a412b88051c3627f402f4129825218e438e409d856605741ad834906e20aaa02ecaa300ba00e404e83a90356049478e815d1bca08340e982b514da297413786df0aca2354531882d05d61dfc54b42b583a628fa158c42519c501764fa805d041b00e410689ae855b168434c42ab856611b20bec00b02f9042e29d810a82530b4c094417d801e203a0a4c4f70c2d00e601c81cd029100e60be8039048a26ba057cecf002d00e605780390556074449f42ab807202bc155817d066a0e7c1ad8f0921922c0458b866d15a50aae01c8607015f02bc01cc14900720744496429f806a063213ac2c1031900e60be829f073e3c2401c833506b6432413a8c0314ba2f9c3368b3e84eb0a7c0be835b1e120aac1cf90c9066a00e400c8565055a1d1c1588193078a09d41c782b50efe2a5c1618ac704de233c104821915110ad60be8f0917da19b45a14275803209d43368b6c8563006401c817d053e0cd41cf835b21920aac2b282ad0b8e1d1c0c6813d026a049478486a7198a28fc2f18a6d14ae28d42fd838f0fb61dfc34882190786233c0468a9711ba3c1c16186990ee215e42bb820906321e2468d42ad94de30245be8c0f169a064c3bf838f0e8a09bc10c83c11f0e2a5a155c17d06b63c2424b913f1df203e435f8105031605c402a846b15750a7e25f814885170d6c864428992e60744525417d82fa2a8a141c6fb149d09e61a9818a8467050416f88bb006202340f3c31d030905f60e9814980722892093c6bf227d046e1a98bda81e70ba438181e681db12c429940d383a61f52068c18b019f04640a640af807228ba04dc165074101760e98232807302bc04d8039019e017409385e109fa13b4353824501621e647578e1501e6127204dc0af07b2177c01c805d01a218cc04d40d1815e017406881411a6a4584018811a81a3017405784cb019e00e42f084fd0292017400c80ed075e02bc561817d01a6034478d83d90e9e065c0c6917f111e10542098289002e0b3c264411b8a6e046c61a84cc82fb00e437c40ed80ba00e405780cf0bc213f427680ec829342dc05740ed87b2132c37886370f262b0c1b380b502a6311443b84c901da18c4331829f030214da08dcc35023504b616183430eb102be01c805d0bc2033c0578fa5048a1e9409684fd0292076c57941498d4e05242788eaf03b605663488bd08293076c5dc412d815e01748b080791f4a) (ReplayFast.packedGroup 6 0x73c5b0406f8f3a081a027c03f007211148aa80091486073c5b1403f807211148aa800912be25847d288370f3a3be43a3895912123f7c3d885f700f2141434681e512ad00e60ed8019001200e43eb8b76807300fc01c804f06b2437486180a31db601e42bb8595085a01bc05e80d9027e1b643e7828c827f0e3415081b10f1605e4091c84b0eb5036600c90dd02ea2f3a05ec01912ea26544bf893d0f1612d2037c01921ba454c4c98bf31622234c606404f801204a201cc009007e04a405583a521ba06bc027806f039e00e2037c0190d8e29345db8bc102ae1734282820e809f454c06c403f801200fc0948243094900fe00c8009007e3b4c35d804f0aee1c0476d8b5d076a02f201fc019001204a41d2813f0296117c15386d901b201bc01f90dd0246073c52a885714d5048e00c80090252052c1d2813f08be1b6415380d900de00fc76d859521ba29345e7824d176d00fe00c8975132a261c1c6878b0b4200fc3ad406f874a04fc1a982c521aa065466490c321ba01ba06cc01914d20364091412980322dda05ec01912b62de42e580bd0d661dd4472881d0f7208146368b6b15b5048e00c8bcd22a62d7206cc1cf13250026169800903b2232419285b1024603640ef844501261e1c48e81ff02822cac5a082151641036609181d90b62002446480d903be11143c3826f11e6233a091c1d90b62002419288c90a7606dc0fa81230252077c3c3891d03fe05046018215173904a609181f5001203640ec85b1064a23240ef8787123a060a091c00903b20c9409181ff02822f0a091c1d90b6200240ef878703ea14ec06c81b7064a176413788cf11ba2bcc2b381230e122eba091c0dd123a0aec3aa86a7025222d4348897b024639d2106c3650a4d07fe2d885d91ed2218c75e41f5801207641698092836300645fa88c71625013e769857706a645f40b583d1009d05e600c8b95116a2b92027c1790672013c1b38fd90361036600482d301b207d446483250b6220dc0ef844501262c945988787169e247410a41f580322d2406cc0d900120b4c0ec88c9064a16c441b81df088a1e1c5e882a10126303c10a82a915d1024e7a985b103be0c942ec83a902be1f9c78e832d012607d4009816903ce0b9c028818b0e6a0af425c41f5815213ea0dbd03902c60f6485b874f0b6217640ca86c10a3645842324175976e234c5784061887a018206cc019001203644a888371299036606c80ab0b620024464883703be11144b58ab50f0e08544cd40d9801202ac192883712f1026e3c58a6e8013002451240398032299a004c009039e253c01c800902ea073c222820d03ea00e400481751e3a0f7415d891d02823da40e784450eaa14ec0db809b1332139406c409b8282026c7b441b78d4e127468086c515f238840db8e3302fe0d4c0c6409b86a6026a0fac009039e002401c81f5041a07fc4a7420d8f1626620ffc1f51312146401c41f5803211144c84187850e298204dc09b100e061a02ec5a10dbe123424787f70ebd00260048a35001207d40ec80390326173402e839f048a44245a68b3f0a0a1e8c19d86e3152e42ac0ab8705077a1fb43f7845b0f6e134c2a6405d965e002651281f503b200e43a2819301720f0402e839f22121e8c1ad833b00122a5c16183bd0fda31d42fe8b1680130e7c19d82db024a442412283c1017217340c9822f0152242c21e818b029e06ec3f68a97001217f460140098586234410b882b0726141436f85a108b61d7c29482ed0916002202ec1f50172076401c8755088a07fc48e82bb041a45845e98af303a61a9c02e8bb8841b24745e98af31786074c10c86df04ce2ee20ffcf1d01522f4c5e18bb90b4209320fac915129e064c0ec8039072625dc1cf91090f460d6c19d81f51332048c06c8219094225a20fac39f0676442412285cd01522624282818b029e07d4107828a83eb083c4c240ab8032264201cc039015607d40fec1cf14d907d64cb80ab815628d40ed8445169a1d1c1d6847900f23e943ce8fdf0d1a2cfc28287b10bee2ce40f2c4e30b3e15120edc019169102ae1d6803907ba076c23c80ab03ca1db40fa82a10f3a3f7c1298161046e036c4f286e31c4507d6055891483cb00e40ed80ab088a29ba055c3ad08f201e47d281930b9a073c05587470f3a3f7c34687b10bee138c4c489810a0a1492055d13f075a11e43a683dd032a07943ce81ff1fbe111405541e5875a07f44cc41db803200e453381758032073c4c840d98bfa24da01cc17503b6076406c8b4b007205d40ed81d901b20e7c0f2833b14da1acc0fa90ab1751076e0ba8133169605d40998a6d03b600e40ba8133048a0e7c05c81e50676300435990ab0a7e2e620f2c17503c31e8c0ec41db82ea04cc4cb41d980322b120bac03902ea074e054891d057607463b680db01ba057471188b7121a1db406e8945024642c20bac03901a62f445278ef91f4a44fc09a879d1fbe0924129868d03fe01e48c383ad0e9a1db4169819502ea0584372823702ca036c45b8353015e024c48e815d1c4505d63a3897312e214142cf85f709c615120b2c1e11a3903663d08efd1f9d00e601c80d9007204ce1f0840881b30cd46074039803200e4069826117a5034e00c8bca80bb05643628e2080732f342228bd4803304cc0ed81d902ca04cc0ed85eb00ba00e40e9801910fe))))) (q (q (q (ReplayFast.packedGroup 6 0x28a436b8a3c80430764004911d03b211142d88021007e077c0b085f70b02013c0548efd0976026c041803902f21e2c057409b8b620504076916081072f0c2b38bae809f076401f85b103be008400480830a5e03640ec8021007e020c051804f0b62077c2228039030606c201cc0bd013600e2041c04f007e07642d8890b03be008422283a902be3c7475e812500de2b240c18ac90fd60742027c03f03b216c40ef80210012013c297808301b306bc8b0836515f20afc4fd408383b2008401f804f014611142d881df0bee138c5e9874712ee2f445e18bb9149e2bcc28285a102b2020c2a240a380123be47ef8cb7038e2be401282bf088d013e01f81d912160084222815f1e3a01bc5e98239009d01be2d8806f01f210ba01fc1d9007e028c8b085b102821c1c84285370b0212c42f940a383b200fc054800901de1e743c38021088a00e405180af815e002407780a9036e0362051c1d9088a00843c3879d001200fc07780a9009e00e601c83b7017a266454b8ab30686073c0c3403980122e2c5ea8bc512f6028c01c826e807f00840ec85b1001200fc398810b0a5e0afc0918141035e458429b836515f200c47ea89468247076401f87350b620024085852f057e074c3ce8787004211140ba8123036306c405781b68247048c0ec41d3801214ec2ec83d508b2070c0b48743052e060423780311ed1042e01f834103b21e743c380210b62002414283a91e3a3af4092810b03a3013c0d881b7152e073c1568a5c836f0794333410b83b216c41d48ebd024a3c7401f83410f3a1e1c0108445181e2a5c1568c0281b3042c057ca97039e0a8c10a404f81b22f4201fc1d90b620024057852f0f3a1e1c010844503a6013c15f803f001206340c5813d026a07441dc853b036e05fc356804c82d31764412403f8a7600240ec8021015e1e743c38445031a062c09e813503ae05a401f41d782fe07463268458809f013c5e881d11dde20420e9c1af22c235041b28af91faa103a0e8c1b915e60e6c36b8962809f2f54027897a836f172c3b988e111a206c413781e5039e29720d8c1fd0215036640886b5119d02be0ec8f1d0b620ea475e812502be0024142879d0f0e0084222818b0362036414d80ae81b30edc0a7804d0d5a03620d8c1d91e3a048e3ce8787004211145e98aa507262a6c2d28a9717861b7c091414b81c62a6206cc0d90b961dcc471883518aa2a5a085c96b17ba245a06cc0bd152e075c60140af815e085454b40af829625b4286899b055a2632010c35301b2076401081610b0617dc1a985b1001202bc0548efd09760afc085818d031608d4434914722ce130a0c1c78b02f307f44cb409b8136073c4cc40bd9336073c53840af83b200840b0858306a600241e788c9088a16c405e852f02660afc0bc8f6908f204f409a8367015e01dc05b8183036208e415f81ad007e0ee456381b71c8639ac7058d550426073c50d41b7839e0a8a0d8c2bf0d4e12744988ac103b5060e4bb823917a2013c0c187010672053c0e9418397a206dc027417986a60f3c57c8fbd15f60a3c7798ef10dfe06c439d413380120f3c65b82bf0db90086010835301b305040c6402183b21e741a988c90b62002429d8195004202a44f980d9057e042c7c8818d031605bc11a88831d6a1e1c00d818282170d4c222810b03a204cc1b4847881b3076401080a902f21e743c3835300120f3c46484f301b2089c04a902f08f202dc1b382bf1c12076e497890703b6079647088d104de26220edc989049615ba0e8c353079e0a3c14a8ef31de23eac37f873d03630ccc0c5402182f2172c0ec83530012232422285b10a76065405e852f03623da423c813d026a0d9c1b680af111a0afc01080b7110624b40ed8e08836f2f440e881bd036e23820edc79d0f0e0f3c27185ed0b26140c3688339029e074c56381cf14ae0d8451741d397a2074425687ed036f23443e3826f11262bb2010c3cf00ee0a3c14a8687004106c60ec85b100120d4c05e852f0f3a05e42e58787079e232415f8afb0d5a06c40db83b90ee6238446881cf0bf506de0db8bd1072607441f285a11785074652486d7145506de5e888db04de233c46e90e3149d06c62e5897707721dcc47088d1125209bc4cb417983b211140bc41838bda21c436686d111d614420bcc8c902eb24c45e9814b839e289a099c0a5026a0632085c3cf0416221444640d993e61c240578581026a042a01fcc0f007e24c40e7804e814725ec528887f01de013e57b86d7177900fe48c8a2314b500e64678ec510e5002601c915500122c7401c9155001200fc192839f22360f1c0278a3f012717f45a9403f807216c48aa8009009e00fc0ef80930f0e25741548adc807f013c01f803922aa00240518133015203640a58a3b10ae28f20a5c1cf0bfa2d42099c0a3009e00fc01c9155001204cc3c581cf055228a2099d15515aa128c0e98b5681b30d4c05e8038814700e48aa800912b9013e01c844522aa00245be403f807211148aa8009007e0c941cf911b078e04cc5bf8a410bfa2d5201fc03f007211142d891550012013c41b81df01262dfc4568ade809f00fc01c84450b624554004804f07521f9c06c8ebd01460ea42d881950e9a1e744998fdf04920592027c04f007e00e40049155123a0aec0e8813f839e28fa06cc353017b3b3c0af40a39482) (ReplayFast.packedGroup 6 0x4a40378046812704a40438a3f0bb2024c5b7806f1065024e0948087147e176404989db02560582049c5a101262d7c1c68129010e28fc4648b5310722c741dd87450322067405482f122f62df405b86150b9e1e2c3598b6d0ec211dc47088430fc2234442087dd096e3952049c5610251021e04989db03962d7c09481c90ac2257200cc019010d025600c8570812700645bb85b101262dcc2ea80d30be9024e00c8b77012611145be4093801204ac04a8bdf001204ac04a811b01262d7c09f8add03262dec057878b09ca2c72057cb7b0f161d1c0048b6f0b420d4c0778a7f015d025600c809316be2ddc004813f15ba2d4c08983ad16f61e2c5c68b6d0976056c04a41138e0a055c3a380090b9a064c0d7811316de2db42cf850508ee21043b487ed11021ed4256409380322ddc0049109073e127c5be833b01262c7209fc01916ee04ce7178020825700645bb812b147e034e3d180d2825700645bb85b100de2dbc316868f1ae62d9a037c06f025606fc12280d3147d04b600c87a316ed01be0968a3f12ba01bc5af82450392276a037c06f025b257409681e310022d7c097c1d513b504b600c8b77158600244ed812d0f462d7a096c1d512b904ae00c8b770b5604ac51f862d1f8e08b40e280a916bd04ae00c8b770f46276c0e58b5e81a700645bb879716fa1e745bd87870b6204b4132812b15ba046c119815b16a6034c5b9412d80322ddc01c895c825700645bb879d16f62dbc2d085b10e8a1e5c5be8b5f03261e1c1328add09ca2c7409585d50bda2dcc07788cf0c42320c04f84bc81df237407781b916da2d4c1a98a7e825700645bb8b7b0b423b642f98b6d0c42007427184f908ee235c5b3886f05b100e62d88edb0071048e47387f311ca1ee42e880c30d66237c15884e081ef080c49680f701c219e407687970246054c39685f11545048e51287970bae0584085c1c9135d03de3cb80f702ee03e60ea89ae81ef073c51240ed8f2e03b4079c3d705fd03b634e915681b30d9487340bd80321a9c60b8ac480bb16a43a2819100b902a600c8037158900f600c8a12806f00f401b87970bee13e47e585ab015202f201bc7970bee13e47e5857f04c2063c3a7883907b240e40a980b5183a13540b187110da63e243448383075e194401b8ab0817b298c529856714b902a60e5803d0f2e3f2c2d585f709f203b201ec09d01b216bc3ce88370bee17d427b84f90b02170405e80ed015217dc27b87470396298c52b8a5d007a28fa077c80b16dd03b650689ff01cb159c50440d9813a26bc06c81910712303c5be8745039629bc0f588390c2a2c9c5d58b4d17f20b0c14e8219010a1a4407240d9813a26bc06c8c0716e61e2c0e58a6303d620e430a8ba3168608fc5f640d98396036441c8a2481b3072c0c880d914da2dec5a586b103d62ea206cc3b90e8e06441c4822f0f1603640768615146a28743b088e111d2234463a87bd1caa0b5c1f540ed8f1603b451a8b3903d62e3459140ed8f160ee40c882190e922ae206cca3f03d618545a980d3971a2db204ec09d158502ee1ef84351972061204ec9af013a185438d409d935e02ec41b80a90e8e027205ec6f10c02311204ec837013a072c517409d8f3a17dc27c84e30b5e20dc0f483ab1e221a340e58a5314ba295c0c885a7013902ee4d780a5159220e40f581910b9602ec05e87870f16077c0238bf716962ea42ca8c1b180102f655c8ac70b52172c3a3883903d617640c880bd164623c41a182c3025a23844728477185a053c42087b9167e40cc2a386ab016e138c26d40bd8bb21acc3b088e111ca23443dc826f065e2ac42b18abc8177172c41c85d903222dec5b68b53163a16a4359847705aa1da45b3856316dd02a60e58a6e814b1c6c4d740a38b4a1d142e6819308ee1d8447088e511ce21043dc87f30b96237c35980c30a390176095850504de233c46c88450f7601742d1409596de159c5b3408394ba072c50440398042020c57980a3014a00fc0418039149d00fe0048ac30baa16ec2fa917b02da45e407b8c6106ca025423c4039814600245618039014a175438485390b7617d43c38445010600fc0c98b5f071e2f443a28bd3078a2a5c16180bb17861b7c13788cf11aa3b1446e8209105a12b40de90e3043608740aa81510636191c0794039828200e201fc019007e2f2a051c009158602942ea85b10bea1e1c01080a301062f445dc86d715e5029604180d28147020c0048ac30b7a10a4069409b80122b0c8bd820d22f1020e0048ac303b217542d885f50042020c8bd816d22f203dc630836508f2149c04ac0a500a23e848ac40838042002456181d90baa16c42fa879d0f0e3ff422280830e1214e404a81cf0546073c1db81fd147e29743ff8a96812b141c04d40838042002456181d90baa16c42fa879d0f0e073c5178a6d0dae295a027c1410dd6458416f847f007327cc0c29071012a0c72010c00915860cb405481d90b623ff40af8011002617542fa812f09f50026653800903b244740108039001203bc0378b5e807f1e743d840398042013c01f808303b216c4004852f088a028c5bd81cf16fa1e2c01c81df02d204f40c682bf0e6a074a057c8cf0c41028e010895c810707640048285004201be09f895c809f07643ce804f0266028a027c79d1f4a057c037890a807f00845af40399482)) (q (ReplayFast.packedGroup 6 0x80623c81ff849e0b040fec1c91151074e3d181d305ba0f24770911505e6446c05886a71ad22b0c1b3836910661b9c2c1868b104e09f419b81e5015507c606981c901690796353815d01d502ae055800712621c1449041d382d217c20a9c4eb156103d62d681d880af199402b85d5087503461d581d902a60342071caa10525034607181d91c5e0eac0f885d9031a03d460b80d081c707640718e9a823b0474090818481c707641d5815301c503d6006803303ca2a52071c17d03b2074c27c83ab09ee03d471781f10baa2ac460b87330176038a0fac79d03b107c620281d883d716342c4854f0aa20cfa074c0e9090601d408341e987d202120f2c00d013222f458c41db84ea043a0ebc45708e62ac20e9d14b03b107462138ab0815f11c405741c781c62ac20e2c5ad03bd06fe3b2873e8227044c43e8720837b15840ec41b98a0e34f20dbc55503b106d62bc84b2835f106c51081ae836710d400880130c3906c62c185f480531e743788c4503da226c01485f6835f1bbc33441a79ffa0762057c0af1561067602e81d8832317cc0ec418f8baa07620c4c83903b1060e27c8182830f107c20e863503d9060e0958275021905f62d781d882bb2ae42678a7c81eb106c51080f482a321842fa413f8746003426881f1061a095a09dc00d1dd904ae27c810e815f1174230844b1d3d028e17b8a88811703dc83e408582ba2f4a02ec57921f100360ec808509f217dc3c381231c5e022c159800d07e618543168ab90af216bc38f80a300de02a45e189f517a22f1c2e4805c81470d640c686cb0316046409b87bf1d762672006c1d91c5e0abc159904b010a076427c8e2f01160abc159829b015e028c0c6818b023232e40a68ebb0019028e27c85f70f3a01bc3c3835315461c6c05140af83b20d640c5814f010a13e42fb8f6d0f0e38bc15980a5149e2f4c1e085d1018606ec35987f8810b0acc551808b157a04ec0ec817d0bb2232409f8191055e022c0428ab90b3e04ac22080af0566054485b81e7011e267423a8a8915862a5c56485c9105d05f609f813b0396294c2b38a62827f04ec0ec8e2f141a159c4ff40858c2a021209dc12b03b238bc4d786bd0e3504ae15981d91c5e02a409f80a4814728544e78a97193e2822050cf2f2226004c005818b030a0d640a6408589ee028411d808502122c64756409d965e293c0958bc68117022c0a28139028e076404e818101ca050415782b3014602a45978bc7149e16ac7e5835302572f4c2fe8b8681cb1efc81940a3811602740c081d9208617542838062813b022c0a381d90316053c0a082af056608bc05184e309ee13e409585ab1f962ae4072809d12a6410c3c38a2502ea174c09d86b30a0105d60e58a1682771dcc47381cb0fe6237c4e740e597a62cbc52786b30b9e11dc072412b8b5604ea072c0c30fe2237a051c08b028e07642d582af1f96062c0a082b31ffe3f1c2fb80a90f0e1e745e880e5103e028c11d868d149e2f4c4fa8b2f123e1acc2d483e48147028c55c40e5855e0acc0d3810901420394051ca4f178e2f4c0518b2e811705dc0ba812b020a06340ec85630bee1604045412b82ea0abc0ec812b09f206340c28fff02120d4c0d3417582ee05d40ec818309ee05f20c1c2b302ee05d4007800b03b206340c282af02760d4c0bf81831a8904ee464822d1f8e307455c813b165e2ebc5e38bd30e962e1a0c1c731208505e61be822282ef16ac0ec417583b206340ba85810a6a14cc31a841f09ee3f8a0baced90dea32140c281210d5604140818589133a005c0b7870f0a0e06342fa8787068206cc15980a902c71e5c0afc06f149e2f4c5c38625178d056e55387051521048e2bd905481cb29245de8b29176a17f45c040b9912a3ff2042c5ad182a3b6201ec03d00ef07140ec403d994e24b40e480770f0e2ae401e879b0f42285c50a88490dae273c0c489be80ef06d455c81d922aa01dc41e81c506aa44e4879892d07620f240e489cf152e285c05c85d30bfa28342ea881b0af21e2406d80dd08ee1acc0918e250eea0c6470f407783b2455403b892d039e07244fa407783b2455427c8ab1182e02140ad8077141a124c0724077874613e482182c7103611042bd80af06b206340c58c1302e20c747dc865f00ee1bdc18181030d91056e0e58aa2810b07648aa815b1572021441f81cb02b1021635381d922aa056c1ac81d909f245540da8ab9010a3b545588ab9010633ac2018e9d07ce39e2042c4f909c627d45e8808508ee32ec36c886882b72bcc0e589be82af16c40ec4155886621ec32e869282a71e743e9415187e6031c0818f5310b600da09fd17b0e72040c2bc8fc6827706fc09d8493006d04be1f985d90b621afc09e87bf043d04b65108898825717642b1412980121e0456141138c0626b2077cb1714722fe2069caa914ad02d612389be8157127410080aa815f026469240939226403a043c38d1d5102062eb85f90be501be094806f16f616bc0438783147d01be0438a3f0252024c4ae80af13b601bc0ea8b5e80df04b40378b6f010e28fc0698b5f03c62dcc282812904aa0f2c049895d015e276c0c885a10eaa1d142ec85f50bee16b42718b6d010203bc05a8b7d0b96446c1ce801d0a1d03be05b86ad0b9211dc13884dc81a704a40438a3f0126257409780af864a00e2037c087147e) (q (ReplayFast.packedGroup 6 0x15e1a581d9031605cc76a81bd00ae13e467583df038e194402d80ac80af0d2c0c681431daa06f402b80af015a0f3c444888b0ca1015e1a5818b02de06340a181731daa003402b917f0482108a02bc00d03f100ee03e8e8a806f00dc0ec8081007613e4082810303b23da423c8369070a0d940068ef90d4e45843d685b1068206f4056844500ae1cd440d8cf300bb05740d14057801a1a9c0ec85b1047e0a6c10181c7152e08dc06980ef203e0ecc14c86ad1eba0fec1f58ebf21c500ee0ec8037010245542d8823f001a03847fe85f700ba17cc0d682450f3a1cd4398872b0d4e075c0578ff9083a108c02b86110c0610ec02a815d000e00ec32087fb11560cf4791403b9cca396c01d8e3a810300dc0ec808101ee13e42fb879703b213e47fe85af0b2a17dc3c38341047e06f414d80cb15460edc0438ac681ef076404084df010200dc0ec813101ee194439a80a102a103de0ec80f70263175410d90430a0e060403140f7801a1a9c07b80cb040503de00686a7083a106c0058603086e032c044c1a10439020601b808101ee07640d78767001a1a9c1a0823f037a0d640548237040202243c381628113061c0d180890261061e0c28c1f030d04c62aa873703da04c45f842018e6a1ccc05881ed1eb506be00686a7037a0d640548237040633cc0ad40f78102076407b8029805206ba07bc1d9001a00dc040822904c216bc3ce820901ee08040d0801900ca3a1a07bc7330c3e19ec07b87628403080475381ff1d1d08a61ac80290175087603e8ea483f310d40fc821c810300dc0ec800d09f202043018243045211aa121c0810c06076427c800d0c5608a40574081837a08fc0ec84f90bee09143c38341048602041ac80a902bd091660f88af04871cd40eb42418c0608a621d90970439080e03281a11d29068e3d6815b80ca01f474440cb847e00341204037806e032c11f81bd0c91032e0ec85d5037a02b40b086710d4613e408281030316063423c8171027a0d941b4801704061624240866b01960a6201bc1d9047e003401b81050bee3db40c587870452455411f81bd0485052e09a8f68806f09140de81d9015a08fc006818b031a307c08c817f15420154029810909f2068c3cb82470492052c0588fd10bfe056c01b8d0b0d2d052e39e8131083e052a124c18d0e5e02240a5c0a50295091e8aa814108f20d941b482991f563bc477987ab114d068e0ec823f0316307c0de80ad031a0464550810909f205fc029824510d2091c8aa814108f209cc0d1836506d23bc414c424783b206344348089031608fc08c817f00aa09140de80ad048e1bdc07680a502b7003435381bd02b5091e00681d9031a02240c5823f023205fc02a82450d4e06f465c81d30aaa056e0a582370ca2001c0ad8a9e848b076411f879d02d617dc13581050052062c0c68ef904d1090e54b806f144a2a8c5618bdd1591090611b80b5816a034a065c281019622c42b686b8816b072c05a423f831208ee0de80ac8473181420b8482846f06f4006815995e6056455c4233a1be043a0dfc5770af206fa116c49303a500260048ac2844f01c411342018ef605e474b40f983b20a6c16e8039954603e401c81d880ff080403f81d51349089e2548482844b07b40ec40958a4209b47818094844713e40ec421f83f2043210ecd210211086e2ea85ab0bea1c1c6a242198bae3b6210bc211216a121c78942158b62002440d8ac2842722848bf405b879e016a107c39d0675083644a881a841716ac37a420982621c9c33480250d4a1834390420787460972102c1cb060106c62bd81b084072a843574201839e01fa04ac43d012907fe22a8ab083e313bc55841e58ace2ac20f1c443156105e621f8ab082ab0dfc0bc403787ba00da002c557000904b686f812c8117022c0aa412f826a04ba0e9c3dd015100e60708038839305f437641b5801a193a0b5cc1703b1045e04c8c128227002c20840f78c12180c04980d10d49036e67981d6816318ac5f8408b83b22b2c55f879701161c4c821881b1eda054444a80551e621cdc26f84c48157113c558408b81160762053c6f7080d022e2ed87130f2e022c17d80f7015606d405340ab8e261e5c04582fb01ee02ac5ec84fa815b0adc00682bc811718641b2836f01160d64182408b8c320d941b78abf0f2e1c4c056891b01161cfa056c79705f21cdc07b811681572afc3cb8713103605441018ee3112901fe4fa81c9149d00f62fb81d8800b001401e807f08de02bc279808880ff1e8c7af87e2807b1e8c1ad8740800b03dc33780ab1f9e11a423381290e4a1e8c44d82dd1f9e001439680b1007a09ec2f8831f03c61aa43218113125a057403f8e191c1e381c1708e0c807b1c9439680ad21e635441e4854b01b624b406e824f007a0b02056c72d0232053401680d7015a190c06e81ff125902c608c833b078e05ac41e839d20ba35a406b80ad83ca24b2055c35b0cde03dc33c87a30e7602b41e48643207e02c40e985d904f61c5412a85f707fa0d8c353825107da0b340a88ac301560574003807f0032383a0e9c66f0f4602b41e4903f0c8602c439d80f70cee04647e782f308ce05440e980d7125a190c35383c9207e07c407540ad8f4603dc08c85f707fa119c06e82b9073a0cec1fc83cb01b60544561817f015a080449640ad801202b20a8c5d502a1) (ReplayFast.packedGroup 6 0x2c457835302fd01660068135007e04b407c80a70b023ce4057868d04b6032c0808e410062023c31a8ef1034606bc263818100b212ac39b403f803a003401f80f10d4e022409a80d3003a02d605a815881a745ec084816d115d00fe1ac86a7011200340e980f102b10076057813501d600fc653817322c2013c0a0811b1f4a39043d98ac3031a18d40448341044a034c00e8a97036e1e1c31280ee824f049c77c41b3804e079459f41b1840a28720d7cf1b034506b6314830b0e75015e02b81d8826304c40ec4029805207620d5c21503b1069610681d8833f067c0ec41a3841607620c3c1c503b1001600281d883072d940ec417b836207620a8c15103b105d60c181d8817302e40ec408b81160762072c0e503b104ae09581d8825f04bc0ec40ed81da07620b4c16903b105ce42a81d882df21c40ec416182c207620b5c69303b1058e24c81d8829719a40ec414983be07620a1c3f303b104f618b81d8826f07bc0ec41339aee076208cc25503b1011e02381d8822311e40ec41059f32076207ec81b03b103e641981d881e30b740ec40eb9c5e0762074cf6903b103867e881d881af3ffc0ec40d59f8e0762068c6ab03b1033e7e781d8814f175c0ec40958f2a0762037c5d903b1019e3cb81d880c317d40ec404b8bde0762024c5ed03b101168078025804a034448940438d0603a2020c657203e0c3c149403583b216ac386401f83e6076200ccfcb03b1000e0ec85850afa17d42c783810b1621c402b84f9003e000c00c8527006a0dd47cc874d0e9e04143d1874d0d4e0aec48e8d47019e24b201ac1d906ea163c1c0858b0b0a15f42fa805709f21d4c1bf87510e9e431414786450529007e0ec857d0006163c1c0858b0b0a17d402b84f9004100660ec85850afa17d42c783810b1621c402b84f90006006400f80210afa1d3429386a702ba35ac6408d4707c603c4491401f82660afa00cc0e11259000e01a81d90b0a0e042c7858b0afa17d402b83530ea61d441ad886d0e621cac1ac8043030201bc00f8559158604dc00c80030b1e16142be858b205232841728da88033035400c823c803f076427c87530e9e118c0338f0d008a03f402487fb114a22ac79a833d1e4603e400f863d1c3a18fa00fc01f1eaa01841178041057e341a022cd81012a374a021c35b03b216142be85f50702163c2c5805709f216141ba81c300fd00d60ec85850702163c2c5857d0bea015c27c8871006a07646a087510ea621b42c2857d0bea1e8c2c5874d070234f4001837506f6062c0c68139008a1c8c49386e700860154215833702fe05a47cc86c1015a3f34025404583b235042c2857d0bea1e8c00187c30b161d341c08d3d06ea01bc03f81691f3221940568fcd123a0112021c9270cca1b9a01ac1d90b0a0e042c7858b0afa17d402b84f910e2000c3a9875106ea1d341bd87a310da062c0c68119006a01547af873d01ae1b2c05381110d4231a4215833702fe05a47cc86c1015a3f34021892d137e075453a40d78ea2000c1bf83750e9a053464586ff005a097c301843b22f2035c496874d01d6033c0694035831a062c08c8135124e00d4183814c826f36742a08dd6826b11bc0e3413382660762094c65d024b10dc091c00d0355047e032807d1cd9044e006810c8213177406387bf02f6227a071c00d01c5041606e86a701a60b046ef40e183b2038409440f381e624b203fc07f125903fe0d080651d31038e018810e81370f1404d40c184420304147409b88ee206204bc00d01c500fe0ec809701fe00fa04bc1d9026617642d8809b025e3da475e8097011a1c3c14141038366182c21940ff801a13dc04f810e80a7194c0ec867b1f563f44185805281f713dc0ec40f7801a043a079c1f11571033e0e7815881970d9424440bd80ca389a048c07d00ca3a42043c07d00ca3a3203cc06500fa3a1202bc7870bde1daa029c49901e619f201bc4df03b1004682181d8801b076400884f7001a08642fb81230f0e00dc8aa8057010e01e407f80910476085c1ac816b03160634092813700aa014c057872f0cea342c14c86ad0196438c47087e1017a26ba065c1bd02ea2f4a05ec1bd001a0e2c0e581a50b522f42043c1bd015a076427b810906be033442d4057847e289201bc1d9002216b427b8ffd037a00dc08980ad00ae0bbc04f81351542183a02bc03703b213dc2fb85ad1ffa021c20681d9006e3b642c285870b5a13dc7fe8113037a02b400685f70f3a0ebc02b860f03a6086411f80bd01f6032c39a80cf0319032e0e981bd03b217dc3c3823f015e01540bf8119031a0d040af40bd8f0e062c1a0835302bd021e235917f08e60154040c7350315015e13b827f15420e0c401811f030900de0ec84f70b5a3ff40a481d3037a2a8a008c03700ae004202ec1c71fa60222008c011037a1dfc02dc1d3154500460ec81bd001a046c00887c51df211e47b4814b06ce04f41a980ad0d4e2234550877f021213e47a4805c8023076408d801109f2075c05787c50ce204247b49097027a228a008c1d90b6206540de885503ae071c0828103203e11e4056836706ca0da41b68299166a3d7400885d503d635b202bc037069607648aa818b031a3b540b9816f00ae016c7f48ced026e050c00680af017a196411581c90196084c0d1405b831a00340ec84f907be02f40b580cb0345)))) (q (q (ReplayFast.packedGroup 6 0x5dc0ab82230142008400c804b02ee055c0be80110446003408f815b07d22f4400e8757010e07943998725037e2f1a00fc001003200440808223001a062485b81c102320374889801e804300640be80fb0446024a00fc11f03d200ea00cc04b0022088c07f822300220034005800987d2000e03b8aa28003000411386090c0a004411180030cf604d2001c17b044e182407d8071044602fc219805522e61ca40c58539008e000a000c223003e018439a80012226062a000c0010012007c030873503c207d43c38019023a0044111800d023e056c01086ad0056021407d8ab9031a00b411184e30316009c075808d028204bc50e80ef17c2026c0d94027820203ec11188a903960b040f3816d011e009c11681e514f500ae07d800d0312062c02684e91d7602d2010c2230022038401d401f8002004407d8223026a007c28385510316000e1ac80030045007e008813501f6088c1ef8279007d002607d822300120182000c223001a006c000868d0446006c0ca8011020203ec0068061004204d40158d21003d00ae006837d04460dac0ca81b50132096402a818b14e6018c01a80ba80430184111801b07020df40cc836b032a0dcc1bc819b0022040407d800d0e6a1cbc0c68531005a06a405080b319ce045408f8e5720fa0a3c4d4401f801604d480f8b350a1626a200dc05700c1004611180fb2102003400a8e410c0a089c30187b31e72437c21b8767031e00442838057032a0dac1be82591a41005607d8223001d002e0d080651cdd00260fa8913001206342f2800b03ae007c3948433222602e2005c00b09f50026005873509f602bc0eb80091441002e0fa878700360084025800b002a1cd4007401583ea11ec010868d001a0004024804300ae00c400a802b0a221e1c00d804b00160634295803280570084346800d00021e1c00d81f50096002c0158a210067024c09a401580920054090916f00ad00c63c3801b03ea0084025800b00921a34006800108f6010c02b811d006214440c280330a56189c09a4033830a2fc4040813480631e1c00d81f50042012c005868d001a0004015855f14421ca409a400b8d1a003400086a701d6244c2198437008600ac00580550a9e062c0c28359006100860fa800d12262c7c02d80210065016e0718fd2804307d4049401f81ce01e2004c0d70ece036a003c00d001213ec07a8007057e008400f806a805f1ccc0c1401f803e001c00682bf004201fa00fc72f001201240068007057e008405684fb07aa00bc0e14009800e003401e8735001201bc06a80d101ea016c0798078801319540ce801f001201fa02dc29f0841001e067835b03c219540a88069027a001c32c86530c12003427d805b00ba190c1e482f30b2101760f0800d019e13ec0c381ab0572083c03a8ac280b7061c07a818d031600340d5817b098608d402d835d00ba00ee032803a80eb01d45138705143d01d6085892c80db030c05e406983c20d6c034406b829201fa034c86900bf451c0c6405d858207f4496405b801a0ae411883c91dcd00be0f0807f02da00bc0f28ac2805f01fc55e805f02d1001e01786530caa019403e8eab1d1e4204708805b1c9a017424284af0a3e001a02ec02f001a13ea02dc655005e01f40328e8f1b56194c0998f391842084425383a302d6016c0b787350a56063202dc1370591016639a818c805f0034017865500fa3a82027c0f5031e078403040378abe067c394857901f900ce01b80c5006500de01b81e301563a1a01bce9302f23a7a019c77b03fe3a12017c153125900ae0c78177037100a639a803c802704ac036810c8007002c20e818f02e206140078013203e32e407581610006025c015862300d1000e0c78029002605c40c2800f024641740018cb902c203ac0ab8195001610740c581430a7200bc36a8685005500be1f7801907b500ae101803702b9008e0078029004610dc0758127009e00940b9815d040500a6006802a804700bc007818f0a72003421b8609004a01640b3816d0aa200a402d8177002200cc011810707a6089c0cd8056804701ac011807500ad00ce006850b019201ac05f8056805f003c006901f086e180c01281fb03ee00bc019810701b219fc041402982da059c0078055001a00a402e901f086e180c01281fb03ee00bc08380d90107030458c4029801a00a202ec4370c06009420d820300b601dc01b80b480b700343fa405980b2003c0068185008e1eb410184370cc20694018802d04b607d40ae405982e206140238cb8807f011c0078185031600fc1ac84330c12182c21a81430016004c00681cd1636053482e819502ae03ac0018103219e029c0de8164808f003c0c2818b001a05040a38139028a03940988b1b03a603c4045809c807f003c006810d021e075c028806d1e3608ca018c0bb029a063c08e855c8057035c014c23303ad00760418bc2801f003c0148134801f007409a8f39001e06343d685e51daa02240ae800d04b6032c08b813b00b5003e00e8135015e003401f812d02ee003c3c38049037a00ac000805d011205140188d3d027e141c02d402b801a04b40bb802b1e721a3412d81011c8200c404786350472011c0c2852b0a5a05541b581dc808f003434680cb020a096c04783410302207c18e882903a606dc0af400f807e01640068135025a011c008805d001e) (ReplayFast.packedGroup 4 0x10c401180c910b5002603b8009002203ec01286550cae180c55c80010446003400c801b08362fc40bb818d00c21604017401b82a2056c048803b023e0fa45e98bc703a21dbc708849b1d1d006603b80090022196432b800101f6088c006801901d20444058836506d200ec14880a28033088c025804900120004006810701f618243018019032e031c241801b003a00040068107023a1efc03b8aa30012195c305801f02da00da00fc0fb023a0004111851103a63b545408cca8033012c024807700120044000800d020e02dc07d86570c122ae411184e300320334064807b0906006c28180a5149e2f4c4fa8193078a11dc2e787470b4e21043f688750376136c0a781d1006e2f1a00ecbf100b1006658c909f0076021416081cb11510046000800d020e03ec01286550cae180c11180a70f0a13340b180ed06ca036458c80950222427c05a815a8013088c00480670a92058a004c009001a0004111867b0c56041c1f680a30075002600682230082000433d862b134618a411180fb008a052c0ae815a8003088c00680110002063c024801919e6047c004809080330004024818f00de029c008810104460034005813501fe0fa47ae8b1b00ee293c597808500d90006000804b02ee055c0088223003200740508090803b01dc00f80010032)) (q (ReplayFast.packedGroup 3 0xa007c003000200340148174801300040ab809f034e0022005c73f0e8221ec02f81348013228c84b4003800200340868009000203dc0058003015e00f4006800e801705dc07a90de8013000401e800b00020034004800f8e6a076a005c00103ad00260008112800700040068191031e087a000c0030012000400140098446014c00a40018002088c09440038006002400a800104460492001c0090022098c07d80250c0601dc0008223001a003c0e68431020e008c35e8ca71632037c20f80730016081c0d88002802303ec00480770002088c006800f039a10c401186bd194e412c07d8001001a041c111800f039a) (q (ReplayFast.packedGroup 2 0x2e0028aa2800f000c0068001001e004c08680af00a2067401e80111e361cc40c1400586b6078400380050032002a003c35b0029001600d81e106b603c40d6818d03160014003867a8037006c23380ce8037195c00c8439069d00661ad804f0316063400880cf000a13ea00ac18d000a062a008c00d02ea) (ReplayFast.packedGroup 1 0x14000803912590006002800d0002000c0958011021a00f4009800f03ae02bc2a98051002e001c00483590e56002c05481670171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34342 : (runProg 6 (evenMask 217) (s34342,get4 s34342 0) p34342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u4 Z583 4) 16) 44)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u76 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u84 84) u120 120)
  have good : Claims4 f s34342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,Z5158,Z954,Z954⟩,⟨Z1712,(R (R Z5848 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6897,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z262,Z3718,Z262,Z262⟩,⟨Z1183,(R (R Z5329 u20 20) u84 84),Z1183,Z1183⟩,⟨(R u109 Z1917 109),Z6152,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z7725,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,(R (R Z4764 u56 56) u120 120),Z383,Z383⟩,⟨Z1352,(R (R Z5477 u56 56) u120 120),Z1352,Z1352⟩,⟨(R Z2082 u120 120),Z6398,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z2999⟩,⟨⟨(R u76 Z594 76),(R (R Z4872 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1498 93),Z5654,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6548,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3545,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u93 Z1070 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u97 97),Z6034,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2530 49),Z7113,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨Z1209,(R (R Z5368 u20 20) u84 84),Z1209,Z1209⟩,⟨Z1947,Z6200,Z1947,Z1947⟩,⟨(R Z2781 u120 120),Z7774,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4787 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5525,Z1382,Z1382⟩,⟨(R u44 Z2150 44),Z6434,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3051⟩,⟨⟨(R u16 Z686 16),Z5066,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1530 93),Z5692,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1120,Z5245,Z1120,Z1120⟩,⟨(R u4 Z1822 4),Z6070,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2577 49),Z7504,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3854,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1254,(R (R Z5402 u20 20) u84 84),Z1254,Z1254⟩,⟨Z1974,Z6254,Z1974,Z1974⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u76 Z498 76),Z4812,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1413,Z5571,Z1413,Z1413⟩,⟨(R u44 Z2197 44),Z6470,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z772 u80 80),Z5100,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z5733,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6622,Z2382,Z2382⟩,Z3352⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u20 20),Z3642,(R (R (R u4 Z165 4) u12 12) u20 20),(R (R (R u4 Z165 4) u12 12) u20 20)⟩,⟨Z1147,Z5297,Z1147,Z1147⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6118,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u113 Z2615 113),Z7597,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1322,Z5447,Z1322,Z1322⟩,⟨(R u39 Z2003 39),Z6358,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z2967 u60 60)⟩,⟨⟨Z538,Z4837,Z538,Z538⟩,⟨(R u29 Z1480 29),Z5606,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2240 u108 108),Z6502,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3195⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z5129,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R u16 Z1620 16),(R (R Z5784 u56 56) u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3501,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z962 u17 17),(R (R Z5174 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1735 u33 33),(R (R Z5859 u56 56) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2511 113),Z6974,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3729,Z269,Z269⟩,⟨Z1190,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),Z1190,Z1190⟩,⟨Z1928,Z6164,Z1928,Z1928⟩,⟨(R u113 Z2720 113),Z7736,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4771,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1356,Z5493,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6408,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4885 u56 56) u120 120),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u29 Z1502 29),Z5661,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6556,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5209,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1789 u33 33),Z6046,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2550 113),Z7163,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3797,Z293,Z293⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5373 u20 20) u84 84),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨Z2785,Z7789,Z2785,Z2785⟩⟩,⟨⟨Z469,(R (R Z4792 u20 20) u84 84),Z469,Z469⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨Z2161,Z6442,Z2161,Z2161⟩,(R u124 Z3083 124)⟩,⟨⟨Z715,(R (R Z5074 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6592,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,Z5259,Z1131,Z1131⟩,⟨(R u44 Z1826 44),Z6082,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z7530,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z329,Z3861,Z329,Z329⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5414 u20 20) u56 56) u84 84) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1982 39),Z6262,(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2916⟩,⟨⟨Z502,Z4817,Z502,Z502⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5577 u56 56) u120 120),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2205,Z6478,Z2205,Z2205⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u16 Z779 16),Z5105,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1581 93),Z5742,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6654,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3651,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,Z5305,Z1154,Z1154⟩,⟨Z1856,Z6126,Z1856,Z1856⟩,⟨Z2628,Z7638,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨Z1329,Z5452,Z1329,Z1329⟩,⟨(R u39 Z2034 39),Z6368,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u76 Z543 76),(R (R Z4845 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),Z5618,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2247 44),Z6514,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3208⟩,⟨⟨Z901,Z5137,Z901,Z901⟩,⟨(R u16 Z1626 16),Z5800,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6683,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5182,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1751,Z5883,Z1751,Z1751⟩,⟨Z2522,Z7007,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3738,Z277,Z277⟩,⟨Z1196,(R (R Z5352 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1935,Z6184,Z1935,Z1935⟩,⟨Z2754,Z7740,Z2754,Z2754⟩⟩,⟨⟨Z406,Z4777,Z406,Z406⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨(R Z2133 u97 97),Z6416,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4894 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5673,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6564,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3287 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5221,Z1101,Z1101⟩,⟨Z1811,Z6054,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z7312,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z297,Z3813,Z297,Z297⟩,⟨Z1235,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨Z1963,Z6220,Z1963,Z1963⟩,⟨Z2802,Z7814,Z2802,Z2802⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4798 u20 20) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1403,Z5540,Z1403,Z1403⟩,⟨(R Z2183 u108 108),Z6450,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z5086 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6606,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z5267,Z1135,Z1135⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z7541,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨(R Z1304 u81 81),Z5425,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1987 39),Z6278,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z524,Z4824,Z524,Z524⟩,⟨(R u124 Z1446 124),Z5587,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z786 16),Z5113,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1591 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6662,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,Z5312,Z1165,Z1165⟩,⟨(R (R Z1869 u68 68) u108 108),Z6134,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7659,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4753,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1341,Z5459,Z1341,Z1341⟩,⟨Z2045,Z6380,Z2045,Z2045⟩,(R u124 Z2984 124)⟩,⟨⟨(R u76 Z547 76),Z4850,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),Z5636,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6524,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3234⟩,⟨⟨Z926,Z5142,Z926,Z926⟩,⟨Z1643,(R (R Z5807 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2482 u108 108),Z6694,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨(R u29 Z1044 29),Z5192,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5935,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z7028,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1200,(R (R Z5363 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1940,Z6192,Z1940,Z1940⟩,⟨Z2769,Z7758,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),Z4783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨(R u44 Z2140 44),Z6428,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4900 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5678,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3582,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1111,Z5234,Z1111,Z1111⟩,⟨(R Z1815 u97 97),Z6062,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),Z7376,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3842,Z308,Z308⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1969,Z6242,Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u120 120),Z7846,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4802,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,(R (R Z5555 u56 56) u120 120),Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z6458,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z732 16),Z5093,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1557 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6614,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3335⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3635,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1143,Z5283,Z1143,Z1143⟩,⟨(R u4 Z1834 4),Z6098,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2605 113),Z7545,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3878,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1315,Z5437,Z1315,Z1315⟩,⟨(R u39 Z1998 39),Z6350,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2946⟩,⟨⟨(R Z533 u12 12),Z4831,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5601,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R Z2236 u108 108),Z6494,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3180⟩,⟨⟨(R u16 Z793 16),Z5121,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1595 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6672,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3422⟩⟩,⟨⟨⟨Z247,Z3686,Z247,Z247⟩,⟨Z1179,(R (R Z5318 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6146,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2668 124),Z7692,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 (R u4 Z370 4) 16),Z4758,(R u16 (R u4 Z370 4) 16),(R u16 (R u4 Z370 4) 16)⟩,⟨Z1348,Z5464,Z1348,Z1348⟩,⟨Z2074,Z6388,Z2074,Z2074⟩,(R u124 Z2988 124)⟩,⟨⟨Z555,Z4857,Z555,Z555⟩,⟨(R u93 Z1494 93),Z5646,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3254⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5147,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),(R (R Z5813 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6705,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5159,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1723,(R (R Z5849 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6911,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3719,Z263,Z263⟩,⟨Z1184,(R (R Z5330 u20 20) u84 84),Z1184,Z1184⟩,⟨(R (R Z1920 u97 97) u103 103),Z6154,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),Z7731,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z4766,Z389,Z389⟩,⟨Z1353,Z5479,Z1353,Z1353⟩,⟨Z2083,Z6400,Z2083,Z2083⟩,Z3012⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4874,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u93 Z1499 93),Z5656,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6550,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1763 u97 97),Z6036,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2531 49),Z7114,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,⟨Z1215,(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),Z1215,Z1215⟩,⟨Z1948,Z6202,Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z7775,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4788 u20 20) u84 84),Z455,Z455⟩,⟨Z1383,(R (R Z5528 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z6436,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z688,Z5068,Z688,Z688⟩,⟨(R u93 Z1531 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6586,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1122,Z5246,Z1122,Z1122⟩,⟨(R u44 Z1823 44),Z6072,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),Z7511,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3855,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,(R Z2839 u103 103)⟩,⟨⟨(R u76 Z499 76),Z4813,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1414,(R (R Z5573 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u44 Z2198 44),Z6472,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3105⟩,⟨⟨(R Z773 u80 80),Z5101,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6624,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3353⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u20 20),Z3644,(R (R (R u4 Z166 4) u12 12) u20 20),(R (R (R u4 Z166 4) u12 12) u20 20)⟩,⟨Z1148,(R (R Z5299 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1845,Z6120,Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z7599,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u4 Z354 4),Z3883,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1323,Z5448,Z1323,Z1323⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z539 76),Z4838,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),Z5607,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z6504,Z2241,Z2241⟩,Z3205⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z5132,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5785 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2444 16),Z6680,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5176,Z979,Z979⟩,⟨(R Z1736 u33 33),Z5862,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2512 113),Z6981,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3732,Z270,Z270⟩,⟨Z1193,(R (R Z5342 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1930,Z6178,Z1930,Z1930⟩,⟨Z2731,Z7737,Z2731,Z2731⟩⟩,⟨⟨(R Z402 u68 68),Z4772,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1357,(R (R Z5495 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6410,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4887,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5662,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6558,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z5211,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,Z6048,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z294,Z3799,Z294,Z294⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5375 u20 20) u84 84),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1956,Z6214,Z1956,Z1956⟩,⟨(R Z2786 u120 120),Z7792,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4794 u20 20) u84 84),Z478,Z478⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z5077 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6594,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1132,Z5261,Z1132,Z1132⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6084,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u49 Z2588 49),Z7531,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨(R u93 Z1292 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z6270,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z504,Z4819,Z504,Z504⟩,⟨(R u76 Z1442 76),(R (R Z5582 u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2209,Z6480,Z2209,Z2209⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u16 Z780 16),Z5106,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3368⟩⟩,⟨⟨⟨Z218,Z3671,Z218,Z218⟩,⟨Z1155,Z5306,Z1155,Z1155⟩,⟨(R (R Z1866 u68 68) u108 108),Z6128,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7642,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u4 Z358 4) 16),Z3892,(R u16 (R u4 Z358 4) 16),(R u16 (R u4 Z358 4) 16)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R u39 Z2037 39),Z6370,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2978⟩,⟨⟨(R u76 Z544 76),Z4847,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5620,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2253 44),Z6516,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3209⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5138,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1628,Z5801,Z1628,Z1628⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6684,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5183 u56 56) u120 120),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1752,Z5906,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z7011,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨Z1197,(R (R Z5353 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1936,Z6186,Z1936,Z1936⟩,⟨(R Z2756 u56 56),Z7742,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4779,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z5502,Z1362,Z1362⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,(R u124 Z3031 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4896,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5674,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6566,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5224,Z1102,Z1102⟩,⟨(R (R Z1812 u97 97) u103 103),Z6056,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z7338,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3823,Z298,Z298⟩,⟨Z1241,(R (R Z5380 u20 20) u84 84),Z1241,Z1241⟩,⟨Z1965,Z6226,Z1965,Z1965⟩,⟨(R u39 Z2807 39),Z7835,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z485 u12 12),Z4799,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6452,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨Z722,Z5089,Z722,Z722⟩,⟨(R u29 Z1554 29),Z5718,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6608,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R (R Z5273 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u4 Z1831 4),Z6092,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2602 113),Z7542,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1307,(R (R Z5427 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u39 Z1989 39),Z6282,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z528,Z4825,Z528,Z528⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z5594 u56 56) u120 120),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨Z2232,Z6488,Z2232,Z2232⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z787 16),Z5114,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1592 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6664,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5313 u20 20) u84 84),Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u108 108),Z6136,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7677,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u4 Z364 4) 16),Z4754,(R u16 (R u4 Z364 4) 16),(R u16 (R u4 Z364 4) 16)⟩,⟨Z1342,(R (R Z5460 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,(R u124 Z2985 124)⟩,⟨⟨(R u76 Z548 76),Z4852,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6530,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3235⟩,⟨⟨Z927,Z5143,Z927,Z927⟩,⟨Z1650,Z5809,Z1650,Z1650⟩,⟨(R (R Z2483 u80 80) u108 108),Z6696,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u29 Z1050 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1759 u97 97),Z5938,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2527 49),Z7029,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1201,(R (R Z5364 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨Z2777,Z7761,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4784 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5510,Z1370,Z1370⟩,⟨Z2145,Z6429,Z2145,Z2145⟩,(R u124 Z3035 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4903,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5687,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6578,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3300⟩⟩,⟨⟨⟨Z88,Z3585,Z88,Z88⟩,⟨Z1112,Z5236,Z1112,Z1112⟩,⟨(R (R Z1817 u97 97) u103 103),Z6064,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2574,Z7383,Z2574,Z2574⟩⟩,⟨⟨(R u39 Z309 39),Z3843,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1251 u120 120),(R (R Z5397 u20 20) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1971,Z6246,Z1971,Z1971⟩,⟨(R Z2835 u120 120),Z7848,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z492,Z4806,Z492,Z492⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z750,Z5095,Z750,Z750⟩,⟨(R u29 Z1564 29),Z5723,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6616,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u12 12) u20 20),Z3637,(R (R (R u4 Z162 4) u12 12) u20 20),(R (R (R u4 Z162 4) u12 12) u20 20)⟩,⟨Z1144,Z5284,Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z6102,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3879,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1316,Z5438,Z1316,Z1316⟩,⟨(R u39 Z1999 39),Z6352,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2952⟩,⟨⟨(R Z534 u12 12),Z4833,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5602,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R Z2237 u108 108),Z6496,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3181⟩,⟨⟨(R u16 Z797 16),(R (R Z5123 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1604,(R (R Z5770 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2420 109),Z6673,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3427⟩⟩,⟨⟨⟨Z255,Z3688,Z255,Z255⟩,⟨Z1180,(R (R Z5320 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6148,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7694,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 (R u4 Z371 4) 16),Z4759,(R u16 (R u4 Z371 4) 16),(R u16 (R u4 Z371 4) 16)⟩,⟨Z1349,Z5466,Z1349,Z1349⟩,⟨(R (R Z2079 u103 103) u120 120),Z6390,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z2989⟩,⟨⟨Z556,Z4858,Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6538,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3255⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5148,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),(R (R Z5839 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2490 49),Z6708,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5161 u56 56) u120 120),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1733 u33 33),Z5852,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2507 113),Z6951,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3725,Z267,Z267⟩,⟨Z1186,(R (R Z5333 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7733,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z395,Z4767,Z395,Z395⟩,⟨Z1354,Z5488,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6402,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3018⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z4875,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z7124,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3794,Z291,Z291⟩,⟨(R Z1222 u20 20),(R (R Z5371 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1950,Z6204,Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z7782,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4789 u20 20) u84 84),Z459,Z459⟩,⟨Z1388,Z5530,Z1388,Z1388⟩,⟨(R u44 Z2152 44),Z6438,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z696,(R (R Z5069 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5696,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,Z5247,Z1124,Z1124⟩,⟨Z1824,Z6078,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z7514,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z321,Z3856,Z321,Z321⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6258,Z1976,Z1976⟩,Z2893⟩,⟨⟨(R u76 Z500 76),Z4815,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5575,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u44 Z2199 44),Z6474,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z774 u80 80),Z5103,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),Z5737,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6626,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3355⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u20 20),Z3647,(R (R (R u4 Z167 4) u12 12) u20 20),(R (R (R u4 Z167 4) u12 12) u20 20)⟩,⟨Z1149,Z5301,Z1149,Z1149⟩,⟨Z1847,Z6122,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7618,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3884,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨(R u39 Z2031 39),Z6364,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u76 Z541 76),Z4840,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2243 44),Z6510,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3206⟩,⟨⟨Z883,(R (R Z5134 u56 56) u120 120),Z883,Z883⟩,⟨Z1624,Z5796,Z1624,Z1624⟩,⟨(R u16 Z2450 16),Z6681,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R Z5179 u56 56) u120 120),Z980,Z980⟩,⟨Z1749,Z5868,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6987,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3733,Z275,Z275⟩,⟨Z1194,(R (R Z5345 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1931,Z6180,Z1931,Z1931⟩,⟨Z2734,Z7738,Z2734,Z2734⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4773,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6412,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z4888,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z5666,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6560,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1091 u81 81),Z5215,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z7207,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z295,Z3800,Z295,Z295⟩,⟨Z1229,(R (R Z5376 u20 20) u84 84),Z1229,Z1229⟩,⟨Z1960,Z6216,Z1960,Z1960⟩,⟨Z2787,Z7810,Z2787,Z2787⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,Z5536,Z1396,Z1396⟩,⟨Z2180,Z6446,Z2180,Z2180⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z5079 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z5711,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6596,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z5263,Z1133,Z1133⟩,⟨(R u4 Z1828 4),Z6086,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2589 49),Z7537,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨(R u93 Z1293 93),Z5420,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z6272,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z510,Z4821,Z510,Z510⟩,⟨(R u124 Z1443 124),(R (R Z5583 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2215,Z6482,Z2215,Z2215⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z781 16),Z5109,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1583 93),Z5745,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6658,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,(R (R Z5308 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z1867 u68 68),Z6130,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7643,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z359 4),Z4751,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1332,Z5457,Z1332,Z1332⟩,⟨(R u39 Z2039 39),Z6372,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2979⟩,⟨⟨(R u76 Z545 76),Z4848,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6518,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3211⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5139,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1637,(R (R Z5803 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2469,Z6690,Z2469,Z2469⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5188 u56 56) u120 120),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1753,Z5907,Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z7015,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3741,Z282,Z282⟩,⟨Z1198,(R (R Z5354 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1937,Z6188,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z7754,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4780 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1365,(R (R Z5504 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u44 Z2138 44),Z6420,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4897,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5675,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6568,Z2329,Z2329⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5231 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R Z1813 u97 97) u103 103),Z6058,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),Z7361,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z299,Z3830,Z299,Z299⟩,⟨(R Z1248 u84 84),(R (R Z5381 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1966,Z6232,Z1966,Z1966⟩,⟨Z2828,Z7844,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z486 76),Z4800,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1407,Z5545,Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z6454,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z724,Z5090,Z724,Z724⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6610,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5280,Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6094,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z7543,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,Z3876,Z347,Z347⟩,⟨Z1309,Z5432,Z1309,Z1309⟩,⟨(R u39 Z1994 39),Z6286,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z529,Z4827,Z529,Z529⟩,⟨(R u76 Z1451 76),Z5596,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2233,Z6489,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u16 Z791 16),Z5116,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1593 93),Z5752,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6666,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R (R Z5316 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7678,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z365 4),Z4755,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1343,Z5462,Z1343,Z1343⟩,⟨Z2069,Z6384,Z2069,Z2069⟩,(R u124 Z2986 124)⟩,⟨⟨Z551,Z4854,Z551,Z551⟩,⟨(R u93 Z1492 93),Z5641,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z6532,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5144 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1653 u80 80),Z5810,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6700,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u29 Z1051 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1760 u97 97),Z5939,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2528 49),Z7087,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z287,Z3767,Z287,Z287⟩,⟨Z1203,(R (R Z5366 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1945,Z6196,Z1945,Z1945⟩,⟨Z2778,Z7762,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4785 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,(R (R Z5517 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2146,Z6430,Z2146,Z2146⟩,Z3037⟩,⟨⟨Z671,(R (R Z5057 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6580,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨Z2575,Z7390,Z2575,Z2575⟩⟩,⟨⟨(R u39 Z310 39),Z3848,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1972,Z6248,Z1972,Z1972⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u76 Z496 76),Z4808,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1411,Z5566,Z1411,Z1411⟩,⟨(R u44 Z2191 44),Z6462,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z767,Z5096,Z767,Z767⟩,⟨(R u29 Z1565 29),Z5724,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),Z6618,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3339⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),Z3639,(R (R u4 Z163 4) u12 12),(R (R u4 Z163 4) u12 12)⟩,⟨Z1145,(R (R Z5294 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6106,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u113 Z2613 113),Z7559,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3880,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1317,(R (R Z5439 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u39 Z2001 39),Z6354,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2953⟩,⟨⟨(R Z536 u12 12),(R (R Z4834 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),Z5603,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2238 u108 108),Z6498,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3182⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z5126,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1606,(R (R Z5775 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3430⟩⟩,⟨⟨⟨Z256,Z3708,Z256,Z256⟩,⟨Z1181,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z6149,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z7696,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z372 4),Z4761,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1350,(R (R Z5469 u56 56) u120 120),Z1350,Z1350⟩,⟨(R (R Z2080 u103 103) u120 120),Z6392,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2990⟩,⟨⟨Z557,Z4869,Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3258⟩,⟨⟨(R Z934 u81 81),Z5150,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1657 u80 80),Z5841,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2492 49),Z6712,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5164,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),(R (R Z5858 u56 56) u120 120),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2508 113),Z6954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3726,Z268,Z268⟩,⟨Z1187,(R (R Z5334 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1925,Z6160,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z7735,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z4768 u20 20) u84 84),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1355,(R (R Z5490 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6404,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3020 u60 60)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4884,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6554,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1770 39),Z6040,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),Z7133,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3795,Z292,Z292⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5372 u20 20) u84 84),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1951,Z6210,Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z7785,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z466,(R (R Z4790 u20 20) u84 84),Z466,Z466⟩,⟨Z1391,Z5531,Z1391,Z1391⟩,⟨Z2156,Z6440,Z2156,Z2156⟩,(R u124 Z3082 124)⟩,⟨⟨Z714,(R (R Z5073 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1533 93),Z5697,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6590,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨(R u4 Z1825 4),Z6080,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2586 49),Z7523,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z328,Z3857,Z328,Z328⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1978 39),Z6260,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u76 Z501 76),Z4816,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5576,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2204,Z6476,Z2204,Z2204⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z776,Z5104,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6628,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,(R (R Z5303 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨Z2626,Z7625,Z2626,Z2626⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨Z1328,(R (R Z5450 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u39 Z2032 39),Z6366,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u76 Z542 76),Z4842,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2244 44),Z6512,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3207⟩,⟨⟨Z900,Z5136,Z900,Z900⟩,⟨(R u16 Z1625 16),(R (R Z5798 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u44 Z2452 44),Z6682,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5181,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1750,(R (R Z5871 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7004,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z276,Z3735,Z276,Z276⟩,⟨Z1195,(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),Z1195,Z1195⟩,⟨Z1934,Z6182,Z1934,Z1934⟩,⟨Z2742,Z7739,Z2742,Z2742⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4775,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1359,Z5498,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6414,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z618,(R (R Z4890 u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6562,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5218 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1801,Z6052,Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z7285,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3811,Z296,Z296⟩,⟨Z1230,(R (R Z5377 u20 20) u84 84),Z1230,Z1230⟩,⟨Z1962,Z6218,Z1962,Z1962⟩,⟨(R u39 Z2801 39),Z7811,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4797 u20 20) u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1400,(R (R Z5538 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R (R Z5713 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2358 109),Z6600,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5264 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u44 Z1829 44),Z6088,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z7540,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R u93 Z1299 93),Z5424,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1986 39),Z6274,(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R (R Z4822 u56 56) u120 120),Z512,Z512⟩,⟨(R u76 Z1445 76),Z5586,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2229,Z6484,Z2229,Z2229⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R Z5111 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1590 93),Z5746,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6660,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z5309 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R Z1868 u68 68) u108 108),Z6132,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7646,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u4 Z360 4),(R (R Z4752 u20 20) u84 84),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1336,Z5458,Z1336,Z1336⟩,⟨Z2043,Z6378,Z2043,Z2043⟩,(R u124 Z2983 124)⟩,⟨⟨(R u76 Z546 76),Z4849,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6520,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,Z3216⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5141,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1639,Z5806,Z1639,Z1639⟩,⟨Z2475,Z6692,Z2475,Z2475⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3533,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z988 u81 81),(R (R Z5189 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1755,Z5915,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7027,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,⟨Z1199,(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),Z1199,Z1199⟩,⟨Z1939,Z6190,Z1939,Z1939⟩,⟨Z2768,Z7757,Z2768,Z2768⟩⟩,⟨⟨Z429,Z4782,Z429,Z429⟩,⟨Z1368,(R (R Z5505 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2139 44),Z6426,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4899 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6570,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5233,Z1108,Z1108⟩,⟨(R (R Z1814 u97 97) u103 103),Z6060,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z7373,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3837,Z300,Z300⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5383 u20 20) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1967,Z6238,Z1967,Z1967⟩,⟨Z2831,Z7845,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z488 76),Z4801,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1408,(R (R Z5547 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z6456,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u16 Z729 16),Z5091,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1556 29),Z5720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6612,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z5281 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u44 (R u4 Z1833 4) 44),Z6096,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u113 Z2604 113),Z7544,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3877,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1311,Z5436,Z1311,Z1311⟩,⟨(R u39 Z1996 39),Z6292,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2942⟩,⟨⟨Z531,Z4829,Z531,Z531⟩,⟨(R u124 Z1452 124),Z5599,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2235,Z6490,Z2235,Z2235⟩,Z3169⟩,⟨⟨(R u16 Z792 16),Z5118,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1594 93),Z5754,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6668,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3417⟩⟩,⟨⟨⟨Z244,Z3684,Z244,Z244⟩,⟨Z1177,(R (R Z5317 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6140,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2662 124),Z7680,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u4 Z366 4),Z4757,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1347,Z5463,Z1347,Z1347⟩,⟨Z2071,Z6386,Z2071,Z2071⟩,(R u124 Z2987 124)⟩,⟨⟨Z554,(R (R Z4855 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6534,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3242⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5146,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1654,(R (R Z5812 u56 56) u120 120),Z1654,Z1654⟩,⟨(R (R Z2486 u80 80) u108 108),Z6702,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u29 Z1057 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1761 u97 97),Z6030,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2529 49),Z7103,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,⟨Z1204,(R (R Z5367 u20 20) u84 84),Z1204,Z1204⟩,⟨Z1946,Z6198,Z1946,Z1946⟩,⟨Z2780,Z7770,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4786 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5521,Z1380,Z1380⟩,⟨(R u44 Z2147 44),Z6432,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3044⟩,⟨⟨(R u16 Z682 16),Z5062,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z5691,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6582,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R (R Z5243 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u44 Z1820 44),Z6068,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2576 49),Z7493,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z3852,Z314,Z314⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5401 u20 20) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1973,Z6252,Z1973,Z1973⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u76 Z497 76),(R (R Z4809 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1412,(R (R Z5568 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u44 Z2196 44),Z6464,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z5098 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),Z5732,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,Z6620,Z2381,Z2381⟩,Z3351⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u20 20),Z3641,(R (R u4 Z164 4) u20 20),(R (R u4 Z164 4) u20 20)⟩,⟨Z1146,Z5296,Z1146,Z1146⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2614 113),Z7596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨(R u39 Z2002 39),Z6356,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2965⟩,⟨⟨(R Z537 u12 12),Z4836,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1478 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2239 u108 108),Z6500,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3183⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z5127,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R u16 Z1618 16),(R (R Z5779 u56 56) u120 120),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2424 109),Z6676,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3451⟩⟩,⟨⟨⟨Z261,Z3710,Z261,Z261⟩,⟨Z1182,(R (R Z5327 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u109 Z1906 109),Z6150,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z7724,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,Z4763,Z382,Z382⟩,⟨Z1351,Z5474,Z1351,Z1351⟩,⟨(R (R Z2081 u103 103) u120 120),Z6396,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z2997⟩,⟨⟨Z564,Z4871,Z564,Z564⟩,⟨(R u93 Z1497 93),Z5652,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6546,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3259⟩,⟨⟨Z936,(R (R Z5153 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1658 u80 80),Z5842,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2496 49),Z6896,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34342 ok34342)
