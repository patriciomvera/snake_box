import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s38259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798732086116386390070) (lf 1130531064315183192) (lf 57349)) (node (lf 846763051944411276) (lf 13087473688) (lf 17181868148) (lf 846763051944411276)) (node (lf 106115288703129) (lf 7895990175650529263644) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 105565330604086) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13356032135) (lf 3482023) (lf 828737103596027912) (lf 13356032135)) (node (lf 31338833174537) (lf 1080956280485314600) (lf 9076897063737167347768) (lf 31338833174537)) (node (lf 12953575599) (lf 6715398556030482104350) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 698136016694919176) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171593) (lf 3211577) (lf 82472901722126) (lf 1171593)) (node (lf 11142328850567594852366) (lf 1144021520621748288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166964745) (lf 8855256902879259574312) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 972862741596012564) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301511) (lf 3228003) (lf 11006509092) (lf 87421443301511)) (node (lf 103916265447573) (lf 8264925054926368129048) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 139649520484396) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 882795697320525860) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1335431) (lf 9372058511608756486326) (lf 1130537662861443182) (lf 1335431)) (node (lf 999903581552459918) (lf 864776894858919964) (lf 8560181053094384680996) (lf 999903581552459918)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 119311307448473) (lf 139650191573046) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13490004101) (lf 3277079) (lf 9002902895471056437256) (lf 13490004101)) (node (lf 15637749927) (lf 1080958479508570156) (lf 8707836088069808390212) (lf 15637749927)) (node (lf 175926223011896) (lf 7379517371482252951582) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 891797947497889800) (lf 843877) (lf 843877))) (node (node (lf 46731190542357) (lf 3195205) (lf 675621313334919188) (lf 46731190542357)) (node (lf 12953444521) (lf 14228676692) (lf 12953444521) (lf 12953444521)) (node (lf 110514274869385) (lf 8855401018067335692328) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130511268676403222) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 107764488110136) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 8265006119719660945432) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 7896071250339426730030) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 1130522264866586662) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630814725) (lf 141304358953199) (lf 8559955857719852957704) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1144000075715338268) (lf 1153022670817132582) (lf 88255274378863047984037892)) (node (lf 2056347) (lf 7896161312436369653788) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 9371954901322555981888) (lf 2056413) (lf 2056413))) (node (node (lf 24740957888523) (lf 3178789) (lf 9076897037348888281096) (lf 24740957888523)) (node (lf 11745468587) (lf 954862087988478004) (lf 1153040265150922822) (lf 11745468587)) (node (lf 6778691653) (lf 7896161313535881281566) (lf 6778691653) (lf 6778691653)) (node (lf 1892515) (lf 10403020812) (lf 1892515) (lf 1892515))) (node (node (lf 117108525703317) (lf 3457357) (lf 882786896194338836) (lf 117108525703317)) (node (lf 1466419) (lf 17046986878) (lf 1466419) (lf 1466419)) (node (lf 614411) (lf 7084360466799689891884) (lf 614411) (lf 614411)) (node (lf 1080992019110461640) (lf 11141341222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330573028832560988168) (lf 3416479) (lf 135253084520516) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 139648178307096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 131953073193006) (lf 1761367) (lf 1761367)) (node (lf 17248952553) (lf 1071957876786708536) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 4764803079) (lf 141304291655872) (lf 17180983304) (lf 4764803079)) (node (lf 30239724199943) (lf 1008893184392585246) (lf 1153056755678101542) (lf 30239724199943)) (node (lf 12685058221) (lf 7084306415907579953182) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911))) (node (node (lf 25840603750407) (lf 3457325) (lf 6789140486433576091660) (lf 25840603750407)) (node (lf 11611234445) (lf 12214362166) (lf 1153051261475323992) (lf 11611234445)) (node (lf 14430052551) (lf 6715398561528040243240) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238247673875) (lf 3359067) (lf 7305649325995941199894) (lf 30238247673875)) (node (lf 64324987412501) (lf 7895918115857467949080) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040681671) (lf 105564659515436) (lf 16040681671) (lf 16040681671)) (node (lf 7315742765) (lf 15838961772) (lf 7315742765) (lf 7315742765))) (node (node (lf 972878684850667656) (lf 878288798956634136) (lf 130856380121176) (lf 972878684850667656)) (node (lf 31339772813353) (lf 7084306414808068325404) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 7896161325630509187124) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 1107993270875504708) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 548871) (lf 113039213249465437307715638) (lf 1098997066737025112) (lf 548871)) (node (lf 8117414155484147122316) (lf 734173611149213724) (lf 7969741127546529169444) (lf 8117414155484147122316)) (node (lf 864792845495992488) (lf 9371729701549977747484) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287332377) (lf 109963377180726) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 40134926082057) (lf 3211529) (lf 1153022668803866632) (lf 40134926082057)) (node (lf 57728185999397) (lf 1144006675268616232) (lf 8560181070686570725444) (lf 57728185999397)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 698140414741495816) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1543675923) (lf 3473723) (lf 129751902421006) (lf 1543675923)) (node (lf 16040452267) (lf 1080973874818842696) (lf 16040452267) (lf 16040452267)) (node (lf 44535120437257) (lf 7822284270745919422504) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1130533258775068692) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879239) (lf 3178857) (lf 130852890460196) (lf 118207768879239)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 8855247898978539700270) (lf 16309182611) (lf 16309182611)) (node (lf 69826438291503) (lf 1130522264732368932) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1335443) (lf 25502318700) (lf 1130538762775740532) (lf 1335443)) (node (lf 319523) (lf 954852741669879836) (lf 9076770951952484466724) (lf 319523)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638552) (lf 9371846814931498893376) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 13490266249) (lf 3490073) (lf 1062924286098538504) (lf 13490266249)) (node (lf 11342749833) (lf 11544059948) (lf 8781713136357328388164) (lf 11342749833)) (node (lf 17248559289) (lf 7379562407478526738462) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 1130522262853320712) (lf 942183) (lf 942183))) (node (node (lf 46731190509573) (lf 3162439) (lf 108861583835156) (lf 46731190509573)) (node (lf 16174817455) (lf 14362632278) (lf 16174817455) (lf 16174817455)) (node (lf 128107668906181) (lf 123156577386536) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454243913) (lf 1130522263792844822) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13745439023113) (lf 3342709) (lf 127555697705016) (lf 13745439023113)) (node (lf 65425170161703) (lf 7822320290746845429784) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 9371810776238875213870) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 1071947981182058534) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221568645) (lf 140204310388927) (lf 675614716265152520) (lf 13221568645)) (node (lf 99517145063557) (lf 783715955963707422) (lf 9076689888258703278118) (lf 99517145063557)) (node (lf 4362575917) (lf 9371900838335818137628) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 8855392028460266979400) (lf 2056415) (lf 2056415))) (node (node (lf 3020005381) (lf 3326245) (lf 675616915288408076) (lf 3020005381)) (node (lf 8633859947400709554314) (lf 12080930868) (lf 1153055658313941062) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 8855401012569777553438) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 85221547048972) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3391829) (lf 1062930883168305172) (lf 99516339626117)) (node (lf 7717969971) (lf 6346382606463792283672) (lf 7717969971) (lf 7717969971)) (node (lf 5436432397) (lf 98967589650476) (lf 5436432397) (lf 5436432397)) (node (lf 1080992019110232232) (lf 13154607172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 119307280507029) (lf 3539325) (lf 127556637229126) (lf 119307280507029)) (node (lf 135801968418983) (lf 6715326497336932417564) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 7896026217641687826484) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 1130512371275055172) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617434119) (lf 3162371) (lf 8560027915313891016712) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 10603749406) (lf 891813886658396216) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 123159664394326) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171595) (lf 3506479) (lf 1153012773467504652) (lf 1171595)) (node (lf 15906218149) (lf 900825483422752832) (lf 1153055660595642472) (lf 15906218149)) (node (lf 15503909063) (lf 95668786282536) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 1044920335231418382) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447000599) (lf 3490139) (lf 1062931982679932950) (lf 47832447000599)) (node (lf 64325524299813) (lf 7379454317788934766616) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040648847) (lf 9371846803936382615596) (lf 16040648847) (lf 16040648847)) (node (lf 893029) (lf 16375513115) (lf 893029) (lf 893029))) (node (node (lf 253979) (lf 810731500307120152) (lf 129757942218856) (lf 253979)) (node (lf 31339772715033) (lf 8264898035527627112476) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 117659824472116) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615604) (lf 1044943975603830854) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310323383) (lf 1130534363923857512) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 774704902311346204) (lf 1153012775078117412) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 7896017197248293535772) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509781) (lf 8855401025763917086774) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 79791760605869319544422404) (lf 3162383) (lf 8560172030501967134728) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 864785697394393132) (lf 972885277557784644) (lf 10920940896786378440712)) (node (lf 17114325151) (lf 9371729702649489375262) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490649) (lf 738675560167014408) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 14161191059) (lf 3375425) (lf 7969732108252646506510) (lf 14161191059)) (node (lf 16040583343) (lf 1144024264971190339) (lf 16040583343) (lf 16040583343)) (node (lf 57730333810761) (lf 105564391079976) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 1130537656821645332) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 3342697) (lf 101166210285606) (lf 118209782145171)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 7822239238048180518958) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 1130534359360454692) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 872488965) (lf 208914994790460) (lf 8559919828922833928200) (lf 872488965)) (node (lf 1368227) (lf 963877533110681628) (lf 1153049058962374692) (lf 1368227)) (node (lf 1564843) (lf 8855301932278463594524) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 116561118134336) (lf 778323) (lf 778323))) (node (node (lf 1006739467) (lf 3473693) (lf 140746615816200) (lf 1006739467)) (node (lf 15637881001) (lf 1008901980485607470) (lf 972886377069412422) (lf 15637881001)) (node (lf 614467) (lf 8855301933377975222302) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130534357481406472) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657363) (lf 3293511) (lf 129752305074196) (lf 86321931657363)) (node (lf 16174653609) (lf 1144031966183538774) (lf 16174653609) (lf 16174653609)) (node (lf 1044953874296258756) (lf 139649252048936) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807456308923179341512744) (lf 1130534358420930582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 48929945346057) (lf 3277175) (lf 135252279214136) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 116558433779736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 7896161322331974303790) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 140754334040102) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074183301) (lf 9445881521099197104318) (lf 107761266884616) (lf 11074183301)) (node (lf 125906229436549) (lf 864777994370547742) (lf 140748629082150) (lf 125906229436549)) (node (lf 4094074909) (lf 8855446047466539712540) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 8855446071655795523656) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049483) (lf 3260711) (lf 107761535320076) (lf 95118293049483)) (node (lf 59926403915789) (lf 864791194952532022) (lf 1062977062656868432) (lf 59926403915789)) (node (lf 954873085387358340) (lf 123155906297886) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 1098963530625744908) (lf 1876069) (lf 1876069))) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 108861718052886) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 8264843990133075312664) (lf 16308936883) (lf 16308936883)) (node (lf 5436383245) (lf 8264961094718503436332) (lf 5436383245) (lf 5436383245)) (node (lf 13355938164705535279146) (lf 16845946950) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 101715094446217) (lf 3441023) (lf 14496235600) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 8264852999531353325596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 9371765743541136310324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1130522266879852612) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 6789149491433807593480) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 774711505823563816) (lf 1098979471933440056) (lf 8486322024707362447522)) (node (lf 8523358271) (lf 6641602572536254922782) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 131956428636256) (lf 1843423) (lf 1843423))) (node (node (lf 1302671) (lf 3375413) (lf 8707691942095406694412) (lf 1302671)) (node (lf 8707709974640019669132) (lf 1008911876090257472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 8264952085320225423400) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 9932333076) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447049751) (lf 3408225) (lf 1153049058022850582) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 7379472332187444281368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528078) (lf 8855401020266358947884) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823917) (lf 16846340214) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 864780748853870616) (lf 17181769832) (lf 1269907)) (node (lf 35737953443865) (lf 6715389547731715719196) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061571222) (lf 9371954894725486215220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134705476960436) (lf 1130537660177088582) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1335429) (lf 1144050111280365750) (lf 1130534364192292972) (lf 1335429)) (node (lf 105014031999119) (lf 810737553593761820) (lf 9002839860469435924516) (lf 105014031999119)) (node (lf 499739) (lf 9371756723147742019612) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 123157516910646) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11342520455) (lf 3178773) (lf 891787498379329544) (lf 11342520455)) (node (lf 92919941079177) (lf 1008900885470511148) (lf 1098986069003206724) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 8855247890182446678046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 828747552714588168) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 15944596496403) (lf 3506497) (lf 1044913185855504398) (lf 15944596496403)) (node (lf 11745468585) (lf 1080980466318344259) (lf 11745468585) (lf 11745468585)) (node (lf 99135754527527676485877828) (lf 109962437656616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 3342703) (lf 129753513033766) (lf 118209782145159)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544182333624451366932) (lf 100067235512366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114718443) (lf 1130504672680280102) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1409392645) (lf 1720444884563640382) (lf 81372987424776) (lf 1409392645)) (node (lf 29140078370853) (lf 1080971123422527516) (lf 1153056755543883812) (lf 29140078370853)) (node (lf 1466523) (lf 8265042150715703230492) (lf 1466523) (lf 1466523)) (node (lf 1558297153620230170) (lf 117660629778496) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 11476787339) (lf 3408159) (lf 9003056017858387312648) (lf 11476787339)) (node (lf 3154485291) (lf 13087653934) (lf 1107994367903793222) (lf 3154485291)) (node (lf 1663171) (lf 8265042151815214858270) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1130538755527983112) (lf 1876131) (lf 1876131))) (node (node (lf 117108525670547) (lf 3424585) (lf 7305649324896429572116) (lf 117108525670547)) (node (lf 1581225) (lf 16107462768) (lf 1581225) (lf 1581225)) (node (lf 1044953874296258696) (lf 8264925065921484406828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 1130538756467507222) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 48932092846101) (lf 3187075) (lf 118760409858116) (lf 48932092846101)) (node (lf 135802102669491) (lf 123155503644696) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 9371909855430677545006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952559) (lf 1130522266074546232) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 127552476479496) (lf 1105927)) (node (lf 8412526037914533249156) (lf 954849988058832926) (lf 1153049059096592422) (lf 8412526037914533249156)) (node (lf 499741) (lf 139648446742556) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 139651399532616) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 3457321) (lf 129751768203276) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 963870381587218467) (lf 140753998102608) (lf 11068532865973856059404)) (node (lf 1630279) (lf 7084324435803647606824) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 698139315632504846) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 130851950936086) (lf 7822230220957683957892)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 1495239061718728716) (lf 7822284272944942678060) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 9224444023324234301610) (lf 14496784472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828746454143238280) (lf 1335363) (lf 16509747280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 6346436651858344083484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 8855301945472603127860) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679221) (lf 1071964473856475204) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 1384489) (lf 864783498371137576) (lf 9003056044246666379320) (lf 1384489)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 137997836312584) (lf 17114587351) (lf 17114587351))) (node (node (lf 10671480967) (lf 3408183) (lf 1153040261258608652) (lf 10671480967)) (node (lf 61026049777679) (lf 12885450816) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852103) (lf 7084369471799921393704) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041038983332) (lf 1130504671472320532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546408279848181766) (lf 3514795) (lf 91270471270436) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 8855211858086892765208) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 123156845821996) (lf 7583965257) (lf 7583965257)) (node (lf 131957302050988) (lf 747687708499165220) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1279055281468424212) (lf 963853888912908312) (lf 17181802604) (lf 1279055281468424212)) (node (lf 101717107974297) (lf 8855211860285916020764) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 7822284278442500816950) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 138004547862608) (lf 69826975162455) (lf 69826975162455)))))) (node (node (node (node (node (lf 155653) (lf 13798732086116386258998) (lf 1130533263338471512) (lf 155653)) (node (lf 990878240020267148) (lf 1144003925751349272) (lf 17181884534) (lf 990878240020267148)) (node (lf 101716973658265) (lf 8264925057125391384604) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287348761) (lf 9371810780636921724982) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8560117987306438590472) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 11275624488) (lf 1153056756886061112) (lf 57728185999399)) (node (lf 12953575583) (lf 7084333437505344225310) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130481580922486792) (lf 1843297) (lf 1843297))) (node (node (lf 1155209) (lf 3277113) (lf 90169483231246) (lf 1155209)) (node (lf 11142328850567594819598) (lf 954873077803057219) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1130522263658627092) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985504407) (lf 3260771) (lf 118758262374436) (lf 100615985504407)) (node (lf 134702859493557) (lf 8855220865286147522584) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 6715425586424339398702) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 1130511269615927332) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1597575) (lf 2089211) (lf 1108016360619688046) (lf 1597575)) (node (lf 8191210140077751713934) (lf 878307490923020316) (lf 9002902910864219226148) (lf 8191210140077751713934)) (node (lf 11584834534455200006170) (lf 8264961085922410414108) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622395033) (lf 7822320312737077985344) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370117) (lf 3326231) (lf 1153030365385375752) (lf 110511187370117)) (node (lf 101716168335497) (lf 1080958476085649452) (lf 8707908145663846449220) (lf 101716168335497)) (node (lf 17248559295) (lf 8264961087021922041886) (lf 17248559295) (lf 17248559295)) (node (lf 876645) (lf 1130512367248523272) (lf 876645) (lf 876645))) (node (node (lf 29138736029701) (lf 3260741) (lf 90169885884436) (lf 29138736029701)) (node (lf 1433769) (lf 1144030864524427348) (lf 1433769) (lf 1433769)) (node (lf 128107668906183) (lf 117659019165736) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1130512368188047382) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 3178869) (lf 108863999754296) (lf 7896026205551489900678)) (node (lf 65424767508519) (lf 8855301930079440338968) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 8265006131814288850990) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 1044926383417786406) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 9463472261) (lf 141304358953151) (lf 82472499068936) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1144021518205829148) (lf 8707745999584586399782) (lf 88255274414891845003001860)) (node (lf 9224227824150015983770) (lf 8265096193911231774748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 131954281152576) (lf 1810587) (lf 1810587))) (node (node (lf 1946263563) (lf 3195173) (lf 1153055654153191432) (lf 1946263563)) (node (lf 11611234443) (lf 963869282075697204) (lf 8707908146763358076998) (lf 11611234443)) (node (lf 5704818693) (lf 8855392005370522796062) (lf 5704818693) (lf 5704818693)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190661) (lf 3490125) (lf 8560172037099036901396) (lf 99516071190661)) (node (lf 3691421747) (lf 17046683715) (lf 3691421747) (lf 3691421747)) (node (lf 1925323) (lf 7822230229749414133804) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461608) (lf 16845684774) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10330573028832560971784) (lf 3441021) (lf 17181474884) (lf 10330573028832560971784)) (node (lf 135802102669479) (lf 6198817663272125448220) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 9372026949020989390894) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837160) (lf 1130534360702631992) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1543626759) (lf 1157564758318907584) (lf 6125057697579801018376) (lf 1543626759)) (node (lf 56628540203047) (lf 1080950779504255006) (lf 882806687403638840) (lf 56628540203047)) (node (lf 12685058205) (lf 7379454321087469649950) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 131955623329876) (lf 6510338135) (lf 6510338135))) (node (node (lf 1215988393071165446) (lf 3506477) (lf 8707601870102859120652) (lf 1215988393071165446)) (node (lf 15906218155) (lf 13087719478) (lf 1153056759033544792) (lf 15906218155)) (node (lf 15503794375) (lf 7084333443002902364200) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 137998239399950) (lf 6778560549) (lf 6778560549))) (node (node (lf 17044108140551) (lf 3391835) (lf 9076536757075279380502) (lf 17044108140551)) (node (lf 31339638464533) (lf 86871619387416) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 9371810775139363586092) (lf 13624729743) (lf 13624729743)) (node (lf 925805) (lf 16846258284) (lf 925805) (lf 925805))) (node (node (lf 972878684850651272) (lf 774702701744513048) (lf 134154915053656) (lf 972878684850651272)) (node (lf 31339772813337) (lf 7379454319987958022172) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 8265096207105371308084) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706483601589) (lf 1130538759554515012) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 155659) (lf 140204310421719) (lf 1130537661385048152) (lf 155659)) (node (lf 1302559) (lf 711654507528044572) (lf 8560036937906308562980) (lf 1302559)) (node (lf 864792845495992472) (lf 6715425576528734748700) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48933972287513) (lf 7896161326730020814902) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9740061028098481635332) (lf 3260681) (lf 7305793433487435923464) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 783720904101576748) (lf 8707755023276515573828) (lf 57727112224777)) (node (lf 17114325175) (lf 8264925058224903012382) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818520) (lf 1130485978969063432) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 3422724115) (lf 3506491) (lf 135249460641806) (lf 3422724115)) (node (lf 12819226791) (lf 13423108168) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745221) (lf 7896071247040891846696) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 1071941933398343700) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 3211625) (lf 134151425392676) (lf 118209782161559)) (node (lf 103915996881045) (lf 7379508360984463310872) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503521126143666995246) (lf 1044925283906158628) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1597587) (lf 208914994790460) (lf 76974940848136) (lf 1597587)) (node (lf 352291) (lf 954848888547205148) (lf 1153040262869221412) (lf 352291)) (node (lf 1548443) (lf 7822284264148849655836) (lf 1548443) (lf 1548443)) (node (lf 977398781112287384) (lf 7896161332227578953792) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110512261243017) (lf 3375389) (lf 1071931485487497224) (lf 110512261243017)) (node (lf 15637749925) (lf 11543273516) (lf 9003074065242245660740) (lf 15637749925)) (node (lf 1153027620231151800) (lf 7822284265248361283614) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843843) (lf 1044920334828765192) (lf 843843) (lf 843843))) (node (node (lf 46732801187861) (lf 3211591) (lf 9932767252) (lf 46732801187861)) (node (lf 1974447) (lf 14362001475) (lf 1974447) (lf 1974447)) (node (lf 119310502109321) (lf 9371954888128416448552) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 1044920335768289302) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 31337759301653) (lf 3162487) (lf 129754720993336) (lf 31337759301653)) (node (lf 65424633159703) (lf 8855337958876459368472) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 8265042160611307880494) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662171752) (lf 1130534359494672422) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 10000375941) (lf 9445881521099734106334) (lf 90169080578056) (lf 10000375941)) (node (lf 125906229469349) (lf 810734798842003486) (lf 1044926379995037734) (lf 125906229469349)) (node (lf 4362575901) (lf 8855401011470265925660) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 116561655005256) (lf 1826971) (lf 1826971))) (node (node (lf 3020136461) (lf 3162407) (lf 90169349013516) (lf 3020136461)) (node (lf 1417261) (lf 12080144436) (lf 1044953867785797712) (lf 1417261)) (node (lf 125907571875973) (lf 117658348077086) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 137998105182220) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670533) (lf 3424597) (lf 1153051256911921172) (lf 117108525670533)) (node (lf 92487031301390908245950482) (lf 6420169582758764707864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5033730061) (lf 7084369473998944649260) (lf 5033730061) (lf 5033730061)) (node (lf 1080992018976014504) (lf 16845930564) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 101715094462601) (lf 3359103) (lf 134153707094086) (lf 101715094462601)) (node (lf 105015642742935) (lf 7084261378811794538524) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 8264961099116549947444) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 107762542051396) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 8707601867903835865096) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 13087522846) (lf 9076689898154307928120) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 92369580261406) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 131955757547606) (lf 6376054815) (lf 6376054815))) (node (node (lf 10671480967) (lf 3195187) (lf 7231952416195958210572) (lf 10671480967)) (node (lf 12684992653) (lf 954868679756505152) (lf 1153055660864077932) (lf 12684992653)) (node (lf 14430036103) (lf 9371729708147047514152) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1098963530759962638) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238650327059) (lf 3539291) (lf 1098960780235767830) (lf 30238650327059)) (node (lf 64324987297813) (lf 8264898033328603856920) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783528134) (lf 7896161321232462676012) (lf 130856783528134) (lf 130856783528134)) (node (lf 7315693613) (lf 16846323828) (lf 7315693613) (lf 7315693613))) (node (node (lf 221203) (lf 819744752580083736) (lf 130857453863016) (lf 221203)) (node (lf 35737953542185) (lf 92369446043676) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416484532) (lf 1130531063107223622) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1106053) (lf 140204310192311) (lf 1130537662458789992) (lf 1106053)) (node (lf 10551960982613777399830) (lf 783715955829489692) (lf 7305739405685070168100) (lf 10551960982613777399830)) (node (lf 516157) (lf 8264952078723155656732) (lf 516157) (lf 516157)) (node (lf 119311441764553) (lf 117659958689846) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9740205152083657170950) (lf 3211535) (lf 8707745983091911983112) (lf 9740205152083657170950)) (node (lf 10920940896786378424328) (lf 954857689941966892) (lf 1044942872669454404) (lf 10920940896786378424328)) (node (lf 9371810785588483047582) (lf 7084360459103108497438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474265) (lf 1130493675550572552) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 14161207443) (lf 3408193) (lf 8560027918612425900046) (lf 14161207443)) (node (lf 16040452239) (lf 963886874261880867) (lf 16040452239) (lf 16040452239)) (node (lf 48933703852041) (lf 7896107275837910876200) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1107970730417373204) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 3359083) (lf 11140726822) (lf 100615985488007)) (node (lf 9002857885867424759972) (lf 9371756720948718764056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 7896026214343152943150) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114734831) (lf 1130537657895387172) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 6051171642093026263048) (lf 1409359877)) (node (lf 1400995) (lf 1008895937198424092) (lf 9003074047650059616292) (lf 1400995)) (node (lf 1564827) (lf 105563585773596) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 9371900858127027437632) (lf 778315) (lf 778315))) (node (node (lf 9597722763) (lf 3490077) (lf 8560262102494514708488) (lf 9597722763)) (node (lf 15637749897) (lf 11677319203) (lf 1044943972181082182) (lf 15637749897)) (node (lf 680003) (lf 105563719991326) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1098963530357309448) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190675) (lf 3342663) (lf 134150351650836) (lf 99516071190675)) (node (lf 1581229) (lf 15033172035) (lf 1581229) (lf 1581229)) (node (lf 972888033719779464) (lf 6715398563727063498796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282128667113555558440) (lf 1098963531296833558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846103) (lf 3309943) (lf 17181376568) (lf 48932092846103)) (node (lf 93696104703966975552176150) (lf 8855401009271242670104) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 116559910174766) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 1130511270958104632) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13221666949) (lf 9408965512754617893054) (lf 108860778528776) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 878307491057238046) (lf 8560262118987189125158) (lf 6641602578041397330052)) (node (lf 499765) (lf 123155772080156) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 123158724870216) (lf 2056395) (lf 2056395))) (node (node (lf 10537246853) (lf 3309863) (lf 9395896332) (lf 10537246853)) (node (lf 11068316684945203691532) (lf 864791188510081078) (lf 1099005860212703312) (lf 11068316684945203691532)) (node (lf 1026930679425286276) (lf 9371954882630858309662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 1130537656284774412) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 118757322850326) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 85772107743256) (lf 12282388627) (lf 12282388627)) (node (lf 7315529741) (lf 8855256905078282829868) (lf 7315529741) (lf 7315529741)) (node (lf 16040960235) (lf 1269840) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280490633) (lf 3473791) (lf 15570108496) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 8855148809891132719132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 7822284277342989189172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 1044942876092203076) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 7305658325498614562824) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 783718705078321192) (lf 1107986671322398776) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 7084324430306089467934) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 9372026976508780085344) (lf 17114603743) (lf 17114603743))) (node (node (lf 1433743) (lf 3391797) (lf 1153022669072302092) (lf 1433743)) (node (lf 1433647) (lf 1080969471201927232) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 8855247895680004816936) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 16845537300) (lf 16443547845) (lf 16443547845))) (node (node (lf 84022336846697872777953286) (lf 3440993) (lf 9003074039953478221846) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 7822194189957278826520) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130856783495310) (lf 117659287601196) (lf 130856783495310) (lf 130856783495310)) (node (lf 131957302051044) (lf 2097179) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1269899) (lf 900803493190197272) (lf 130857722298476) (lf 1269899)) (node (lf 11511025036863824265240) (lf 7084324429206577840156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 131953475846196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1130538759688732742) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 1144050111280234678) (lf 1099008059235991579) (lf 1597573)) (node (lf 855771350710796430) (lf 810733699330375708) (lf 1153022670682914852) (lf 855771350710796430)) (node (lf 516147) (lf 7084369465202851627036) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 9371954895824997842998) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92919001325703) (lf 3195157) (lf 7969885227341442498568) (lf 92919001325703)) (node (lf 128104447402149) (lf 1008900880973979692) (lf 1107993268392165444) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 98966650126366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 1130504670667014152) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 29139004465171) (lf 3522881) (lf 140747018469390) (lf 29139004465171)) (node (lf 12953444525) (lf 14227767331) (lf 12953444525) (lf 12953444525)) (node (lf 99135164195684672269221896) (lf 9371846801737359360040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1130494776001740822) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 130853024677926) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 9371765728147973521432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486623764) (lf 9371765740242601426990) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114718439) (lf 1130511269750145062) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2483134469) (lf 1720444884563509310) (lf 7231790284410349322248) (lf 2483134469)) (node (lf 55528357437477) (lf 10940022812) (lf 828753596270444582) (lf 55528357437477)) (node (lf 2056371) (lf 8855337961075482624028) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 9371909865326282195008) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3440927) (lf 1153049057083326472) (lf 13624270987)) (node (lf 3020251147) (lf 819754099167117364) (lf 140750776565830) (lf 3020251147)) (node (lf 1728707) (lf 8855337962174994251806) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351))) (node (node (lf 117110136283283) (lf 3375437) (lf 828743700665794580) (lf 117110136283283)) (node (lf 1974441) (lf 16107044931) (lf 1974441) (lf 1974441)) (node (lf 1044953874296242312) (lf 8855220876281263800364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 11006148635) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 48932092846089) (lf 3219847) (lf 127556503011396) (lf 48932092846089)) (node (lf 105015777091751) (lf 9371954879332323426328) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 8855446057362144362542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 1044936279022436408) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1006706695) (lf 141303419248833) (lf 129751499767816) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 963857187447529502) (lf 9003074048749571244070) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 6346436652957855711262) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 117661971955796) (lf 15101304989) (lf 15101304989))) (node (node (lf 774704907278172292) (lf 3375405) (lf 130851279847436) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 1080963977066709046) (lf 8707908156658962727000) (lf 90673421238057828838834188)) (node (lf 12027664485213765386246) (lf 8264916056523206393896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 16845488142) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 134150485868566) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 31339638579237) (lf 31339638579237)) (node (lf 1495254455284219916) (lf 7896071249239915102252) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1941613) (lf 16846094424) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 734172511369134104) (lf 2097232) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 6420223628153316507676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 105565196386356) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 1130534361507938372) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8707610875103090622472) (lf 13355835527)) (node (lf 31338833174565) (lf 900812289283219496) (lf 1153049060304551992) (lf 31338833174565)) (node (lf 8523341871) (lf 8855211861385427648542) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 138004682096667) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745353871) (lf 3424567) (lf 1153049057351761932) (lf 11745353871)) (node (lf 11142112669538808283150) (lf 13087801408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874311) (lf 7822239234749645635624) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 882790749048438804) (lf 1892455) (lf 1892455))) (node (node (lf 87421443301523) (lf 3539297) (lf 101166076067876) (lf 87421443301523)) (node (lf 134702591025331) (lf 94568200896536) (lf 134702591025331) (lf 134702591025331)) (node (lf 7584096337) (lf 9371954890327439704108) (lf 7584096337) (lf 7584096337)) (node (lf 130307833233580) (lf 1130494776941264932) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1279055281468424204) (lf 963877532842246168) (lf 135255903092846) (lf 1279055281468424204)) (node (lf 106115288719513) (lf 94568469331996) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348821) (lf 7896071254737473241142) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 138004682096720) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 548869) (lf 13798700558169410289718) (lf 1071975468972752984) (lf 548869)) (node (lf 990895282651873428) (lf 1143997876692082712) (lf 6789149506826970382372) (lf 990895282651873428)) (node (lf 106115288604825) (lf 8855220867485170778140) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106505241) (lf 7896107283534492270646) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1122313) (lf 3547567) (lf 8707691939896383438856) (lf 1122313)) (node (lf 57727112241161) (lf 11274838056) (lf 891820483728162884) (lf 57727112241161)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 698139315229851656) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9530605704) (lf 3359035) (lf 101164599672846) (lf 9530605704)) (node (lf 11745452199) (lf 963880277192015939) (lf 11745452199) (lf 11745452199)) (node (lf 48933703852101) (lf 9371765736944066543656) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 1044920335634071572) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171548823) (lf 3309923) (lf 127554355527716) (lf 118208171548823)) (node (lf 101716973625493) (lf 95667712540696) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 7084360467899201519662) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 891802896575283236) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1204363) (lf 2056435) (lf 1130538762373087342) (lf 1204363)) (node (lf 1335331) (lf 900805692213452828) (lf 8560262117887677497380) (lf 1335331)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638600) (lf 8265042170506912530496) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11342651529) (lf 3408153) (lf 972852292208951304) (lf 11342651529)) (node (lf 128105521160359) (lf 1080971124496269356) (lf 9003056050843736145988) (lf 128105521160359)) (node (lf 141300197728441) (lf 100066161770526) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 137997836746760) (lf 942181) (lf 942181))) (node (node (lf 46732801155093) (lf 3293509) (lf 101165002326036) (lf 46732801155093)) (node (lf 16174669993) (lf 1144030862041055299) (lf 16174669993) (lf 16174669993)) (node (lf 119310502125705) (lf 9371909852132142661672) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 137998776270870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 3277173) (lf 12348686392) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 105563317338136) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237829) (lf 8855301942174068244526) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946257) (lf 1130531060959739942) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10000343173) (lf 141304358887647) (lf 6124994647185017716744) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 756694358199435294) (lf 9002893904764476096550) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 8855392004271011168284) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9372026958916594040896) (lf 1827027) (lf 1827027))) (node (node (lf 24740957888517) (lf 3260709) (lf 1153056753664835592) (lf 24740957888517)) (node (lf 15772000427) (lf 1008905279020490804) (lf 1153049061244076102) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 116558836432926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1130504670935449612) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235077) (lf 3178833) (lf 891794095449096212) (lf 117108257235077)) (node (lf 7717953587) (lf 17047249022) (lf 7717953587) (lf 7717953587)) (node (lf 1663115) (lf 8264952087519248678956) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 16845832248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84122774184073) (lf 3473789) (lf 13288210502) (lf 84122774184073)) (node (lf 135802102669463) (lf 6346391615862070296604) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 139649654702126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 1130537659237564472) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617368583) (lf 1157564758318907584) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 1080971123556745246) (lf 8707746009480191049784) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 7822176178857304195102) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 139652204838996) (lf 8523620447) (lf 8523620447))) (node (node (lf 1215997189164187654) (lf 3359023) (lf 1153011673955860492) (lf 1215997189164187654)) (node (lf 12684992677) (lf 1144014371850010678) (lf 9003074085033454960744) (lf 12684992677)) (node (lf 13490512007) (lf 7379481348182792060968) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 972862741193359374) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650343447) (lf 3440987) (lf 7305658333195195957270) (lf 30238650343447)) (node (lf 64325255864357) (lf 9371657641756916432920) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 8265042159511796252716) (lf 16040681615) (lf 16040681615)) (node (lf 7584194605) (lf 15973179502) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 783709901133471768) (lf 135254426697816) (lf 1269787)) (node (lf 35737953558569) (lf 7822176177757792567324) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 116560312827956) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 138001997496390) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 286739) (lf 140204310421687) (lf 1130538760896692312) (lf 286739)) (node (lf 34636696838159) (lf 878288799225069596) (lf 8707610890496253411364) (lf 34636696838159)) (node (lf 833265998702641304) (lf 7084360458003596869660) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287234073) (lf 116560447045686) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9740205143286557491204) (lf 3293449) (lf 882780299124572168) (lf 9740205143286557491204)) (node (lf 57728185999369) (lf 810742495423397932) (lf 9002902928456405270596) (lf 57728185999369)) (node (lf 12819226783) (lf 8855220868584682405918) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818512) (lf 10402988040) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 17181032462) (lf 82814444134824463330082835)) (node (lf 11745419407) (lf 13422362691) (lf 11745419407) (lf 11745419407)) (node (lf 48933166948361) (lf 8265006128515753967656) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1130534358286712852) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 3260777) (lf 135250937036836) (lf 100615985488019)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 9371756733043346669614) (lf 1744981) (lf 1744981)) (node (lf 13503584176538450182190) (lf 1130533259848810532) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 7158066364012550996100) (lf 25502318652) (lf 6789032397843495747592) (lf 7158066364012550996100)) (node (lf 417827) (lf 963856087935901724) (lf 8707908128071660404772) (lf 417827)) (node (lf 2056381) (lf 7896071240443822080028) (lf 2056381) (lf 2056381)) (node (lf 1008925627905540248) (lf 8265096213702441074752) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793297612932) (lf 3391773) (lf 1098953083654373384) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 864786796906020910) (lf 1153051260133146692) (lf 128105521160357)) (node (lf 565315) (lf 7896071241543333707806) (lf 565315) (lf 565315)) (node (lf 942147) (lf 1130531058946473992) (lf 942147) (lf 942147))) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 118757188632596) (lf 83417800140907063963435012)) (node (lf 12953428137) (lf 14362894422) (lf 12953428137) (lf 12953428137)) (node (lf 128106595131529) (lf 131952670539816) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1130531059885998102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48929945346069) (lf 3211639) (lf 130854232637496) (lf 48929945346069)) (node (lf 93694038668630720082395158) (lf 109961363914776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 109962840309806) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662171728) (lf 1130537658029604902) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 11074117765) (lf 9445881521099734106302) (lf 91268592222216) (lf 11074117765)) (node (lf 99517413499013) (lf 819744752982736926) (lf 1062940778772955174) (lf 99517413499013)) (node (lf 532541) (lf 117658213859356) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 8265105225299742343240) (lf 1728715) (lf 1728715))) (node (node (lf 10537246859) (lf 3211559) (lf 91268860657676) (lf 10537246859)) (node (lf 24741897609229) (lf 13087703092) (lf 1062968266563715152) (lf 24741897609229)) (node (lf 125908377182341) (lf 9371909846634584522782) (lf 125908377182341) (lf 125908377182341)) (node (lf 1597603) (lf 1044920335097200652) (lf 1597603) (lf 1597603))) (node (node (lf 117110136348821) (lf 3473749) (lf 90170020102166) (lf 117110136348821)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 12282405043) (lf 12282405043)) (node (lf 7315480589) (lf 7822239236948668891180) (lf 7315480589) (lf 7315480589)) (node (lf 1925227) (lf 13288128539) (lf 1925227) (lf 1925227))) (node (node (lf 119307280507017) (lf 3383707) (lf 135253218738246) (lf 119307280507017)) (node (lf 135802505322663) (lf 7379409283991684235292) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 8855256909476329340980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 138001863278660) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 9002749773083725561864) (lf 4765048839)) (node (lf 100617059360903) (lf 1144003926154002462) (lf 1044936275599687736) (lf 100617059360903)) (node (lf 4362592303) (lf 9371702681051725103134) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 9372026971011221946454) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171591) (lf 3277107) (lf 828739302619283468) (lf 1171591)) (node (lf 15906218125) (lf 963875879145463872) (lf 9076897093423981297774) (lf 15906218125)) (node (lf 8486466154191170060422) (lf 7084360464600666636328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 698140415546802196) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836371475) (lf 3318163) (lf 140747555340310) (lf 47830836371475)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122059348295822) (lf 116559775957036) (lf 122059348295822) (lf 122059348295822)) (node (lf 892973) (lf 16509747227) (lf 892973) (lf 892973))) (node (node (lf 1286299) (lf 819738699561877528) (lf 134155988795496) (lf 1286299)) (node (lf 35737953542169) (lf 9371702679952213475356) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 1130533262130511942) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138821) (lf 135805189939383) (lf 1108013062084804712) (lf 1138821)) (node (lf 10551960982613777399822) (lf 783712101566103580) (lf 8560118002699601379364) (lf 10551960982613777399822)) (node (lf 499763) (lf 8855247889082935050268) (lf 499763) (lf 499763)) (node (lf 119311441764505) (lf 9371909859828724056118) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9740205152083657170948) (lf 3244303) (lf 9002893888271801679880) (lf 9740205152083657170948)) (node (lf 11342766245) (lf 954857684640227372) (lf 1062957271447371844) (lf 11342766245)) (node (lf 1581121) (lf 7896017198347805163550) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 747682759421771784) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 8560117990604973473806) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 1008922871206674499) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 8265042157312772997160) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1130538756333289492) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 3244399) (lf 118758396592166) (lf 118208171532423)) (node (lf 9002857885867424759956) (lf 8264961083723387158552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 8264961095818015064110) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 1130538757407031332) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 2483101701) (lf 69826975227967) (lf 6789041405042750504968) (lf 2483101701)) (node (lf 1466531) (lf 1008892084880957468) (lf 1153051257985663012) (lf 1466531)) (node (lf 2056383) (lf 9371810766343270563868) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 8265105220901695832128) (lf 778267) (lf 778267))) (node (node (lf 11476770955) (lf 3522845) (lf 8707836055084459556872) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 11678277678) (lf 1062958370958999622) (lf 8560118005452542083208)) (node (lf 1614019) (lf 9371810767442782191646) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130537656016338952) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235091) (lf 3375433) (lf 135249863294996) (lf 117108257235091)) (node (lf 16174817453) (lf 15033983072) (lf 16174817453) (lf 16174817453)) (node (lf 1044945627757707400) (lf 7084333445201925619756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960348811304) (lf 1130537656955863062) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 31337759285257) (lf 3342711) (lf 108864805060676) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 117657945423896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 9371900848231422787630) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 1130512370469748792) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 9127460872) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 900806791725080606) (lf 8707908129171172032550) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 9371954881531346681884) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 131954818023496) (lf 1663131) (lf 1663131))) (node (node (lf 11610988677) (lf 3326247) (lf 118756651761676) (lf 11610988677)) (node (lf 11068532865973856059428) (lf 900819985864613942) (lf 140753058463824) (lf 11068532865973856059428)) (node (lf 8412670170696942895236) (lf 131951999451166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 127553416003606) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 9371648634557661675544) (lf 16308953267) (lf 16308953267)) (node (lf 7315431437) (lf 100067101294636) (lf 7315431437) (lf 7315431437)) (node (lf 16040943819) (lf 2056272) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428007061) (lf 3506559) (lf 15838576720) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 86871887822876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 7896071253637961613364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 747672310303211528) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 810740302842593320) (lf 140749837041720) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7822194193255813709854) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 139653010145376) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3424565) (lf 891789697402585100) (lf 10671480971)) (node (lf 25841409253391) (lf 12885426211) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 98967321215016) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130493676355878932) (lf 16443547813) (lf 16443547813))) (node (node (lf 84023517546408279848181778) (lf 3473761) (lf 1153051257046138902) (lf 84023517546408279848181778)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978770662473870) (lf 9371909854331165917228) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080994218402152620) (lf 2097307) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1286173) (lf 954852741401444376) (lf 134156257230956) (lf 1286173)) (node (lf 106115288719541) (lf 7895981168451274506268) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 9372026952319524274228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 138003205521488) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1138823) (lf 1112522164304265398) (lf 1130537662727225452) (lf 1138823)) (node (lf 999886538786652302) (lf 819740898585133084) (lf 8707745998485074772004) (lf 999886538786652302)) (node (lf 516139) (lf 7379517370382741323804) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 131953610063926) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187370119) (lf 3277077) (lf 8560181037701221892104) (lf 110511187370119)) (node (lf 12416524455) (lf 1008913530458210348) (lf 140750642348100) (lf 12416524455)) (node (lf 175926223028284) (lf 9371756724247253647390) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589668568) (lf 882790748243132424) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 15944596496389) (lf 3547567) (lf 9076897040647423164430) (lf 15944596496389)) (node (lf 1433773) (lf 14228414548) (lf 1433773) (lf 1433773)) (node (lf 119310502125765) (lf 116559507521576) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1130504671606538262) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 135251071254566) (lf 7895918115861830975622)) (node (lf 1499191) (lf 7822284261949826400280) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 7379562416274619760686) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114718383) (lf 1130512369261789222) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2483200005) (lf 1720444884026638398) (lf 7305577260705321746440) (lf 2483200005)) (node (lf 29140078338053) (lf 10469531676) (lf 8560118003799113007142) (lf 29140078338053)) (node (lf 1400987) (lf 109961632350236) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 9003074032256896827400) (lf 7453250302387237781643)) (node (lf 7181017131) (lf 864790095440904244) (lf 8560262136579375169606) (lf 7181017131)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 698139315498287116) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657349) (lf 3391821) (lf 9002839851673342902292) (lf 86321931657349)) (node (lf 1974465) (lf 16107724912) (lf 1974465) (lf 1974465)) (node (lf 1663051) (lf 95669054717996) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 11007123492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 129755526299716) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 131951596797976) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 123156980039726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 1130531062167699512) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1543577607) (lf 141304291786976) (lf 134149546344456) (lf 1543577607)) (node (lf 1368103) (lf 963857187447791646) (lf 1153051258119880742) (lf 1368103)) (node (lf 12953559213) (lf 6420223629252828135454) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 9371909876321398472788) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3391789) (lf 135249326424076) (lf 1171471)) (node (lf 11068532865973856010252) (lf 1080963973643788342) (lf 1153049062452035672) (lf 11068532865973856010252)) (node (lf 12027736542807803314182) (lf 8855211866882985787432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 738675560569667598) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 3178841) (lf 135249997512726) (lf 1237015)) (node (lf 64325255864371) (lf 6715326495137909162008) (lf 64325255864371) (lf 64325255864371)) (node (lf 1495254454881517580) (lf 8265006130714777223212) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7584194667) (lf 15570526312) (lf 7584194667) (lf 7584194667))) (node (node (lf 972878684850667668) (lf 702645109250031640) (lf 127557845188696) (lf 972878684850667668)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 7822320306140008218676) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 1098986071620747332) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 9002758780282980319240) (lf 11208417415)) (node (lf 22542605918217) (lf 963862685005930536) (lf 9003074058645175894072) (lf 22542605918217)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 698134917183275016) (lf 2089183) (lf 2089183))) (node (node (lf 9597722761) (lf 3506487) (lf 9003074034455920082956) (lf 9597722761)) (node (lf 11142328850567594852390) (lf 1144019866924613667) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120453641) (lf 7896026211044618059816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 1130512368053829652) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834835) (lf 3162467) (lf 107763145932836) (lf 100615582834835)) (node (lf 99517816152213) (lf 9371720692151699734552) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 131952938975276) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957302001836) (lf 828752501791981604) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 103914386137229) (lf 10939990040) (lf 17181818990) (lf 103914386137229)) (node (lf 101717107875993) (lf 6715398554930970476572) (lf 101717107875993) (lf 101717107875993)) (node (lf 48934106603593) (lf 8265006136212335362102) (lf 48934106603593) (lf 48934106603593)) (node (lf 65427854778423) (lf 138005084799056) (lf 65427854778423) (lf 65427854778423)))))) (node (node (node (node (node (lf 155655) (lf 13798732086115580952630) (lf 1130534362850115672) (lf 155655)) (node (lf 990895282651873420) (lf 1144021517937393688) (lf 7305658340891777351716) (lf 990895282651873420)) (node (lf 7084382990303170461848) (lf 95667980976156) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332287332425) (lf 8265042165009354391606) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 40133852209159) (lf 3178761) (lf 9076626821371245559816) (lf 40133852209159)) (node (lf 31338833158153) (lf 13087604776) (lf 7969885260326791331908) (lf 31338833158153)) (node (lf 12819292335) (lf 7822203200455068467230) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 1130484879457419272) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1204243) (lf 3391803) (lf 118756785979406) (lf 1204243)) (node (lf 11745452175) (lf 1080973869248479299) (lf 11745452175) (lf 11745452175)) (node (lf 57729796874309) (lf 7379562412976084877352) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1130531059751780372) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834823) (lf 3342691) (lf 129753378816036) (lf 100615582834823)) (node (lf 134702591025317) (lf 9371729699350954491928) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1130512369127571492) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1597579) (lf 2056427) (lf 1108019659154571380) (lf 1597579)) (node (lf 303139) (lf 900827138327379996) (lf 8781623046772594769956) (lf 303139)) (node (lf 1548467) (lf 9371765730346996776988) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 109964048269376) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13490135177) (lf 3424537) (lf 1044909887320621064) (lf 13490135177)) (node (lf 12416524453) (lf 11543085091) (lf 1153049061109858372) (lf 12416524453)) (node (lf 17248559293) (lf 9371765731446508404766) (lf 17248559293) (lf 17248559293)) (node (lf 827459) (lf 972862740790706184) (lf 827459) (lf 827459))) (node (node (lf 29139004465157) (lf 3342661) (lf 107762072190996) (lf 29139004465157)) (node (lf 1581231) (lf 1080981565829988419) (lf 1581231) (lf 1581231)) (node (lf 128106595147913) (lf 8855446054063609479208) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 972862741730230294) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3309941) (lf 118759604551736) (lf 1253401)) (node (lf 65424633258023) (lf 9371810764144247308312) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 105564793733166) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 99517413531813) (lf 774706001822973982) (lf 1153029267886997542) (lf 99517413531813)) (node (lf 4362575925) (lf 116558702215196) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 139650862661696) (lf 1827019) (lf 1827019))) (node (node (lf 1946263557) (lf 3309861) (lf 78074720927756) (lf 1946263557)) (node (lf 11745452171) (lf 1080962874132160564) (lf 1153051260267364422) (lf 11745452171)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 882790748511567884) (lf 1925283) (lf 1925283))) (node (node (lf 117110136316053) (lf 3375445) (lf 1044916484390387732) (lf 117110136316053)) (node (lf 3691405331) (lf 5829873772398985314328) (lf 3691405331) (lf 3691405331)) (node (lf 5436432453) (lf 8855247897879028072492) (lf 5436432453) (lf 5436432453)) (node (lf 1049465172316979368) (lf 13153894427) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094462613) (lf 3506557) (lf 118760544075846) (lf 101715094462613)) (node (lf 100617327796375) (lf 6420178592157042720796) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 7084369478396991160372) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 1130538758749208632) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4764852231) (lf 141303352131776) (lf 7969732104954111623176) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 10940039198) (lf 1153029269094957112) (lf 88859811084653856798556166)) (node (lf 864795044384964764) (lf 7895963155152276619294) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338079) (lf 8855446079352376918102) (lf 6510338079) (lf 6510338079))) (node (node (lf 10671480971) (lf 3457327) (lf 8707610877302113878028) (lf 10671480971)) (node (lf 11611185293) (lf 1144014369366499382) (lf 1153051262549065832) (lf 11611185293)) (node (lf 118210990497927) (lf 8264925063722461151272) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1130522263255973902) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836387863) (lf 3473755) (lf 828744800177422358) (lf 47830836387863)) (node (lf 64325255864341) (lf 6641584554839210524696) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 109962706092076) (lf 14966907023) (lf 14966907023)) (node (lf 7584194605) (lf 16846274670) (lf 7584194605) (lf 7584194605))) (node (node (lf 237595) (lf 810737553325326360) (lf 17181638744) (lf 237595)) (node (lf 35737953558553) (lf 7895963154052764991516) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 8855401024664405458996) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 1130522267014070342) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548883) (lf 140204310323415) (lf 140751984590875) (lf 548883)) (node (lf 10551816850382935736334) (lf 756694358065217564) (lf 9002758795676143108132) (lf 10551816850382935736334)) (node (lf 864792845495894168) (lf 7379508363183486566428) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691760790363645214744) (lf 9371900852629469298742) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 9740205152082650513412) (lf 3326217) (lf 7969876220142187741192) (lf 9740205152082650513412)) (node (lf 10920724715757726105608) (lf 819749701120606252) (lf 1153030369411907652) (lf 10920724715757726105608)) (node (lf 17114325167) (lf 95668115193886) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769360) (lf 16845438984) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10134659219) (lf 3350935) (lf 6789140487533087719438) (lf 10134659219)) (node (lf 16040452263) (lf 13423370312) (lf 16040452263) (lf 16040452263)) (node (lf 57729259970569) (lf 8855301938875533361192) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1098963531162615828) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 3309929) (lf 17181212708) (lf 118208171532435)) (node (lf 134702322458773) (lf 8855247886883911794712) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 7084369475098456277038) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 1071946881670430756) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1089541) (lf 25502253116) (lf 7305541231908302716936) (lf 1089541)) (node (lf 1351843) (lf 963856087936163868) (lf 9003056033251550101540) (lf 1351843)) (node (lf 1564851) (lf 8265006121918684200988) (lf 1564851) (lf 1564851)) (node (lf 1008925627771322520) (lf 8855392024062220468288) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1138699) (lf 3440925) (lf 1107960283043332104) (lf 1138699)) (node (lf 12416524425) (lf 1008901984982138926) (lf 9003083072441500418116) (lf 12416524425)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130533257969762312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83418980840614172431630340) (lf 3260743) (lf 127553281785876) (lf 83418980840614172431630340)) (node (lf 1417385) (lf 1144031961552699459) (lf 1417385) (lf 1417385)) (node (lf 128107668906121) (lf 9372026945722454507560) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040680) (lf 1130533258909286422) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 31337759301641) (lf 3252619) (lf 134152767569976) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 8265096191712208519192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527921232) (lf 1130538757541249062) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 13221601413) (lf 9445881521099733975230) (lf 101164197019656) (lf 13221601413)) (node (lf 125906229502117) (lf 819741998096760862) (lf 1098969576328790054) (lf 125906229502117)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 117661166649416) (lf 2056403) (lf 2056403))) (node (node (lf 11610988683) (lf 3227943) (lf 101164465455116) (lf 11610988683)) (node (lf 59926403964965) (lf 1144013269854871604) (lf 140751984590928) (lf 59926403964965)) (node (lf 1026937276696404162) (lf 8855446048566051340318) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283269) (lf 3490133) (lf 101165136543766) (lf 117110136283269)) (node (lf 12148170899) (lf 7379400274593406222360) (lf 12148170899) (lf 12148170899)) (node (lf 7315529797) (lf 7896026213243641315372) (lf 7315529797) (lf 7315529797)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939))) (node (node (lf 119309428007063) (lf 3408255) (lf 17181491270) (lf 119309428007063)) (node (lf 135801968320663) (lf 7895918118056491204636) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 100067638165556) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 972885282054144068) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 1153011673687425032) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 1144021518340046878) (lf 1062950674377605176) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 6420241643651337650206) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 139652339056726) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745353871) (lf 3326259) (lf 8560117989505461846028) (lf 11745353871)) (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 7822230227550390878248) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1130485979774369812) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836371463) (lf 3375457) (lf 8707908120375079010326) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 7084324427007554584600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855441318030) (lf 9371900847131911159852) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057873069) (lf 16510050422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302683) (lf 878301993096364056) (lf 135255500439656) (lf 1302683)) (node (lf 31339638497305) (lf 6641602571436743295004) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191327264458147414166) (lf 123157382692916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 1130534361642156102) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 1144050111280365782) (lf 1130538761970434152) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 878297595318222876) (lf 8707691955289546227748) (lf 86441664369572064459407374)) (node (lf 499755) (lf 98966515908636) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 8855446061760190873654) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 10268778631) (lf 3391763) (lf 1153029265873731592) (lf 10268778631)) (node (lf 101716168335525) (lf 963864884028997667) (lf 1071964470836330564) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 8264952079822667284510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 1130494775062216712) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1220629) (lf 3473729) (lf 9002893891570336563214) (lf 1220629)) (node (lf 8781505959233624260750) (lf 1080980469741125716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57730333745161) (lf 8855337967672552390696) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 16845553686) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 3285391) (lf 127554489745446) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 8855256894083166552088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 8855256906177794457646) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16175194287) (lf 828753601303609382) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 1720444884563640414) (lf 8559928836122088685576) (lf 4630585349)) (node (lf 1351717) (lf 1080949679992627228) (lf 1153055656032239652) (lf 1351717)) (node (lf 1466539) (lf 7822320292945868685340) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 8855401031261475225664) (lf 680011) (lf 680011))) (node (node (lf 13624254603) (lf 3359007) (lf 8707908112678497615880) (lf 13624254603)) (node (lf 1400875) (lf 11677491246) (lf 1098987168514834502) (lf 1400875)) (node (lf 1630403) (lf 7896107270340352737310) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1107970729612066824) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626131) (lf 3408201) (lf 17181081620) (lf 99516339626131)) (node (lf 1974445) (lf 1144037459110920227) (lf 1974445) (lf 1974445)) (node (lf 8560262138234951729288) (lf 7895990184446622285868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960214593576) (lf 1107970730551590934) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 48929945329673) (lf 3449251) (lf 13153992772) (lf 48929945329673)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 117659421818926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 138001057972280) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 118756383326216) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 954852741804097566) (lf 9003056034351061729318) (lf 8412490009117514285188)) (node (lf 499757) (lf 131951865233436) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 9372026963314640552008) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11611119757) (lf 3408169) (lf 127552744914956) (lf 11611119757)) (node (lf 11068532857727317475340) (lf 954863182198366262) (lf 1099008059235991632) (lf 11068532857727317475340)) (node (lf 1026937276495052932) (lf 139648580960286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 140754333827084) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 129752439291926) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 6198817661073102192664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1495254455284219972) (lf 9371765739143089799212) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16040943787) (lf 14496235547) (lf 16040943787) (lf 16040943787))) (node (node (lf 119309428007049) (lf 3539327) (lf 15972810832) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 9371657643955939688476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 8265006135112823734324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679253) (lf 1130533261996294212) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 7969741112153366380552) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 819747502097350696) (lf 8707908139066776682552) (lf 8486322024707295297670)) (node (lf 8523341879) (lf 7895981169550786134046) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 139654083887216) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 3359031) (lf 1044912086343876620) (lf 11745222795)) (node (lf 61027123585063) (lf 12886237248) (lf 61027123585063) (lf 61027123585063)) (node (lf 40136939708425) (lf 9371756729744811786280) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517546404981246148614) (lf 3490145) (lf 9076897045045469675542) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 8855446056262632734764) (lf 6510223433) (lf 6510223433)) (node (lf 1080994218402152620) (lf 2097403) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10478020865789331144716) (lf 954846689523949592) (lf 135255768875116) (lf 10478020865789331144716)) (node (lf 101717107974313) (lf 8264916049926136627228) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 139650057355316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 138004279394384) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1204359) (lf 1144050110474928310) (lf 1099009161364930670) (lf 1204359)) (node (lf 999903581552459926) (lf 864780749122306076) (lf 7969885242734605287460) (lf 999903581552459926)) (node (lf 516123) (lf 7822239228152575868956) (lf 516123) (lf 516123)) (node (lf 123709622493337) (lf 9372026953419035902006) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10268778629) (lf 3162391) (lf 8707754990291166740488) (lf 10268778629)) (node (lf 11342766217) (lf 1080958476085461027) (lf 8560262135479863541828) (lf 11342766217)) (node (lf 175926223028280) (lf 7084369466302363254814) (lf 175926223028280) (lf 175926223028280)) (node (lf 140752589652184) (lf 1130511267736879112) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 29139004497941) (lf 3178821) (lf 82473304375316) (lf 29139004497941)) (node (lf 16174669997) (lf 14227767363) (lf 16174669997) (lf 16174669997)) (node (lf 128106595147973) (lf 8265105207707556298792) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 882790749182656534) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 3457393) (lf 17181229094) (lf 7896026205551489900690)) (node (lf 31339772796967) (lf 7896071238244798824472) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 7822284274044454305838) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 137999850012710) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4630683653) (lf 14093884494345342271550) (lf 666607517010395144) (lf 4630683653)) (node (lf 55528894341157) (lf 13087506460) (lf 8707691956389057855526) (lf 55528894341157)) (node (lf 2056363) (lf 9371846795140289593372) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3522847) (lf 1153051256106614792) (lf 1155085)) (node (lf 7181033515) (lf 900818886352986164) (lf 8707836089169320017990) (lf 7181033515)) (node (lf 5704851525) (lf 9371846796239801221150) (lf 5704851525) (lf 5704851525)) (node (lf 1892547) (lf 1130484879725854732) (lf 1892547) (lf 1892547))) (node (node (lf 99516339658901) (lf 3440973) (lf 7305793440084505690132) (lf 99516339658901)) (node (lf 1080969475363537064) (lf 1144046259834699888) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 876619) (lf 9371729710346070769708) (lf 876619) (lf 876619)) (node (lf 132506789159081) (lf 16845668388) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10330573028832560988180) (lf 3391869) (lf 134153572876356) (lf 10330573028832560988180)) (node (lf 135802505339063) (lf 9372026936926361485336) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834291348) (lf 9371954891426951331886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952557) (lf 1130533261190987832) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 2617319431) (lf 141304291786944) (lf 135249057988616) (lf 2617319431)) (node (lf 30239724216359) (lf 963877533244899358) (lf 9076897053841562697766) (lf 30239724216359)) (node (lf 12953559197) (lf 6715371534432717832222) (lf 12953559197) (lf 12953559197)) (node (lf 123160135106716) (lf 8855446078252865290324) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 25840603750411) (lf 3440941) (lf 17181016076) (lf 25840603750411)) (node (lf 11611234469) (lf 12215148598) (lf 9003074076237361938520) (lf 11611234469)) (node (lf 98531217821732469624815622) (lf 94569274638376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549))) (node (node (lf 17044108140563) (lf 3277145) (lf 17181098006) (lf 17044108140563)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 64324987412517) (lf 64324987412517)) (node (lf 1495254455284170764) (lf 8855301941074556616748) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 62129722712109) (lf 16846225512) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7969822186296669536392) (lf 878287699444989976) (lf 129756868477016) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 6715371533333206204444) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 109963242962996) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 1107993268392067099) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 1153012773199069192) (lf 13355901063)) (node (lf 57727112241189) (lf 1008898686447255592) (lf 1153051259327840312) (lf 57727112241189)) (node (lf 12953575607) (lf 9371720695450234617886) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 1130480481410842632) (lf 1826975) (lf 1826975))) (node (node (lf 1171597) (lf 3178809) (lf 1153051256375050252) (lf 1171597)) (node (lf 11142328842320922066958) (lf 1144019866924638272) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745223) (lf 8264961092519480180776) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 137998642053140) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879251) (lf 3195235) (lf 108862657576996) (lf 118207768879251)) (node (lf 103916265447589) (lf 7084333434206809341976) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513271053890756680) (lf 9372026947921477763116) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1957999) (lf 1130504672546062372) (lf 1957999) (lf 1957999))) (node (node (lf 121506572181645) (lf 10201096216) (lf 135256305746036) (lf 121506572181645)) (node (lf 106115288703145) (lf 7084333436405832597532) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603545) (lf 8855301946572114755638) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386390102) (lf 1044953871208480856) (lf 13798732086116386390102) (lf 13798732086116386390102)))))))
set_option maxRecDepth 524288 in
private def p38259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73403880ac87b31c7c03a84ec87af0f5c21783d8a8bb1b9c3a353c9844e4f22a27c229289d516e11483a3050609a49f68734a8b3233c44ac9af1129515e36486bd28ab178c2765453802e004c0cd545180260672a27c70300d209a2a26c229021206ac1d0826902ee23441cdc99711410e5e1cd8427072d512e0f4866508fa20ec97f8212a89319dc27085eca88f19643378696a6b702049ad5445828219742dc54438ce21a6aa20c67d0f26212a9b2c48f26c9350622684571a81068e0d19125036e469a0d1c1b5037644b20cfc1a3003e067aa1fd43f2882461414391a8a8830a2c146917aa87f41648278289209520064dc89ab100150f681c905d06d6412aa1dc22f009a094aa1cc46f0cce4ed2a1bcb9107e2376aa1ad435225a469c0d59152a86b50d489281b3223d50d60dc81ad229d50ce0878150a8631f7c62347f18cb21fae30e86968efb1fc435a87ea8ef31df43598778a85f4ee43b682d9285b2714470c9a111c150ae3808732a8530ae418054278dee096a2d1c5a30cad50963a9879ea8471f3437987e8844310ac2128675044103d607a802ca8430efc1dc8442a83f121c1e8541d821e0672a0dc6b128331acc3cf5311a6220c02a09c90f13212376a0988dca6971bbc9a554178e0601b4399886b90d62622120c22700760b4412054158cee195a40fc82310c1206e40d86bd103d4f4e1a1842327a626f2a09c9c1139d502609c940884ef08c43908276a82318ec31f856a8d3f12d432c84d68d3b1a7c31d869c921b108c48e890ca81f0ec44e888fb936e23eaa06c71910822062a05c4b50de6135c32e85b30941502632e84a0a6cf12349b354079032205c1e785ee840f07b4103448189021e7aa02c6750d2d500e11982c300595006420879ea7d701849f553ff874609a29fec88710d721ac49484dca7f71c3c26ec4af09b94fe618888470f3d4fde257806d09bd26964cb89a4a7eb0e6420853f38226176c2c553f18ce215b2461c8c327df26ec44453eda62e26224a2d3d112894fae25784dd011e4fa649489b9110d4f9e28a84fb1d454f967e283631e214f8e2cb93e19386252e4db894aa7bf12d4295804909a94f7636788250fa2195a9edc68310cd4f663888742a7af004446089b910d14f56211891127a7273448249bf88da126243ec9bf10fa25c434553d1937224a29e7c22704814f36229882a8f9f20943e753cb8ce21a5a3e7c7cf0cad4f261b186d9007a090a9e3c6d70a161cca9e2c3f3119626e447f53c3821e054a9e0c6810922214298ec48926394ed69da868aa77f208c33c8813109d4ef60f4847502ca084a9ddc46d27194ee622b876d105d4ede34693b5893a4ece4bb89791231087e0f7821ea75f19cc9d753b18c0e1a1a983c763260d4ebe4118859275b121442853ab8ba207e643f88ba82b7079c345859303f105560aa801702b521be02984d090db0044437886ca7531a349d3c83d274b4bf44b748a7936e229a9d1c48f10a54e8637484cea73f08c41e082a504e94e764af888aa7371b6412053998b4216b432b539784621c5c1508272a72b1b9c3a1539386aa110a9c8c34d07a54e3e0298156a71b113424e4901a6fe24029c5c9b913114e2608781a090a7208c4294903932e240a9c3c4b5045e015401653858dde133a4d3d3830e65226e4dd889a90ef21dc4d35383a6fe262a9c0c6f700aa134a9bfc9bb11854df62e0860ea6f71f3440e537986b2102a464c051071e055a43dc87b11910c2e01680bd83e602f2182c30b060a110a4afc99712bd221645f868d110a25ea9b6c025034922de9b688b6a6ef208c13b871d0e42214a9bac72104e94dce1188276a6e3043c0cd536f88ca08129b6c9cd12dd4dae0a581390059051609a81450059081632e8204a6d34d5434653678cfe07bc07d8220a6cb208c33e879d10a14d8e118872304ed4d4e0f69352a6c3248c44ec99711394d7e3e687e6a6bb26ec490535b8e4609d24a9c9cd12a54d664568970a6af270446e5355a60a25c24acc953139a26f24abc97912b121fe43f895691fb25644bc88fca6a7117c1035351924a25b4463534f830a0782426c82310994d3649089bb13154d2e3a987749337266c3d6534991ea26dc4e1474b8e261d023a4c7490d621d2a9a3c23922f5272e44189c6933f1c6440c499b939627344cd48819102267a9a2c455265d4d0e97e89bca6830f6c21b8316a67f08cc11a8442a64711ac991533d922622b64e088aca6774ca424c5339922623ce4e088f2a66f12e425d8656a66b16042e8499d933a1eba999c1170faa16e2998c76505b14cbe3b2882ea65b0d34160c2c108c2110a995c1e703f14ca69828912a64f118c09f84a0a64b081c101846302ad4c8e1a183b0a6430ff40f0531f828e078a98ec1ef0306087a98dc6f309a94c6646093179372232a98ac9d72627126448dc885123525f6435897d0d5d4c46988883c81370ff404d818703c14c464e988e79342239a472c9cd11c94c3e087802ca61b07bc110530b8b0616e2984c24905694c1e3d6882f133b2674982c9c1137d4c0e4889301939a22da97fc9d5117b25e445e52fd939a272a97dc49d25f3272c4e689109107220c459420583da050410244a183da081224fc4a10826127a97bc1e7089607e297ac1e90cce11bc10952f38156078a978c3e708d6127a977c5430ad5) (ReplayFast.packedGroup 6 0x25a64cb89b0869726ec1a54869937221a23a8c9930ea11abe4c386ae92cf2614357496593061aba4b1c9810d5d18e64b5863892c3259431c490b92ce18e2484c9610c71241e4b4863891df258c31c44239216108a476c909084523ae4838422869723ac1a5489791de0d2a439c8ed0695043644b810c802321cc008487190e20042434c869002121d643a801090f321e400854738dda51caa64c1ed299152b603394acaa67196ca0255318c22511aa2bc07f28ad5266036949887b312dc1ec54ab8a0252aaa13c22f284d090636e8240a7e712ec9f95441904651029fdc06d27f54f2614493c890df12d443753ad90464eb29c2c4b527094e8625a93a0822b07c408a42c984660b22425c8231095213e411884e90a3208c4284273846209ca138c23104e108060f68200840707b4101420983da082212dc22f04b50966117825884ab08bc12a4257845e095a137c23104dd134625a84d089af12d426b4759904e1d62276c4b709d90d5e11a83568b1712ec2c54253845e094a10ec1ef0439088e0f78222843707bc10d552f88b220b2269c4b509a5133e25a84cea6eb01f49ba54f38cfa53caa76c71f29d94e7e03e939ea96701e4a5953bf89164efa9e0c82327814d8e0409362a70312d49c0546b8e0651aaa96c17b005951ae285946aaa5719740ab42698e0608a4a898268aa5318fc2b85527809212dc37984d2aa4b045c0ee46a38f161a8c39755238092148405655218dfe544ca32551f8a4a12dc2f083d8a97f18ec9c5c63f0ad9232e38088cb271650aaa5ec6ef297d4cb6243932c916722cc21189791215129625294bcaa3b0d640ab48d5921e2352a8dc8411035530615784a9082124a614194c0919708a425788cb125209a426f839d0b8206821dbc3b70885540638c9500a7db4fb43985519809214aca2f55178e0221aaa35c03f278e4d34a35544f8506513aa8ac283012a544e9f68732a6eb08c41e79374a8eb51d439855118c9a17daa87c23107861c841384275846209d413983b70609529611894a4929327044a4546b895a1b5ca35550d853a4d6aa7ac05f0e6653d4a7e550ba67a125aa7dc4af29f51f3e3e786570226162a2d7c1110cad168e2d785a2aa1308a417c8266898b12b426255078daa1ccaa82c22904d1530611487032981540e14e83c1081d525611494ad05f252529fec70127f954064208816a9ff1c0426e535b84624d6aa7ec033036e0242a7dc5c509bd4d6e1e0935aa9f302dc32b54f78daa50aaa52c7212949504e44794130e6153d6a09888ea9e71e749d154f1821206b40bb54e783a2539aa2ac07f28a953be2b38656a9db12dc03f85eb09d95136034944ca9d70acca7553ef85664fba9d4c00b01c925fe33293a89147181c5d8400d8e0a1d3c40289ad136a26ec487897f11461abc0068176a9d71edc3a24573836a0d9c4d7456f8ade191c2b953c58dbe16543f049af85020e8c9e28094912326e44484995935e2652a5dc1cf297553a60e994e7808a02b2a72c5a70c5526663c588d5121e2662a4bc6e9292d538e04a87c7135323543f0890f1351538642a94df8ce61a6aa6ec67d266d525e2d49496920b27344828422914322844cb888aa94f1c54a5354db821206b42c8803f025d183e0db85930c1d536635d8742a9af11841cc46958ce21a5226dc4db011953362e294cc89b7223c4878933095e136aa66c4af05021c3ca6694d5874252624aec92913722574307549180da5244a4c54d384624d6a2dfc1c5015916ee2dd863d0b7d523e036948ea9a301b404a9491a9222352a67c8770fc1135625a84d4a99b51f426f54cb89ba039444a892ca993197410154c78dce53163898742a987193432385ec913f26e444f54c1874209a2a5fc4b5009e134aa5ec381082152ee2f283c5033d523ea47947d012952e60309493a926024204ac22901290efe1dc83bf05d552de2e0881aa96b04240bb54558e2a12dc2919454a9670c349cb54b18d7e1b0401654af895e0eaca31949928fb51f449854a78dd2529aa56c70709b952ae030948e879b19f442943c987920f3422149b38a3e1d12404c9bb12fe1aba385c70b095e518c2e58931101225b44d94925846209d243bc877124926ae4dc89aa900f201c04654a9a92602329ffc22900be025638693fe8127024c0008094a94f147c3a054a5878609d2a51c4ad006e13129c4c1c72711525e25a9496a94351c43b953ef8f6e1d22490c8ad1171201e9f7892083fb07f40ac4803900e1aa4401549f806e17d2a4bc053292d527638b82a129371f043a1549984521c3c134539f8e2e4e7aa4bc52909a95256498947d04cd524e4479491921e24cc9fd548f895e1c2c2e184dea91b0c3c9cb548b89225226340821ea90f263c399499193222352a27c3a106ce4f14a2754858026008c37985a709a9520e38183a1289e4fb42ef54818b52054a175c2eb05c2110aa3fd35d125551f64b688d2a8f71c64420940da81a51e6361879e8bbf1b4c39945db8bbe176c32b54778e6651d69e88988a8e71dd4a38c6c30fcd17d625686df0b1e13122f9c5f30c8a17d2a37c6150b0617c2a36c7cd0de61b3aa35c591098951a631784e10c51519e37985a727bd4c6e25a931a800701740bb8003012151961d5944e9323243c4c8872ea8c71c2c2e584dea8c350ac030898f012222364b6888ca8bf)) (q (ReplayFast.packedGroup 6 0x45f2252c48b0885041e08386a3230212940819550894b14ac8c14107a20645e4ab49539136e1a8c277892f020e0f742fc86a309de45fcaa384af27f6463c49584a92312045c2528e39297e040c103849f189a244c45692f6a313040caa4410780e2040c8bf84af27f624ac496889500ca08a486580b101c6082c0ce941d020e54f4891514d8852081a497c6a30396074403285f909de45fc8919547229a4fec497839b29e20e741d5918d231e546c2b749b7936e4612702c6d30f521cb24dbd5690d4613bc032917f22f64fec14193d1136e523c4c49189231a261c8c58e05231d24a60348928aad34604ab495438206550aab5c3890b6955a6351852122f9548636b9520aacf559439a547589ba1e9ca3a5565931255869e893faaabf1f4440e553981521a8aa3bc70109ba1b5ca3b55018d024c32a36c6d30f521cc289cc5212aa11a8e351807322724e6ca365139853e1a8a888c13b022938163e69500996f1b7c26246a38d4654e4aaf4ca1994232dc0b28e04994305a40b38ca08d471a8c88149458b521352351d1792272251488886a3020645fc5d6806327f624b444a9561128a059c7275561aac2038a351c6a32299444689c918100ea4444056804900865542ab0c0b121955546aa890ca9127224c0725111928a01d4a9d83d9055e44448c054f7884a0f6a438c87101c9251689c9561128a53dc316862b0cb2558eaa29442aac30acc4a255278c8e1a6a4a2d1812a4e01d49c584ed0d6246044a2804909a554de3898746a9ef4604a7b8075271654daaafd3ef0add557622f84a0aab7120c10d55598912086a888d11122f5555e1a78114a273040c89c55558f6a1d02aa9c353022944e68659181227255462a8917c90e32254438554f8c8e1a5aaa6c29f00e6518aaa0c6d7137144e689c9102a40f22fc31c5139a2721ba4a9c898486170874322830a8e6f134c26886f30b711cd639b86a10e6944e6aa0920703a244e2aa5c675043944e689c86a3014a025c2b7954b28c645e2aa5d17f095e4fec495954980ca08a489190cb229a042401c80b110d9481eaa0920700e60294a365547a2fe460c2e2914ca40f550489c86a322f245ecaa39207292245faaa3c3a122994c6e2d9931aaa83012403a9540aa8b1f043a4553980ea4e2a9a0c7110add44e689c922380921ba4269430b8436087421784310c8e045418551638d02088a4c2c9850add44e68c0913900ea549a89cd1812272549a7c2cf851f0e195a89cd1390d4646041ec939b22c6075ca9b5221890e4d0290fcca507c2326a8b1c3d722f645e48b18d03240f0a0c8c25139a30244e426c9526a2c319fc10e51398d464604157829f2a8a069c8b0921f244254e490381d328ce44e4a279222aa8b0124aa0c4ed0d62134a8b1c3a10746458a351d541013e1a8aaa1c5512195550603886a3002e489aa9fc6d70e6154ee38d84ecaa73485427d9212928b4614283917c8aff25142bf46a38d4601c48bd81cb055e02b2a9bd1850a22460aa3ed47d29311a8e03891810d4602b4a2f81c52a6e4e2c2b794bf29ee54544c2912323060f7437486e722fa16dc1cb918b0b220d9c6ee5537a30646048c295370ade518c288917905063462a9bd1850a2254da351c2b30d464604a9d81cd2a7201c414f81032206489c8bf91792196019c083810f095e08a49fd80b1224624aca9ec03910d954ee3518071014a460c913810f224606e45d6553980e254de27694ed27361c6c8819111a30a45e48c69111231154d60879226aa2b1914326856c8d474604a8a86a2aa4f461427d917eaa2b07341ee807105660a7c19d8323220646148bc922709f6141c087917f22fa448c27694670e360e5c8c5918906ce1e9c17c8d888d471a8c8c054f7a30613e48bf46a384f201c4159829f243e53b43518511230953ae066802ca9ab1224a66c675261952be32d8463040d516632d8202a7f30394a2c8266a43f4fe490f84fb244952563da8748a9074f2c3389528a8db15bca31c30f28c31c74139545b8cb2510aa03c67f09224c32914c89d0021444603287a713991a8e8889225241248a403286a30129489e0ce81a1091219fc98646a38e06019446989310d46487c27d84dc8d474c5c4c488cf132a1c0c276871b0d46489a9fcc51109f248829cdc72309d94e2e38a84eca6ef037c4365331a79619c49c546a38f4e0be435147cfa66e1f3a992c721280d4c8e290952684eb0a7413a49cd8e06516a4e0c50328c126ee0f6932493731c0ca8a49b78e0e52524d7c05f135d1c2e035870a936301b4a6649a18506520a4cbc23126ed264e22b9330930f13fca7b49858e2253aa2b9c05f0ae5260e25a946c930301b4a574979895e518a4bbc06d29a925b63dc93f892d7089c9cd420f83d2083a10ac1e90429091611382448487089c12141fb83ce07ea0fbc1e703ed24761ef9322842f07a410b421383d2084a108c1e9042109ae114826a84cb08a413244df895e137a133c22904cd22fe48e88be916b247445a490792f2241a4a7c97912ed250e4bc894e921f25e44a148a992f222a244bc90f112d21e64878878911f243c447487592da21d2498c96d126125064d0894091b3268446c4939936e24e247ac9b711e923be4e088ee91d72704475410d9382043249ec9c112791d464e687509213273448448f7939a23da439c99710e5) (q (ReplayFast.packedGroup 6 0x5b4697c883aad9f121442c96c4ad9b216c34e56cb8e4209c2b64c7df06e15b1e2c38114a1ff032c87f565d8cb6117c250848510b219ccb2e84aaad8b116c20084aaad8701e413756c185721d9cb5fc0cb05b15af615c825f05f95aeea76939b07a55a0eb4189c2ad731e14b5a56b783160f52b5ac47d0cda20f234cc6730d315ace1ad8904ad63151405e56af827e0802b56c6f104ad592608b9648ad571154b0f87df116a2724b4554798d7a51e2b54c65b27955a9e15c95f0ad4b1f442c556a18cb65a82b51c45b09555a8642c94dead3f241446d82d4ad3b01f4137569b8de20952b4cc25f05f55a5e22d9046ad2b4d241b756938cb6510ab0bc6592c2d156e2ad86330d0d1eae15c89bd138a2394470888105fa0b5413f87aaad23238c44181f6ad1f53b42b7568d85720b62b45c76d10615a263cb80f30ae15a1e052840303c55a16337869aad07252c2cd56738a8a59cab40c26d283d1dc643a89668edf1dc43b786ceacff11c441d567d88a61f7c41645d1ac261742b3dc46501ae0804098813d2c1e18fc04b802d2806040405e567581aa59d2b3cc3eb093159de3c2883caceb033c016567381d202f2b38c34d072959be34e86970ce6217ab36c5470b2d59ae994882cacd31bbc26a5667a67620b2b32c7f302ba0f5ab31c4992cc34ca44175611ac22155ab2fc8550d3959760ea8698ac5f114cb17882cacb723ec45d56598de6134ab2bc27126c61e6c2b756558e3a09c2b27c4652c9d594e2c28114aca322d44a8564f8cb6583aa06c719281959361238392ac97160c2f756498faa0e521d7c25f075d591e06b8200ac8b18649e55643828e0e52b20c6590c3e4f2a4cdc785133558f632d963cac7f271c4a786869337266c41e563d90b6510ab1dc675263958e63b293452c6f50b416a48ed8686097c47688e705f9586e246961aac6b11f441d92ff042958ce3fd8e6aac63047c995562fa6920dc2b16c14d094158aeb09883eac53252c2cb56278cb65572b12c7fb1075588e1a18904ac430d7c16d56178cde585aae1d5c30aad587e22780cb2c3b04ac0fb561b81de5332b0cc61f0cb21a62b0bc6110d31585638b8270ac27255c4ea5611921e271ab07c0d7040d229645688a4ac1b16ac3be560b80a2094ab04c15d0fe60f52b03c6eb04a9581632d9352a2cb095412986b1002609ca839c65b040d411e23f83fb095541168b2904700da01ac8225047a2ca41cc0349046a2cb017402f806122c9580e02f85010e1e02449f484deac030714a0e55ff808e095a4d9c6e9136557f6ade8365120157ee37386e925554d4602095bd26a217d20ffc04b02b207b40ff8656a61f01dc98755dbabb6110aafcc6d9006a2224443937f262e25ac1219577089e0ae465bc70300be55dca82834308e60c0447388ec8b2b165465b431580f20c52afbc88d131e57d63818732abe71c0c9e341fd809607f40ac933f29d557c648288db05b1568e019850d2b254dde026825682e7221c44f9317111208a4ad183a102121aac132937702e5573e37b95ceabdf230c12142ad80a20ab2a8ec6e32a3957b633d930cabd7240c1f941fd809607f2996c6f700aa4cb2af4c0510716094c2329432abcf25542e655e5809e13424a2c51d1289578e36a95e1806606d44e055df8dee015426b55dd8592110aaedc7570591576601b8090abaf1e8439a55d58062016c04755d38bc614749cd55d1854e0e1c12c55cf80aa1352ae6c0310dfa504e3d385dda826023a2ecc5dd0bb2195aabdd57b0485521e4469486ab970be4abb55c983520242ae3c5a910dd51d637e9474ab8b0154ac8531b80a64c6aae1c9411215564614d9590ab571ba4ad554ef8ac653ba156c2ad0dd657061c28258ab7b0d94ade55bf8dce1d02adec6e1048556ee383803127d51d1638a8744ab730d341ea490192020fcaabdd57b025d5586ab08886ab6f1ba42948746ab6b1c5428f945c84eb020413a55b38e2a148c3a355b180fa5642ad7c3bd081d0c16ad682750d62096412b837705be0c1422183bb04dd56b6172837f04a556ae28f84d2ab531c8c13955a785be110aa56c05b295a4fa404655a580e602b2ad1c06907425412ad0c94b12c1565e02084f52b2e090aabfd57f1315567e31d85f0ab3b05fc08a559b80e2072c05655998dd6095aacbd37f131650aaa0ac58328295656322869690f70104371959306c6249c43d8242ab27164426255558e225552ac8c7170dd64cb6492827304b24cb412b558f8dee0962ac6c6f704ad562eaa6856eab130b9c12b495d835a53ec2e2895cab0f011c12955858e06560e9e486d9134d560601f84ad021248a4a6d557fa6fe090aabec67f043d55ee44e88c4aaf31b64399551d80821314121858d2a3955de381828504cd0ec647588f9076155d602f828529f955ce39180f304e50c5618a946082e704240d58172a9f701aca7d55718f8e17d44028969124555be34588ef12e155b61a68390aad31c8413955518c8a19342b85549822a00b2aa3c5c7100954e632586550ad91a8e2d984d6820f1a8ca9c810700e6518caa1c4d90add54f635d8772aa371d5c8bfc0b5059144e60be802c8d47040c8c086a3227245faa78c547121146265de86031cd524be32c93ca8f631c4437287b10e85041e4978106a2071edc9ec492fa3021a8caa1892e936f1b943a1492f8a5a) (ReplayFast.packedGroup 6 0x154b5641e580865d5c3de86430ca216dc74e81e50dca09e43a1820d8d7a1f9a0f2c1e500865d5c7538e85007e12b474a82290f7a1b9413c8eb30dbe17d448f8923134a531475b870d0f8e4f144be836b0e9a3e5c74841e580865d5c753827909de13cc3a28ea082d73d84bab804304f207c40f78e991dba08dc37896ad05d20144b8f8013005e09541ac816b2eda3e047558ea71d0a3acc36b850b2b261644491889d12be2694a6d93c51d121f1c75b83c5033606940d3937c82d73d8476e86f104f20ba412a83591d325c7cbab96ad00aa01442dd802f0026013411b80430c9619449ad9767294a17c4589820d02d63ba47728ed91dd63b7cbaf81e5293d08367958f1f1dda3c9c79b8f330dae568c2c887c7299d05ae02d816b1ffe3f3c78090092ebe06a4403974482d705ac2e390151fc23c4c36b95a303cb4d84a6d416b83ca07b40f7816b045608b454b8a2d14b61154106969e82d705ac789860f1da905ae02d85bb03de39f47828f0f1df63af4baf86ff293e163cab884ad0162249c660816b10f139f63078ecd1da23b1cbaf949f10ef1f1c43b460f8362016c05895811fa63f74baf860f273a0232589c64b0ca217c40178f811d4e3a1473e8e891d023adc25694db0b22042405880630b8e226458988689dbb5e1c13c97571d32010c7d1935b1e323df47ff8edd01023fa42e285011f1600d40d8805d09b53b7613c97571d32010c7d1935b1e323df47c580351ffe06c402e864b0ca2529480a85f11dba221c04684ef0a024e6c7f44edd8b8e06c402e827927a2224444f94ab1fd256a4a6982f3061a0e7476e93a902ed4d6e0f8864b0ca207bc03e937507824d6c7ddc5ed03493df61458f3c9d33010c7be8e992f063eea74cce992f0a3aaa7bec04304f25ab47be827900265e227becf7d1d563a541418e989ef33de47488e9504f63a62babc04304f2195432597572f161b94bc8575785d25d927c7cfa904fa3e3aa6cc6e50f7a5364bab5791ab665d32bc4d4630c961954bb38570a903014ca404fa39f465e24755578f81e65e360258104af175e34746487790ee4f1276ecee905163b7278ccf2b05163c62bc3c0431d193e5e17487749efb5e1cbc54f799efa0a1c1408f789efb3e5c13e8f7caf1b3cf41458f5c9f773eec1458f7caf070a34bc14fa3af1a3e8c13e8f8aaf1b0a141458f78af173eec1428f96af133a5413f8e90af0f0a341408fa2af0b0a241468e90af073aac1438f8aaf03062c0ee42ef8de20bbc12b54b1820215b2021d4b10092010cbbfcec11e9215447a9577d820215c2bb2d7650ef15d5e3de86e50eed1d163de86e50e8952c613c977d2f0252c4bc197652eae1ddc18e874304f252c4139977f1e795d5e0f881f32ead5e0e0f881f30d8a1b1c016578180ea0404a9c577f9e8209fc7ae577d84f25ab617496acaba31bd4ae8557b8dc20dacabd577b91864f22bbcd319279d137627b84dc8fdb169c3f657778e2a1d0abb3c30d00f2518cbb3577584fa023aba7c07500925d3c29086b909a55dce1e0826eaee3574412c83850b714fe617c870927f15dbe3368214aedb3d041428f5caed71c7c27657698da60a1439857678caa192cad4856aaecb1efc7ba576388b220babb0d30309355d7e28785171f9d56a604095a8aebb244c24b575b8a2a1b6414595ccaeb3238448b548183e207b4a4055bb89fa56ea914d229025d26c628089b0ac0706c42e29602aeaf1adcbaac6b900595d4e25b856aade70494b7957518a4e1d1aba7c1f103e612d4024802cae9b1ec42b5574b8e2e1d0aba4cfd91e163f042ca971f203d3c2e7c78fc1055a3c2aba3c3590ef95d162ca949f1e015d0e38393eaae831b943bb86bb0e815b9602896e4ae7f09e43a154cb80ce532ab9ec06109bd55ae0f881ed0c8619440a9956b02a15cee446898f2e731bfc399573580c20a1cb9a573785025cd60dd8090a96307c40f994b0ae671aec3bd573183e210cc21c81ef033a06940e783d2ae5f1e8c397572d8482231cb95c88d01253e067c0805500923a427c0ce9d008e3e02b94c6672dfd52d62e0839d00ba06a4a5a57278e2e09cab92c5e107a95c8e25b85749f9711bc24d4ec99d92154c2a78ec69d933b242aa8fcaae43059c108532d8e460204996571f870e0952b8ec0cb03f55c6e25d84b70bdd1d5641387550cad5c6632e80bb0166195c2168206ae2f063c0ca802cae2b19940f388eeae2717cc2fb85830c5d5c462c186130b6d5b961c796e4ae1f122433d8197043d5c3633186651c755c2e35e86b10fd95c26244818304355c1e33d818504395c1633d8185043d5c0e244819304355c0632686470be15bfe10a82dd916e1a2a16bc2dd082e0b5ab6ec6152db95bf697e930108fa5ad410a877f01ba15d2a88c6772a2215d2a25c5830cee138430994490bde1fcc0ae944aadf719943338cb4adf3120c2488864adef142428390baa53b4a7484b8515254d5bd607684eb0add5bce3ef883127c25bc62c085ff0b355bbe09f8396addb18ec31f9688add71124b4656e9a0d648b4142920cadcf4d241ba56e58dea096a1b9c42106e5151e31b85470b315b8e0a094c8ad5f118cb5756e180f613b2b6fd63f27715b5e05f81048f2b21543ca96d6ad6f204cb5b56dd828216dab6dc91b0c715b66245881cadaf123c42856d58cb64c9ab69c9d11075)))) (q (q (ReplayFast.packedGroup 6 0x5f1e40f8f76af8b21948d957c38cee3df2a52c461294a0e42be0c3f92f015efe3b391d4af7b16040b88ecc8eb3150c3cc8758af775d64b75424984920e5abdcc7f328815ede3c99796af6b531473857b3809e16dabd8c4e10add5ebe4e28fd8af5b4bfc10956099e26582410957ab846a5bcabd4c18504455e9e2aa9262af4b272c7f4566bacd61272bd1d30510595e8641382c508855e7e76382fcaa5b0604a96579d8eca0ae416a579baeae4caaa80c49101ba540207cc17b2ca503d607c80f4af334c0c10957978cfa2142991d3230b6d511630a858328895e2622c978926555e5630d81e0af2709340a18396af2308dc1c85657ad86595abc5d1052d864642bc4c9cb2a5d5e1eb75978591c222c2bc1cd2907ca3862bbbc07d04e55db62ff8e60aed31f9c1ca5767826e052401657658fce0e5abafd303041d5d5e99e849caea711bc759930309395d361cb8f8b0b755d269818214ae8b11b42378c8aae7f1274b9bc913260a5312b9ad717043d265e4cb80792a015cc68fe91f10f4647e2b91c43708520e4ab90c13300595c7e25c9722953b0e4c1ca805104ad2a6654c8a9d0d9d22a64548918ae33150c3ac56f3869e00b2b6ec7d5073156264089588ad6f1c7c40e568fa3a6460413f9192ad1711bc2358ca2ab330134acc5677878a214ab24c46d2c91593699e849eac9311ac6ca563986a2110ab1ac171041d58c626387e50df158b635a86b110395896a528398ac1f110c99f82c50d9d580625c9752abf75d849de55a788c20ddcad355f3804a068298cd3190485574e33e884aab9b1d8c8fc55cb80e609baadad305105d56c605c82c8ab5b0ddc22155a38d02124442955978fc226944b25593829a0822ac6c37705e1562640686ce9e4f1974793558188d64ceaabbd52f022e1f542dd557588de0852ab9c91b093955c62448442aad72384b755559809a5622a8ec4631f9d536e0b894cf8cd6084aa66c99d298b1d8c41754a787e2127aa52c43705e1528648788e28f1f1e3c3c886cea93f118c25054778cee15c20b9c06902e5266e23d899aa8eb1164b1c43058a2a573214bc29706090ed627a83b492bf13ec4af53f980ca4fe2a27c7bf0c95509e3819768a7db07b4b8c53cf889a598a9e2c05f2e6d4eae280973484eb1c8c13a53a989f651d29cec6e32b2d0a6e14d95b0a73713d4a3b537d8de6133a9bcc47b2ced3a563318e94a6eb1b54b9c497d8dc225f226ec06109b94da624596b6a6c3114cb79535b8b065b72914c66b2e41488e3369634a2c71144b185023850657ca80fc4612c99405628b9574a0130204ab941eb80be572a086c1eb0219225e116889690e708b4439434b845a0d2a802c1ab289d3ffe22a971c9e2719b47894f0188ee3c027f4c45903f53f8637295fa93671c544d945958a1a527a01fc03f0b293f7603896009fb3115cb454fd388ca583a7e7c65d2c59251602989449f830a9cad64fa980fe574a4bcc06b12f13e5e24194cc9f1f117c10242238cfe088a351c6f30d453e2e02a958c9f0314b49114f7d81024e6a7bcc055284d3cde23e930125fa3cda7acc4832e093cde3368f1304261fcc0ae85f09e6715ec3464f2b89364cf4b8e4f278942081c059936a9e3f272478cc91b27753c4e23e883a9e1f1164456930526565924a974f0b82423c1622c932a9e0319a4b124efb8ce6122c4274eed8892125a775c66d26024bf410983a51075088e24680fb04453ba6332868a9dcb035cb574edf8cfa124407888532d1e0e7a76ec86726c93b660b292f49dab198c3454ed1832e5562766d3ab04253b1e97e883d107218d41d389049d7b118c1024eb7816200e49144eb38cd6059c1094eab81e20412753c67f1d4303c49864e9d8d163a669d2883a9d2b17ec99a4e918d0212444274e89a7661a32742c18309120f42211c79327810e7e248916285f711ac15c849708460e7c17d4e81808e0aa4b5643b5806e1b5c4e087010dae50ac01b898b13124d749e884c50bfe5cf21d9c3b508360eca485c419121539f601a86d913812c4e02f9576952f4d749bf951c8d47014c35145278a4e488a52dc071021e07140d04a2d8dda5282491c07f29da248a4d1c04f01b525f61b5824292bf01b4a3a4927854e0e52491c5e32e61247e9f68266913b0e8413448779e923d642798f4e900f010437193ce83cb0a6c0f247b19182227c0bb474d834e4de2328c8130bed0bbe9b4882e83cb0134177416b9ec207940b5464b8952217a0f2c6510c961d3438a81e50efe19542b5474d8f7a1b94b9f46518f7a1b9413c94c483cb09e43d8865103ca1b94bab82791f523e3c802902304fa0a04b5682e90c1e3f04785802f04aa3f64b8f83590a1a407c43b97488ca309e437287bd2e9507963de86e504f25d2c02181e51d123a54bab8ea70f7a1b9413c864b086610e432894c50be20f6c75b83ab0b8e384a0f2c0431d2a09e40f2874d1ef20144b56474daeae1ef4372827903e2192c32881ef298a071c403874d2ad6004c0ce97770bd91d361ce804304f21b94a628eb70e1a0ab47488ea703e207b4029874d02a60544759858d06b21b843e387e1134626ac40294a70b863a82403c64b0ca207bc9b8819f00fe17b20f2c0432eae3a9c13c842b0c8610e43288e8503ca183c748874d07323acc2dc859306d637923a6c2790caa192cada974c8c1f) (q (ReplayFast.packedGroup 6 0x5312750c67f09063a82b2dd65b2fc963a69a1882eb1cf0d0cc6058e5b1b637bac70d43b2c16080290cc2392431496e6f78d291b7a3864730825f0ec61f7c92d588db11a34a2b51c4852d45508ea1198e0b1c71bd43f458e18f9a1fa4358937aa8471df4a11935b8cba4d6ac4cc44d3131637e367801b04b5576e3b18e3c9b9700941a995da99ff372c67f8cf107be343288ac0d9222704f41005033a0660a34889510fa21e44541459032b1bb15a4298404380860bc2c6dc2391af11f4e3e98356ac3b1144b0e58d984de572c03e81d8b1af079c0f48bd0b1ab4c5478057e9a65226fab9ac67f2fd15a8e1ff96a2ae0319ecb9a5477ae0251dac69c3eb1c7d63463ef8e609887047c62158cf9a4e08e46bb5817824244da166c44f059a0d941ad9816837b11dc3368165037a084ac66c2b911d9626ec4d8dee86e3111c1b858cb8cee3cdac64c7090e1a20e2c63c4eb01056316226882eb1871974a0a57f581ea5fd401653dd8e3e4f72c60c2b9089e23aac5fd30510564d5c475835f05a962f615c845726ae23ac1ad979cb1770cb4c5cc779316f47e4c5ac7630eda35dac59c3ed2c9a458ac58d88b117162be036939ab15b1bc43b9562f891619f4a94879910a5588e2399622aa5319f436795890f36214a1aac35507a5503e1a1836e907f18eca94417588ee05d43fd8169281d05e63ef81252c5d05d6334883e800f05e40038174b157138429c4c43824a310ac54c4532989629ec4489cb2cf94c4e22c9312b14b0fb4a859162a627273c4eb988b2625625621083413129628e358879eb14305a4093430386062442c4fc46b08e2386ac4ec81329e5626e71f83ed17715f3624597ccaa031c543674301aa020c02b8ed68d2f0a5c72c1dd83b1b2a11dc6df5899acc24eeac4bc46f30b1622e22c988ab12b0f4c12e82fc824f11dc3fd940f1e01046e08d812710f1624e3bf87f3106d605e4869816b1231bac12c4303a6025dba17fc303083a0bfac47c2130b8e20ea889c287222551be33b946eb11b37bc1f78bb8b11722b4982932b06ce54bab64c12b2d916226228812b2655536e23a94dab10f5b2cb2a8852b10b0a2c93d558f80aa563a45dc8f51175372ec428dcb07d637f2c42c3e107ca375ac1bc459306e3fa2c13d8272351620e026804b0721620670c8e750ff639a2c24d849122161fe22482d4924f249c1cc587d88920b62c3dc01302a561e69e1985eb0ef19b423e82129dd711f4775576f88fa5dbac39c46330e561d6c2f8047072161ce09f93772d5d61c699e8262b0df1de48fc507f850641fac36c46b092d61ae37586e7072d61a627097df8cee5f7ac33c6c30d762072c32c2c72d61618e2a19414b0c319e4429565bacb60eb2c2fc39130aa095a41fc7fb107d58e63bf96b48327064c0c6802ca09b2094b1c504ba0b2413413f904ab0bb433486b902b050a433486b902b2196434c86c80350db2090c28a937f1316509ac2dc51523b55eeebdd985988921272c2bc8bb114e06fa9bbd85526ee0e42b04c66d08fa4c0497e9608b0ab0e4437a8394b0a71fcc2fb585189120f4ac27c07f034150b622b82d9106350b44185571869a55c2c26d3012451612e1c98443046e0adc16a41bd9176229c0de5849a5fa3c4abcfd78505b11dc623d88e52f3d09260a1824884c711c424e426184c609843b85831890a60c2c23c2b905a56116994952eb08711ec3c28300b08356a42b7583f8e3e2062c1ec8132b7160ee239847b1c3560e633f931cb06f22d4c0b507988f211ec66950718ca602ec2a195dca0c741c4831828920f160d6c0c956907a95e2ec0091a92f160a14827583388b6215c255583190ae5edac17d801209e464414291a8b05b05740df58098e226022766c5810cd63b32452c8a503855fd60c09160972b2e54bfa8d0cb057112cc14c1212655609e13f9190af935f2471f57f5afea3862c12c71d0f3d608e33e8851109e1e64ac4582198a21e14601571989c615ba3b7c76f2e321b3ac0fc25f233d60763ce8316af5b11f433697ad2d69606e8cf83a3236560661a683d0afab1164bea5817939220c2c0ac21f00ee4c32c09c461029203641005811937a603e97e8f00b01b1f9c1c9580ba7b21d0cc04c71310a55f6627086770ad540de3f38398a06b5f6483f46e58dca1b9cb125033a06640d41449036b00f273c78058058cd611f478081712f59600ec018287050245e2c01d04d04f6412ac00d80105060a0482c5801a32e0a3482645b18fce1b3c2d89336afff477c8f087a323b95ff6389881d0d6a1d0abfdc37d08855fd61f48bb89d0b060cbfa8e84aff3490483f828724215fde1449178afeb0f54390827300f2086a880c07900fa4402bf9c07103415fc638c947910315fbe3f9883e909b5954b65884cafdb01cc49252ffa5fe4de2bf5c4ef0e6555ceab989c8af6b244c98297b48583123416053358bfe4cd2bf4c15d043d564e32e9592afcf19dc24588132f955f6eb2a97daafcb19b49de57e38aa620babf0c07d2a215f7ea8a85eeafbb5b2c9b1826f00fa17cabedd3632d8615babecd06f04fe42eabebc46b07ce126abead32b2a5e5b7608b96dc876705a43fd83b2972b2e541f883e719fd2e565ca83e516d55f4e43391b2932f1a042488996afa30d3c0878390af9f113441657cd9026214abe5c79310a55f265dc83f11a51) (ReplayFast.packedGroup 6 0x617491283bf1b961b0c3e894ef1ec23e8c79e972d1d19557e2b185d90c49179ea77871f0bce557ac80c40f31fe469cc5e96feb1ef0114b9080acadff32ccb7f8c6a86ab122c1fc8354ae93122c1aac80d06a951be1df844d2e911f463c9867d10861f44a37858b07f205f4c0c583b8286015aba4d83b0939494e92994d2ae3f11b445d55ad8aee5a3a8f0c4a5108617848265107a20e478486a918323ba4654058827f27f122de45b8212a75b477c8e8855321a9494ebf38f7c85bb199c16e8212a47b127c333846f2e91489683398f6a4170dfcad644a590460d34252520990222034c0c81c92e3d4816aab802ca2734eb4bb45083a4b641de24f8919129e3b54665506983b60e140f04251845e0d341fc958907a2094489c4ec99d923d82832d1a5234215448675063a0d241dc832827f0516418a83bd069051a0a0c8315065a0ca0a149025069a0d241dc13d828720c541de91e827d210541a690a920b050241a2833d22520ce09fc1459076a0cf419c1429208a44b4894859827d24a563fe5b6860d1a315c7e1cb86f32e3d63f63e698fb8de61f9ab12c461009e014cb1258f9b1ee43525d8cdcb176a17ec5d858f7a3ba47448f0919523be415c369805f06095e8e331868b2f4625c2c7ac7930cfa5f9c24584ed1022214a1dfc3bf1c7163ce27686bd0b15546e1a7951aae3f1b3c3f3822f072d179e2f394eead6f18243068e4aaa3704cc08a4fcfabbe0e62361d8cf08de62ea1c3d35d294502e62318fcf01710d469c083870b7502e605c846303da215c3c9867d0f421a0c361971f0f8215c42b7863f0a861514195833706764c9c9b182c928d2103cc0683512ece0164b7a84e52a364134437884323a246e48ca91a723ba479428389cca09b214c82696b6b1e3118c0f696f3a67e5bcc221435188c619f4104937701a610bc1a7835110a600b438f96f5103963be0f181d90bc61892c76c94f0d1963ae994849eb1cb1af435887e6aa371394275951ab01b08bc11a980c8d870cdc36158d78faa59ae226966ab19f2d8c3048cc4b17b62f4b9455f3a4b6127c9dd95f2b19b332c2fd8cc4b17b496c23c84751b1d1b0e05c88570f2619f4361842f01da03a4b00846301fe0cecb578201081e5d9c117980d8d961ae4c065037845e1b2c35c9036b177372cc1d985916f56236c2c8c7ca71b4c04488938cb07724444899301260a5c7433382148d8702e423181ed0f2619f4411933f10a6118c07980ed01d258043619767293e080431e863f01a651bc2b5802d29da555ac10c66708de5f9634688b704291b0e23181ed0d8656c482657699c62181c71353ad893e24444899301260a4eb4b8ed3b918f95bfe1f28ca4acb72e943048e30abe731741f28c80aa57199c108546fafb25adc2b554238cc6332a1dfc5fb1c610c1e67c8d0b18c219ac23a96fe8173118c7e787930cfa122c0f6846310460d3422180b9060e15c431f8543077e0bac10343bf86560b22183c54528dd02e63c9867d0916214ca959423101a118c41181ed267e0d3422180b9060e5804af98137005a01dc03d807925de15ac1e895b10c7e0efc4dd55f3869a118c0f68e6707ee57cc1df8200abe70b243599474aaeb1e4c33e806f2c0200b2a95c34d08c604fc1fc8e66aa37372c73a547584ae40daa37c7930cfa15c2a11c14908c6034c10053ad8cce55d292dc66708de5bfa73acbb50c022eb2733c3950f9a385ec2a97689b97180c3048e5a99a74ee46ad4ccf8cc61732611c6031c712dde00e95f291f3115c66c48ed8cba3f4a471c92129b52376078970691773ffc99e9858909b5a3446e937888bb122475343b988e211bc66943af81e2501a0fbc0cb0ece5c720decdef317606f49b2867d090a213c73881f7109a0ebc22f84ab06661de42068f8f2846496a1d7c333037a4d946de98bb037a19f49d6877f03ee3a84c6b8d2919a211e46bc8453075d07de0de93650cfa4eb43cc8485109e208c0fb81ed08be411c25583330772372c221951b0592080410380152a5507de19981f686c311e475941f7b17606f49b28ea131ae39c4694845d088a33446bc8dbd18a6639415c84792f3a1d9447188e12d3e220c4e293cd06c2032c0fb445d837a4d9475093bf208e334422e84791b79117662998ed177106f66f78e75066622ec0de845f31763a8419398e11a52117411c8c791a7219b4c7548bb837a62ec22f8333319e638422ed8b50ef248d20decdef1cea62ec750845d06660c9cc1d98d71a5206f46118bf71806608422798cc837b0c9c6de98bb1d4211741998327037a34a4c6b8d790f0a1144c1d83af857223b470c41bdb076635c7398c511a4e333c6bb8dbb1c2e114433682b907c20d0c0de98c1120a2edc45c88f91156536c10983af3112399c0ae87f328de397a22ecdef1d42635cc5d8b7728ea411c22e83271ce2314cb2d8d7931ca22ec6de565b9a5631a466d8ce708fa19b4c5e89cf26f151d65bb98bb31192dde5bb83fb23652dde73a8c531ce20c9c19998bb2cb62dac5bb94751701596ec5d8ea106660c9c738965b0cda114408f932b115622d497e89c926f24d1469c565b98d231e46459475847222ee15c9474837b0d0c08f88bb2cb609f40de48bb8686114408f97e511760db2b2dc47d02ca596aa0cd3d90e225062c76d16311564c047598e68b1d7114c9a1d3792686))) (q (ReplayFast.packedGroup 6 0x198c6448cad1cea11b49e74fbb92e225ec456891b093e3a366398fff179539d63b68c7693470d3424583d08bcf214c36089a28b470d3c888437b88f2338a182c79301e63b0407680f101ba044442b867d060a1f042d1856b0c9a18fc32a87bf066e03fc08085e71d1a051c0ed931f0b6e16e43f2838306f6134c838801710863eea2f3c7932fce420c73a85e6a1070fe498f45a38f820c143c980f31d8203b407880dd022202e442b98f5066e040433e8e8d028e076c98f815d29da0d44429842f084a11a41cc87d52106168a89cc6b90d8e1dea86ac34f2b39282635897328fa3036c0a797b28b4759ac6594305860a1f042d0c1010a710c1608084e1022202e442b87c10a76131c26487bf0f2603cc07480ed01e21e8419b80ff04ae158c76080dd0cfa58044118359060a179cc2e85a30b420e5c1ee87d107f2076c0d2815d069e420c1cc8cb318fa111424f8913260a28240658bc294135f8cb4747d1881e0d3424587d110a516862d685a129dd1f461ee83c50fa2282491e90cf984627c2504cc7d01962822841d52b11724c0445689111eba41de226906988de12721a8c38506a1419e99185b89e7b5f9c1fc862c9d8301e47604e759cea180c3068e4e99a7609c8bd4b0b9f1616dc1c785b48fa3594c01645c988c2583a1bfc5fb2871044619d87930b923b7c33e81110ae21514326856f2c02215c92987bf0f820cdc3e8810300ea63d41bf85f92ed22c2cc7b8cd320ce027c0ee8f3d005a53b4be8842510a5419e05698cf008e11bcc6b839699a7103c0e5809f24090dfe03a868306fe334a7d1d7a724dd334e669809f1e7a441c31285e103a6214c217842530e93cf603a822f04ae63dc01686b1069e56742764cd38c5e4eb21bfc40f03ae027c883837f06ee334a3e8c7930cfa04442b8854506560cdc3e085c90ade494c76f80b910ae1a0c79e8f41020a02fc06d804d028663bc1ee8fa30fa25da27d1cbcd1f46199c345903792e222b47ae4fa398c256b46544bcd889a3d9424f94392d1e244c5e688ad03f53d9622694392dfe2f0c62d8c5d08da3caa7aecd611ffe30ca585cb0b0c0e2c727a0c48b31ea0fe403f98189e7b1e4c2b792531dbe19f42b885450d0618bc08280db0026013402598f5081e514c831943516d9334e0e594e7206e55224d1c02d085e04523e8c44d093e244c456930503f65c74333846f276e15dc61e45c986761e4c088856f09c2139426c867d0ae214f405c88571346029c66993a310a6568c760842f084a11a424587c1066e1f442fc85c91eba32cc47cc6670d1625bc98090688b9310642268cb30cce0b74345896f2602254c48485c908ae356a2e4c5c920ed1f4629d95df11f20efc226849d12224c04c6692f502ba3cf41ee87d103bd3cf61df844d1f46127247cd0671e82113447c4cd39346029c3c981110ade1384272971909b219f42b885450a861954b0080b910ae1fcc42187c106560cdc76082c91e7a17e48f084451eca4c347ae8cb30cce1a2c4b789712602254c9828cd320ef1734a6d85811bf141a670094db1c713d76a1c96ff1eb93d962fc83f930726064128906303920e5c3ea97a31a1650e46334f3d8592139476087f3014e138433e96010a76577c79e881d2c5a41343e684d7088a050c1cb83dd1eca013c7554f659eca0efc24f8fa392224c04c6692f508de3e8c6b98f2b18993e8e0b885fb1c193d968338f5d1966338c6858d0919f2199c23c97bc9ebb50e483b4f4198d650e46884f3d87f2606479e817d2eaa135a4d1c793022215bc270868301721efc3e08337176219f42b885450ade51a44d181030a4246e48ef855521a9268e29d89a302093cf600c84cb2b111b0e025972082230cec088465f915a3ffa2f4d2b12596140c85241118f2603cc0768ec10d86040407f83370f821efc07480f101ba1a0c05c865f0cfa580442b87a1022215ac977864d0caa56c42f485f90c5e1894bf398bd2dfe3cf42fb81cf235646942a990ce9e7b62f4b7f882306b2210c407880b19661134af9891312324c144a7868f1e7a5f8cc2e4bcd8aee2f3279ec22f24161b3cbc591a3235246448d686d112bd3b0633e96572ad2122c42945e98bce44e41ee980131fe078c0a18133150600b22f3d1dd20ae63e41429194822303743c9867d10461e841ac868324a663d418285e729de557c429842f084a3a3408885e920d20784c2e83dd22724892088c4ed31e61af43588017022251d2746c40f2f1664023e8c6a307251b0e08080ff066e1f043df80f301e2037442b87930cfa1e841ac86c325de14d429c95df0bf23b04429846909165ca4b2b96ff30ba1f4430d8e8c9d8317e407680f301e2037433e87932c02215c3d08359108655a4c2e87d10c363b0479e98bd19653cf61fc92089d8317e492d908307ba4824b7f47d18bf21a0c31497e7081e62f4b7f8c7d22f60b448d546c3820203fc19b87c10f7e03cc07880dd0d0602e432f88570f2619f441185632b52138418294ef0d861f444298469091651bcb9496ff1d1b420c65946c389c2040407f83370f821efc07880dd10ae1e4c33e87a106b21a0ca34853b0d86577c429985d08d24894c5d83be860b3d847b28f531eba3d047468ec10da6017c14283048d8713842b184ef020203fc19b87c10f7e03c406e86830172197c42b879310461e841ac853b2bbe) (q (ReplayFast.packedGroup 6 0x140c0494f35a7523e7a783c2a9055609e47838719202e3ae479c8ff30a0624a40d7972b11a53c1e1549045055610ec21a83d104f2208c3928f0707423a2c7968f3510353bbe0dd81b51e5216a47774f359e46140c35886fb104a192432785c10bde137c495893126ba263ca838f350fce169c2c68f210dae528a783c6fb05560aa413c86490c9e541446888d30736223449899170b8217bc7838feb1e463a8ca2681af1dfa000c277850f324e3f22783c2a904f2137c27799290a063cb4c85944d2b9e16a4783592989de0aa413c8ead1d1613d4a268e9f1d0e649e2d495ceae5f1b4cb9759259d723fcc27b8fe2b2473a5c7ce84f71f3564867cc8f1d1f6a26047e3591fb23e3aa47f384f71fa1647ec8f8e9f0a023f22c8fc4f30a1a3a8a6e4cf15200a40a24d4d90d13523c6c7ce8ef71f5a0e942e583671b9126a61d1991f1e6a3bbc79186d506ce1f1c4d49498b23f24a44688969323e172c7f890051df9647e1d1944d1b9220143ec8f10b23b3d6c2888f54a7f302c49fc49458dee2512c8dd91b09f6141c7e4591b9fca13d47e6591989f63fd2c8bc8231035645640c8faeb2271c7c2f58820b2231a5c40f590f904e209411784b50dee1b3ac86c7010e063e72c85cfeb1faa13dc75659098de64c2a177c57b0ec60bbac83c45f0401247e381891ea2f3412c145828522f15e36022978cb20b1e144bf590388de199c9db590188ae1d9417757e58cce5f92c7cc913123263de4569305129e056e0ad952e918719d4241821e8b7f01c402285be8fc3230cade46a98d521f82bfcd7f9050209ec8374a7594ee29e41ef8a74b1db0aacc765775806a5dd2c77c2e71f1563b61739598a7ef1c3c9fb57ed873a5fb2c6bc36b227546468bd919104fa413ab68c4710cd25b4413151e1a3c259fac5ec425084e53b47be83d0b17719642da58a1b14241ac842827b20f56286c50828705024832c50d21704fa48fa74cc6651d3161ee93f923504f64972c32c01f30f55c062419700b0bb059423a82dca6171964308930aab1b118421b958cb09b3c144908212b0770d0cc5043038606127ab21c34d07f2590ac13c44d0eca5984c2c5683acfa1f7cb4157bd80f25c9a887c47d042d40ce819910eaf6711ec2de4e7d851639f29d5c035275558d623a96348493100c12440f9826a03e24bec03d12f903de07b9864996f00d48c048e9850a32da17dc8e905f557e614295f8919701b44654ec788ee3b1ab7ec66d2df95aee03f96baaf4f11dc6c7559d88965672bd1c66519ad338e238847b19c54e9e33293a70d155e2e2f194528bcf1a0c19e85e6aeab11c4236846b1b355cce35b86c50ef55c8684785072165595e5bd86031ae558c62b8854501b5589622a81faac1f0934c1d55b5889a56d2af9c71f104156c600e801301b556b663e8fff17a95676a8581fa9e8304cc7a055938cca199c3318cccaae31bcc26b555f8b4e0e52aa4c9cb277154ae2378eb2a8eb19243298570a8e319dc2f7546f869a0692a29c07f09d950d645b868ca75b1c8c3675323910a13423b7c6cf058a1dba929c82f260a11c4bae4fbb9eca3eea91ec665276d489622593b69f77423c7dd90b2a4171ac427652098c9a18fc2dc520588aa4caa8f0d8ed13a93a6674c868ca22310bc9865107885e10941c950d38aaa434a86ac47112fd433e32486530ad50d3e33b96008277005c1a7813b30bd168e23195928b0b16142d1508383de55c2838c4bb0d921afc40c85eca0cf5d9c250504d889607ea7b2cf65253e13dc95e4fbb89ea426a7b2c5030a1e4a1a131c44d04c53d062c390d49e7b062cc0c4f2b8b12385a76fd381099e21bc3798396953b1bb4a38877a841b083454e4e9d8dce1bac1c94bcd8cca3a225cfc4cd09a12dfe029839696171fec71c494392862e743018e2a928718242fd8b9e91f3250c48c488580aa58923e8c4551e55195673785fb1cc9179e05c88608b7b199474e45b18746340a266c4630292013c100438d82a6617a1aad56d034902e619d80b8860b11347e5425182ba0b72108c47905b9053e1178231056904463338885042102e608880b910ae1e4c33e86832c0209442b8856f0c9a15143df87c106560cdcad483050bf2053c76f8355028e18547a0838d00ea547c0e6809f0bce13b21c6d5a9020a02fc06d8017002601340d281d907ba2f3447c8fba86ab1e4c33e85710a8a15bc31697e72dea17842078853085e1094183810529d261d2183d88301b5053e3c9867d0ae215142a1863f0c9a15bcb0097190a4a147408280db0032053c02685bd2c621f8c3674305866e0cac3c9867d0ae2151431f864d0ade0c143e8810500ea419c0a3814f01590c1633e85710c7e193458585430a8a0b242b795a90caa208cb8c84e509c258c41d783050a42419c2da87d50fc60e241c685b1014e040c883941d13464134234966b219d0c1629d81050992036a128c1110172215c3c980dd01e203cc07680e91d820c143e0833701fe04045bf90710c2a051c2fc8f3d03b260bc84182511eca0c1a128c1470cfa1e4cb00834d091663d41aa83d302fa4bbc01682512a52133402b5083948a496c53c4f3d8bf21a0c1ee8f3d317a3eea838c5f90d0618b4bf3840f317a5e2c7b28c6096ff17e4310861316fe3eecc008c6a96ff199cb94925b08f21a2c6d08b7f309a25ba7ddcfbb0d16) (ReplayFast.packedGroup 6 0x2606c8786fb055209e419887bf1ef25b9475783591d0e5cbc0dc95eb1319251675c827910463ad436a87c71c3a2b84710872f064a262c6cc878710112276154842d0876251428e8e872b9e169c75a892706ce3de41988dcc897b643c44e84bd1fda0ba450444bd913a3d1425e86f7096a209c32984410c92190411793dd130226a419d8e8a93533e9c8fb900300be145c4e649818c921bdc11784b50c82209c329844127ba10b421d89450a3a573c2d389271ef20ba47d3898123ed227613c8f45097a1bdc25a88270ca611042168649086a190421d822f13524f741e9889d128a1474ae785a7124e3de4198832d1be6390c1ef8e1c913b643c32486f7045e12d432088270ca611049ee86d30df63b1444e8f429d8b643c37d900d0a2e06ec2ef972b131d26a636982791e8a12f4c8786fb00063e7402f889d1fe626a44c4898f262e2234a82839d1d8a3f9c28b8eef8376024a762c8230bca206a4d4d90f0df61b4c44e8ff30e325cbc7f7489d93224ffa25ed90f097a1e8474589a91f3a3fb402f86d30f463fbc38c8ff3137213bc28b95cf113a16a42d38efd0ae63fc24d4d90f0dee12d4413865308821924320822f27ba1c6c4d490250f4647da4d4d90f0e3612f44cf90191f561b4c02f89b909de145cae7889d128a169c78685732041267e3d187a71ff1260678485732039234e28b93c491a300c404744df8bd601a638f881680070aa413c8825086a208c21d83d10556000c74d8f991f7a3c7402f870311a23f1c46989811f6601a44c784df111a3ed4783871f036220842f08fb880d32094411953f0f423a2c4cf80691f7d137e381805f1312263c98b93d1111a526426f81691e0d2606c8787191f86192411784b50c82209c32984410dee4f747da82a91d360aac7de8279104a26a47e28981048e638a4d4c6d512be3eda4c0cf790c9208bc25a8641104e194c22086f727ba3ed4216843b2dca3be401996031f72169c73348d38a1e140c7d98fb50e3e643a468c2a900063a6c7cc805f1e3a0aac7de8279085a10eca3288d3262e22344c488d1130213bc28b850f0a063ee47d98fb5128a3de4aaf95ce93034dd47e296e51df200ccae448d18556000c7de8f9904f23c74a32931713121c0c1548e9b05d223447df851528d9234615580031f7a3e6413c8f1d28ca4c5c4c4870305523a6c17482e71f7e3b142aa88d10a063ed44c0972f1f8523463698f991e3a519498b89890fe61c0cc908731130201a63d18fc280070aac13c800300d223447d28f2d00be4ffc0d788d3111a26a47ea8037012214247fb49a984f20aac7d293ff11a622340d789a91ef20d644d74ecf8b4e1f9a4d4c2ab1f4a017c13c82e71d9e00c404548d1800610ec21a83d111a226a47458eef1e363e9c1d287a31c393bbe4d486ff00d209e49ff931713125cbc7458f62935301a413c87a1066226a439a84ef0a2a143c7cf8fcd2b9e3de41ac89af035e3bba4d4c989131a263c98b8903111a4ffc78d805d074a06bc1f98f0706b23de47cd48d1800601a421d843507a209e44d4833111a23eac3dc8fb091a33c8c37f805f27fe273498b84ef0a2a145c28785031312227439786d111a20d644d781af1e4923464138825045e23447bc98df0e363f6a4d4cf231d163ce43698f2f13523e9a79cc6ff0e5e262498b8f390a2a4ffc8098faa9e733ce402f89b89e733c6c1d28e1c9e471bfc3d08e8b1e463e9c78d8fab0da61ea402e81af20261ccc4c4898f27a222344bc8f071e71404e28785031e7326047ce4f238f423a2c37f805f012a4c5c4c489a91e623cbc2ef87a90a1e140c4c08f229d17209cc5649a980be0254469888d035e024c0d789af06b2017c04a88d3111a3c1c27785150a2e140c44e88d113023f6cae789450b4e3c34802902093031c6cc878fcc91a31fcc324864f0bee3f24ae7858d0b52169c4d4489d9fce3f44803871b321d01a615582a904f23ab474b8e8b0e0622740348dc91d621c6c75189810b9664a427f8ea880d309e4a329317131223444b4806907461c0c15489cd0e5e13bc35286d70daa201474f8eb50b8e573c2d38ea89b93209c3d087a3315a3aba44ec2790552643c74f95210a0e3a92001c2ab087610d41e882a904f220944118003113a60fc75c489d896e209c3298825088219243208823045e22747d28f1b1f5e01740d7871f27ba643c41086f51f3617847d68f071f4252dc444489d80be227438f90171e7224a40d788d3111a3c1c7f1809309de145cae7900d0b52169c6e44f078a1e576244ec05f096e209c4128823045e643c36786d10dea3c1c809889d10421784c85489d913a3ce2c85c8250c92208c32788190be1404e783882510463cb480b8fd5202606bc4108037012217844449001296f4d742ca4f07904a208c78390171faa208428685e120013c1e41288230a2e143c7f18fd10bc22082001c2ab087610d41e882a904f220944118f07321e000cc9299233216647c410990d0b8252dc281850f1f9152de15499291d45000e82288251046000c40c8eb88007645400194b6b22b209441188191e71000e1d081af000625dc4948fea8007209441188d111a60e6c44680030122170401b88211fc552de412882332293c1e1549045055610ec21a83d104f2208c37d8f071f4a3a5c78d8f9d1f5e140cc8b888727a252dc26f5917835e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cecbb1400380061bc43078f630de2643c01f86f12bbe4e0422086530c921ce439287eb135252c429c47eb8c9219043f549a9904614ac42e8eba8e4b1bc49c084410e4a14ac747472580061bc47c583350e721d6c32986490c821c9470f89a88e4b1bc439c990f0e4a1c6486747258de21ce4c8786f7096a2094117878f0e491ce6378800331de4e0422085210aa639fa220c75b0de2643c0018f8b0c9219040428ed708824e0419a87390a721c6c4d4d9110f85110676b808500061bc4ac78359321e4e04aef8ee708821e944d485390e363bda4d4c7110e261c5c81290071f863eac0dd89ae88833b5c37895df1dce000c9c08ec5321e1bdc25a822f088200fe01f8dc88883021441386530882192432085390df64f744d490169d8b3b143938ed7010a1bc4c8784e30a713b9e37886f700aa000c320864f2ee13b5e378800310463b1477398ef2bbe187442e85531dad3b9e3788ee70dee12d4412822f0f1d3bde3d487a520213b9e3788ec50a3a433a762d3810de33b143788f629da70c34a3a4ec59e96153c7aa4ec38a4a53a23bdc1032ce517d62fa934d278d0c4e3cf83130ad91bc641386f10ef53a2e03394fe9c3f0c542b64dc98e22433a543ca871a591dee174877a950f1ce454386ce9a033d0c1418f4496e30184a7f4adda7a2137638084dc939b018401981b5012126a67d287f3086a10ec7de83d305020e8c680498d904e208c187982493030144ae04945a7a21372493d3e71d4a140c7f245758c92194c2ba48d39fd63f542788ff6913b3f9cc8c900084d72354135411b82361aba01fc22f0dd600fa435d4d32e4a3df2410c05d035e3c1a390c76d16e11bee4138825096e4eb2001c295000516562f2882510461c8440b438f904a208c1c744e9904a208cc1f44df9d4a1444754438f8e3e178440b432d8dae143ca514003854e000a0b0c16110d9092e4128823102e20642e0839d00d1000e00182ab1ebd01a6a3e93f6807f209c41284b72a01000e7a2800305520cb401f8e971d3e01a40328e8305523a94154855101fe39fa034c2a904963a8c3818279104a208c0348989262e0254a828eb9073a644a034c2a904963a8c03f86d70e0609e48118ea90bc601a475c89b90e5e13bc6e4953b1d6101a6412882300d1092e13c98ae807f0cb413c803f00c24e6c281870104960e3c39a424b8a060184a8b403f865a3d140018279045e00fc7cd805f04964ffc98b898909be14547e644df8e0627341c7c5df0f423a2c7eb424b9f9220944118fe309d217ac38f94ed0da22084277839d04d100fe13c86d70a1e00fc9ae898b0e6a57d43d08e8b1f4e1ea47cf403f84f2000c7a2838f0b2a143c36b803f111a263cafa84de807f09e40018f45071e1654287824b10d61bec7d6803f1ded1bee28786d7104a208c02f82691e0e0e740da889d1dfa1794af9424b8dae00dc28794a30b1a09e40018f45071e16541178051021e137c02f88d304d23c1c1ce81a702ae092c7a888270ca611043248641096e613c9ee85e32019137e41288231f3a137c7d745958a1e1b5c21a843b0fe61bfc1e98733131626249ae931727fe3e747d6807f0b2a00fc7d08ef70bc61bd608781c903410e3e28786d704f2209437a86fb0dfe1ccc4c58989131e4d7498b888d29464ffc2c687ef071e3bdc0da80928df71bd428786d7104e194c41284410c9219041178927096e1b3c9ee86fb0e66262c4c7935d111a528c435858d071e1fba493c50f0dae20947ce95f513164d74a51858d0fcd21ae7d78f1500be06d478344e9904e194c22086490c823f8c7e484bd896e4f72196cf45097a0cb4274892700062514087850304f221ac4c6803113521b4c36a900b203a26049e249a98062140cafa89c1131e069c0dd888d1196575403b8ee6924f25142d98926931b2634c8786d30daa3b4c80e82e71411263613c8f45097a0cb4274894510d6140ca0b486b80c2643c7d0886b00623b0c17396e51f5a1b544c3898927a252ac7d787191e6a3eaa435cfa1037621ac4e082e90daa5b947d649458a06018413c89451f423bdc01994fd10d626064468e8b131e575a4a2c89d0a06018426c990f0e4e0aa413c85392926140c019898d1e063bfca5e948f1e123c54369871912be3c32493c6f7104a1f9a44ec1bb036a3c0a435cfa11f4e06ec36989c089d312f4196850300c21bdc13c882509d221ac7678fac90d7643c37d886b2a0d13a619684bd321e1bdc7a2882509d21c64767990f0df609e4216843b113a249c7bc82e7130226344d481b5128a56ec75f49a98a0652e24c6c03100663afa4c0d0212bc63c324a2c503128a3ff244ec6f700aa16a426b44e9897a0cb4281990f0df63d1413c84e9113a40a44a2d5652a0d227637b88251d9d13a6281827929a10cb625e86f705523d1400188251d2e13a4767806d321e0aa413c842d08763ad436a889d2b9e16342d48e87124e0d9c7bc8331065a2514a718eb8928b208c3f987190bca3ac46e48dd91bea5b446f3489d80da13bc4dc8ea51d72257c38c8eb089d30aa4c8782791d5213fca478eb90e323ac46e49566897b643c37d86f7096a0aa47a28279104e194c2208649086a1904411843b045e12f474b8ea304524f7438d83d31d723ac41d18dc91d762274754894513023a2c70f8add1d5e1b4c3a7972f131620243fa84e91c21) (ReplayFast.packedGroup 6 0x4a1c537426b84d624ca506d6f72539172e25b868b12de4c0497e8a0d167e172c2bd92ba941b4e9cb5a8a528b972cfc5808a6f16624bd42bd85cb25b1056e0ad8a0c94a711c452941f788aa07da521c15b148502ae25b84b5015503ee25b84b90cfe03ec2b653898ec64752055c5330d7e1adc25b84b50a6202ac3a1534d896e12d429a532f81de501a958c44d27694a46a9593031f9527be0b889eea513112cc815287889a50e250bc15b142d2296c14812111494a164a08974a3231974a6e508fa766126a838c0b92f6d40a632f89708ca319e425b84bb0316194251fc15b147d288e0ad8a22a0470fd42554f03896e12e433e8f02a04328043018b2ca03b1fa4a8e87e68b376224b28859aa03321748fc50178cf217da7e4c45b1f91404e2489704a02353143b189c51282157a803c4f720b1400622d840106725b14217833330bd3ff622696669fb7114c99d967c9fab029c0f14fcda67a4caa7e4c34d07ea0e527e3c34d07ea11fc1e84f65a6b21a3a584c57b161128c623d93a693bf277c518816714193ce6830827d233d3cd6c0191909e2b25c4982967c9dff4e943434925924a1afc35b8f350e813bde0f6865b1dfd2a963b18b3c944f1d8c3b68aa4924b0acc25b84b50a622c3a43bc2b3161d123624195ec85670acc24684b709e614148e2448d896e12d415991b709f246d2159c48d096a249451382b310ed28e637e972e944f12dc8e34925896e471c27786bf0d6e1d1c25a887790ee4a4427a92ca90ef13ec278929e8e7f3d9428085170a1a4a22378c4f309fe4242246cef7091916de285909c891b12dc25a848d211e426c27890a4891b12dc25a848d09fa1424943448d896e12d494884f725610ffe333847528690c4e246930c81fb056c36286b7096e12d443b8f391e2a0c4c1ff86930cb61dcc2998a390ec646f48ea855121b203f4a5f43ff82b621dc79c8f1506261afc35b802b0046006c36484b51dfe4f2c39f861d0c46185c21d842d0de21f9c40b885f1ee228fc250815707260ffc1fa892527122b8c7a183ab1e2d0c4e2db8a270cb63bfc36286bf096e12e425d86710cae0c4c8674f159eee21dc25c84bb147e196c78a4f3982b63ce432d8a3e9e73510c7e3815b10ee3ce439f84b7096a14c43da8f4e9f8f16dc5874f4f8ce2580279cc4b7097219247bb87b90ad53c56338865690ef07b451f45b7896e12d42db415b896e12d40ad8f390b6f3c547e48fc710ee3d3c27885b69f9312dc7a884f509e23f547af4fc79f8e3c5425c84bb1f921a4434986569f9312dc7e68fd50ea53f1e78a84b7239e3f2427985b723cd3c5678a84b7096a3d2c8e191b51e9213e439f91b89e7312d47e391b702b63f1c7ea8f3909ea474a79cc15b096e3f1c7ea91c90a162cd479c868e9fab476c27786bf0d6e1f043a04fcd8a0a13c48e34fc782b63f347e487c11f8d3f3625b84b51f9a46d427d91ba9f9b13c428391c89f8f3f1c0ad4fc9896e12d48e184f1239d3f1e27786bf0d6e1d0277bcef7096e12d47e3908b09f242327e3c50509e6426277bc50d1ded272e4e58f049f6319ac23782129e5f55247ff4b21845608b4475458fac225d8a0adcf2f166a056c2c785b79ea63d5439f91da8b1f16dc7d8815b23a2163c59045b7961e3f1c30e85b69f8f3cbc59a4fbd88b60d341fa8f0e9e5f3ec47978f3992e222b49828fe90aaa5d8a797c15b161e1afc35b84b7096a1a3c34685f90cc2199c33186651e723ef42998f2f0a613ef625b84b91e053ce679c8b309f63056c78a4f1b822e3c1278ac4b5236d056e5878f1502b51cfe3498691266d056e0ad873f1e363ec2796c4b7097219fc7964fb1966a18745904f1b82b61cfc78d85f908b22cd459686230b022804c1481211f5f22bc4a585989e37185c59a473f82b617e479189710d161994366cf1b1689056e0ad869d096e12d429985311e6a056c053873f0f423c8c489845910aa216c3664a8788e2126a366c6cd0d8a1adc3648b45150e280457d847107e2126a0adc15b1669297e2a991bc82b7297c0ad8fad9e4625c252fc4b5096e14cc33086670cca297c79a8f390d9a12dc015801b0972009caba856c9e735c6c25b9071032e29ba79ac4b7096a14c429986bf0d6e3cbe054874294bf198c3338661096e12e452f8f2d81e215b20adc15b0d163c9625b84b50a662cb430180a714013c6e25b84b90af619f47818b3c82b7056c78d4f2388b222b49828f1dafc63fa278dc57b09725f645a287931679056e25a815b16423c6c45693052aee3c120adcf1b08b222b4982815a9e37273c25c84bb2892624cbec4f158aa2153c2c849cb93965d8a781c7930ad516de25a84bb0cb23c0c2db8f0d8faa045cbc44f03896a12ecc5d4eff904619cc99b4591af4a5d8a2c7c58f0b225e2277bc4b7096a144c2809284876f0eec1db4be5824a047c5f24b6799de2f740908b669dcf01cca734ed780b614540474e1f80ba387a762c7a91a2d3aee36c87309c3f00d40d782870121372622b932e8fd7117c79347538ea647748e884fb238d17163f58c6a8b87170c8a885c72399170e2e285c322b926be4d791270b1e44ca4d7c5930b2246fa4d4c10927ad1fae3958cd48ea71d4c8e984ff23891d4e28884f923911ce632c86968e4b1d4cc518772898b34a4738872b1ca5110602084c48007000c7aa403f88b2)) (q (ReplayFast.packedGroup 6 0x3ddc254881f13de141c28a84fb00123f8c75c8ff311a62bea4f7c6490c821a5a004cf77104612a4283851507ba000c00487d511a63a7c7c182af04fe344469884711ff9234e41286f31d9d00267bb89fb150e208c254885f0f7e2b341ee8ab9106a002475a4835886a10ec15781d715f6103c4f788d280131f1c38182290006208c7588e931cf23abc13f874f2e5e262c4c4937f10124c5c002800916862be44b5824304ce20d4226849906be2c3ec60891295f7000c216843b055e01d40eb94e727e92b3625487b90d992ae600186d90daa3e4a26fc4df0a2a145c7fa4a879eee2a1c3dc898c91a7646c4694a87853a29ac8674927924e3fdc75684fd1fd529ae76995a894cb3e947ce84fb1f3d1cde320864f0e6d294e7cf85111f41290e3808eba9447000c79f4a178b1a1df2500c44104861634ba349fb9eee0ac4aa249efaa320f6a4f0c69710b925e61d18dce9287262cafa488f8d62205a43bc39f0bd615ba422c46f106f112c385d75703f51c1e24298608d9b208c42f46c984720b5a328c01b01a653aa2b9d14f209e06a489244bb80365e3401680cd02a112e65b68cf507da344225bcbe516cd02ae4a180aa82b7005ca2840fda4de4b5c85491490ae64932055ce2d1c6a17fc5d0402787d6127a00dc01b01fa2cd40138833015624644a786cd0d1d02ae25d80ab27762ae2055c0fd004e3c0c0ad8edc803717e40138f03003602ac25b40278972009c25bc5f910ed009e38387f30ca21b2425d8b4508e203f459a8027096e496c16e80dd02ba5442383c6510e0e2d12364cf2d0d9229aa383cb3f24451b2659684b901fa2cd425d8b0f0c022cfc92d44b9896e009c2b780dd09725f6425d80fd166a294c92d86508d7f111cb3c46b781de5c22352c94b127d19467968a6a8c5b11c433292b08bcf3ba49d980228977056c57d44b5888e0fb424d43878cca0d3e2be8eff26f10ace33d831283cb19cc425402b90be510a00dc01b161e006c07e82b30c5a009c1a7402388962a1a00dc01b004e12dc080856e803703f441b802b1e06008c8d9801b142d008e781865080371afc35b8023003609e43a19801287e09cc18e8256805700ac0ad80fd166a20dc27786bf0d92205c1c385c113c2179c0ad8027096e12d48fe91c3239e4184383803700c25cf4499888f011a023c1f88afa805703f441b84ef096e12d425d802b070e1a948e191cf20c200dc01391fd09de12dc25a853523b65d0c2a88281050e437c2a7919f231e07948fc46a5906e03f427784bb00560e1c4f0815b166a179e2f38864870f056c25b84b5234246cc4328535234a1eec2a791aa80570e7459a8027096e00ac01184b51066568c24588530cf240840ce95b9108a27848d091a3209e453c8d389790e1618a449586a50b1a0e1a4f0c15b14022bec1f68acc908b00ac011819d14ca457225dc15b01fa20dc013802b00462114901905f2362288c43295a30336457425d81af13f627bc4f04a23896e12d43e08534897712dc25d9016908b009c25b84b90ad65f6433e884493bf1904324869a906f056c0138a43082220dc4ef8f4f0bce2cd24efc02709725f640ad8a430822103c41b84b5096e14cc796834d07ba009c35f802b00461b240ce8f4f1e062cc40798629102e09cca8e91c323b6457c1ed8a230aa2277c234959c90a3122c428483794861afc35b8836942f13bc01384b7096a47f48e191cf142e4182521c2b12699285e01b97428ca3219c0adcef7167a194401384b728223f4c25b80270ade03cc06e84b90ad619f43308ea102b6290c50b92ff2edd2b8e23f8ae2a0df0fd49c84f658cca4de279cc47b32093c968ce91fb05f2442a77bc3350ca12cfe06e8b31804e12dc2b74b0982ca0ffa580c45530512b8e1fa95b894df11f47594a65940229ac0b38b2c944f40d413e828b24b1281e79c918e90fb0a34144906e8eef1004b7746c590fa20ba328c0fd166a1944362833d0aee2c22362c6c52e664752362c33d144d194636286b7067a1ddc32884b7004e15bc06e84b90ad619fc33e86612fb22b8c2fc80fd166a1afc35b84b5067a2994580868b2e5225bc23e9301140d29962bd8a64940f29bc5034ae3804e12dc2b784b5020214ca537ca6f24522cc2422cae3168a1fec5964027804e03f459a4027908a009c3dc91da908b3cb44228577161d211653588450cca1dfc25b84b92d6a11f44ea88bd042a03742b68677274e294e2fc8f24947f3d948b14925a12e2cfc851431381de0c4a422c0271e062d121abd8e92d6903ee2a8854f21b1009e0138a3f14a6289c8fc4027947e009c52980fb124a21141ab869310cd0d5e4118356947f294c51f4b3f89ea42ea51fc6c50d6e1dd2328ca2723a90d5e99b8a271ec1009e51f80fb1dee294c4928b3f21a618bc31280fb0ca219e422f81ed090a208c36284b7005612e43648027064e0b242b6844306ae03fcb5750d39dee07b4411865d1f1e4cdc33c862c967f07b407d8823232203ec77b8b3f124a1afc35b84b7096a18a433c83390e8614d425b84b929612cfe35f86b7096e12d4580c0a70a6a0ce43a14aa584b60ad2529c33301f628fc77b88670d8a1adc3b98aa523f120de3a1934c8b9746dc86991d481f703f435f86c50f3e03ec49285f90efe12dc25c80f30ada198433b885d064e2cd434585cb12de1fcc97e88371602) (q (ReplayFast.packedGroup 6 0x2441f1957f2be915fe36c94868aab1c0c36c82872a2510ee02f95f9087d0ed627d857f1d150ea6024852109a50d9e36a86a92a0d0c860289590843301f410c83cb26e10a5614a932c84972514443400984960c841da864b0012000c216843508763d0c79f8f450aaa3d5428a85071d1e3d2ca33951f07261d341e989791ee1092e19083b50c961c9c00480030b2a0d9c15a8d0100063d547a18f3f1e8a3b6c36c806513723dc4a8f8f5112be0ea412545958012192c1908d010e4e000c08082b51a3115d633286c486cf0024325873706433ddc00483b506420d9caa681010ae90d9e00486490bea3ddc32583b50642194c00183670e4e1bb42ca943f0da51bb6001843b085a0e440ec8f1717163a3c0d48ef28da7000c3698fb51f0e3fc47f98efd11d24dd2369cab9000650ac4c5898926fe4f445b88e931d364f247434653800610ec2168391104a1fa446986528c9300241da8003104a10b421d864f0c920e4c98d85ab0fce194e3768f4b1eaa153c7b1464f80e60a7ca7446499eee002432583b50bea1924b0683210e4e000ca1f8f511e7e3d2c3a6939c8c930c842d48649271e043c78b8f451d1e06bc5d646498006069c7a88f3f1cfa3a3a2facf770012192c1da83210aab3d4427d8f54864b0124268432188763df42f084350e465e2c1ea936310d6208c190832510bd137e1879362876b0ed40048003104a10b421d86d30012137a274d56907aa09ba26fc4df000610ec21683931bbe1d3479f4441806a017404843b589be194c118864b0012000c1da8f891f723f4422086fb0aaa22244c585f529da3ca470f84e91d5117d60018f891f720a2436c9739201915560018f8900823ee414486d926fe090c2aa88348883000c7c48fb905121b644128fe7273a50ac1ac883513164d74220858d0fde155637690030a9e3fd21dac4df0ca6192c00485f514463d2c7a286d9104a1924411864f05124d442aa8721076a3fc437c80410db220949ae937f0882090c2c683590fde1bb47f6854f1fc91c8636c8ea31d6a4e74a15835913164d7450b84408aab15547a846f993165ce49928ff28aab0a2443d93510db21c049ce942b06b2262c4c4935d27a21104a7d858d0df2040c2aa46f98df23c5a2aac8251e223afc3f785550dda3c2237cc10f038a011454b45f59446194c11886fb09be192c0048f7709d217d437c87a1131a3d2c14486d10e42201c463937f111a262c9e397390dfa3ac4812882129da3cc2390c7a105961de44cf8f668df308c437d84e90bea0a2439387351316263c9ae937f111a395427482310df61b440408f7d0e46000c3df87b90df229ac192833126e6227474f891f0376387c390818b1e4122760208a008beb3ecc74d828b0bea1efc7df854f1f6d17d6020889d131a3f0c37e85f52a7e3f144c586ed26fe3efc3b68806913b1e844c68fc30dfa1e8c2fa8fbf0dda3f1226fc64b0ca6250c26f87271139250e27f85111fca137e27484de923f1bcc3768fd691d34e0c9e446538c96194c26f864b0e4e00240018653056a1cde6808d188ca73ddc48f87bf0012192cc8e865312861cdc4744943809223a2329c8230ca6250a474c0031eb63cfc7a18ef31e9623a4a3549439e2e3d0c7a289a11ec5249e1ef986c8ca701140e28652923f3ddc324864110462782474c28904fe3e6241acfb906ca402a3a6c74d1e891fde3b687631a8d192e7af8f772a8a3d7c7bb87c11046192a3a6c3651ed50d9e001874d1efe3e4c1b38ef48e9b4f941b2836b1df11b4e98d86f307221fa2329c071015a0cec325c33910bd13a614f954d14d510fe02f977487531c647b341eb861a5dca004cf770006208c0f580090db21b4ca278f8c801310fc7bb8a87001207ac41a86531e86017c1ce80030752192c4c58989131e4dfc9e8888d095213a43a68f9489d3017c001882309d2206c2e093f71f0e1d3601a82430e9a0242325c7031046192c39843a983d62a1c004843f106a3d0c4a188e90fee07ac5438f430e0608a49bf83a9101123a60048b0c8fef2a1c00481eb087e20d43fb865287533ddc5438acd001207ac21f88350ca63d0c1d383a907ba208c4748d1b095238a422684991222244c982891f1ad20c641988daf1cae0afc3c08e7b1209247e3b0882e91d31c0c00187331312263c98b888d16261e1c15f8ffb1f2239ec01a824312d63b5c22788e88fef208c3fb8e58906b000c142828b1ef5194e21f81eb00123ddc5438acd0006208c3298f911f5612a4381805f2a0a4c5c42f89890f423aea329c43f03d600247bb800310461bf441a805f2a0a194c98b9181131212a43d3942710be1efc7c64835950e3d0a329c6fd2a0a4c5c4c488231d76192e3d0864a887f194c0f580091eee2a1c56680031d4a3a5c7588e930e061e9c36c827f1d76262c9bf843f1d0603fc0018e931cfe00ec120896b1d5e0b2c40fc7bf0ef1194e7bb8acd0ca61924bbe443f85f2019448f41eb93f63d7a004c9fb1ebe2a1c4fd8f77095200247cf8a6514a61454283838f1d2e3e6c469883480133ddc2548acd0006208c381800923023fec36c827f10be1e843df872f1ff2262c4c4937f262e090476581031d4a07ac07f8ee2801313ec7bb89fb150e12a45668003087e194c32484350c82193c40f89ef00120e3c4938fef1f0a0abc080827f062e3b8417c8ce88013) (ReplayFast.packedGroup 6 0x3c1408b930b1d4a288c4fd8f0b13f929363ea8eca93f73cbc54949f193f6207408d8a3b0d72006401486cb0fd20f742258235045e2c5c4098aa913e2293424d8edb12261f544568f1b07312aa61ee846116722aa4c759344962f0f7424a885f168211c4112846107020e0c594930b162e609c54949fb87ba28ec36086cb2cbe206455a89fb070639ea4fdc3dd156a046c51d89fb26160e0473dc225168127ee40e811b13f628ea55ac81d023628ec35c801900521b2c3f4c7e902a24c2c75249fb893e244448992fd115a280c789970f14cd207608d89fb163a1ae436587e71476046c40e8ab508960f741fc8e7b0936244c456932b022e288cace8619045e3b6c01f859315520b448c14e7b88d25c145264b29889608bc76d849b2b3a00fc48988ad1e0a045c2c98a2324560b445544ab5956a27ee30c9446903b046c51d881d13f611a4237970514cd2ad658e98a7159127ee35c86cb0fd2112c24e966b1226279c4568ece903b08c408d8ef3084a3cf4b828a4d147608bc40bc44b093a27ecb354301846208d4409818b07b5046e180811b1476205c42a86c10d965104b6c97b6902f205c59c881d08de11ac533963b15bd20763b1803e902f0f745948b39103a2aa440b8ac931160f7c45c8adf2c7639ec533815d1f612076c13846f08da2ad4533481788c2205a180c9fd1476046c77a8f07092227c4360801900521b2c781885506023a44554881d08c20544564811f29120f148924f0396723c0c554846131662b22783c9f107da2b242308aa906022ce4781d82708da2ad6b0d8ab48603215477e93c1156a1dfc23682b91ffe22ac47283009deb0084014819d13fa3bd41ee83e71cf62b7a77ac9fd08962ca49488a669d4b279c4ed9788944708d411794d68b3716042cd49fb8faa244c511839693b303c4a414817846a08bc1c98f0d07210896238844b046a08bc76d96dd14a5046e51d844b0d82089436588171e062d0423889d9165219a4752811b13fa2c8c4fd8023007e3b6c48886db25fa20f4b3f874f0ff21fd4acb411b8cd22764238844b044a58ec5338fcb1a0200fc76d8a532b3a24440ae816f0db64c0497e8ef5042a3c4cb5a8ac901621fe43fa874f02353a96118823507ba0f5c1e9815d1d4a10942448ef314ce2b24c5882129de708d41178ef29e072d045948adf0ff65b4277fc6590c22501277ec6730f293be607892269def606c9014ef5846208d411783f930321094779c391028e6032754c75b31892a3e7548a8e9dc7185c34e41799d1e106c0bc4ee18cce4ef276dd845093527c60f789f09647112ca85982a9407280cc158b229da705742e74a4d88de11ac5264ecf9e0a3b2e08b930a9d7f3f2c48988ad30562a4c560c46f0fa128a6332883c94330ae43c2877093eb182434549f19046124499f49db93e2276c4fa49f1943228a456049eb93e22aec56883ed13d53ae622b82ee9d6f11346d748b39166587a550c76d0ec62a8275ac68b26b25892758c83d0f4a1a32757c2791d5b1b0435c87429d531d9456d49e795921f7c58e49db93ce04ac4ed4a29823e28a2752c231004200a411a819d30a20682751c9c51392238448d987d083a126274fc23924693a6e8bc904b232e09f48c24e978d3e4f2a749d3b9154129b6237847114d93a3eb3e932909692866090812514313a1e7438e8f228a142489f4e8f89ee13f48a04e87a07a40ec278903e9d070f841f58ad09cff23acbae49f19cfe0f8c1ef89f09cff279c1f38abc9cf71b0411886cb046a0f441eb848b102d24061b193c90372240273cc6b90d96407272bc7bf2f6d203e4078a009c5301dc03f94be9b5f199c17741af835e41248b381b5224106be6d7903f035e44ea6d7c1ab035242026b4c6f121153406bb0821297cb0d34b404b2d803a004c5964b7182ce180c16e4b6781e245825a2c77f0add2cfe2378b3d8eda2a1a107c15d041d2cd6bef856f02ba1dfcbd64b318b32045ca4f4b2d8cea1bec075821c96271b9c9af4afbacda2422566c28b23e1006e22f865b20e6006c25046a9a61a60543544ab98b0e063c2f8457f901e202c2bf4a978c063b5200dc8c300363e5a543c44d2cc21272535c4e128e129963398859090a213a529c44b1f9a008a511c117115a3c12454c1c31152126a50bd30125e9280633c884a93f711c44f7c447314927862379857042526e645693051e0a4ccc41649a188e216f234cc65b0d31166e095859a8f331e6c3cc857e933f0f04ae54979806a09f402f97792a09028eade87c7118226ac402409d81460274016495faa2a51224a2c6d700be0a14afb8f06803702cc025801a92874c3448fc425040d23a60d4844091a711c4334962b0bad22de7828eb71fd122762c086630b9d21ee33388b70d1121ae33e85430f3215c2138c71d061e0edc138401b80364c3a3f5c01b0fd520d600d97009043006c83345c9803617223b7c01b0edd201e00d97aa8f1f006cb79474d803663c2361c01b0d851cde00d97668327006c0c9472180365fd237dc01b2a591be600d95288ddb006cb1746d380361e3a367c01b304503d600d80f48d8b006cac446a980363c9a329c01b2e2d051600d81448c97006c9b541fd803607f2324c01b2ce917d600d967a8617006c18545958036500a2bfc01b0d9d00b600d802c8aab1c0c02f86d9050e00d42aa95050afe)))) (q (q (ReplayFast.packedGroup 6 0x17c68f286a1231a016c8f78049148614842f891b1051234622f8c075020202b468c827f233a5534be18f7d2aa217c2521c05b23de261628891d88d433a048fb86f7055255645a045678b4e573a296c51523b105ce2818a4280b7159c374852d0a52016c82f85271309016e89a85670a5a4764885805b02e64d04adb41b5a95a47ea0b9c6e92b65016e019805b04f20ac415582a1236246348ce81b506c6022c444817326fe457412194550d422c5e75291cc8a5b159c58b905f0a4e1ba42968984962f47942b3910b226a021402d8033036e2c5c741827905620aac8d8918d06c64764289808d173e22248e6937f0a3e090c36e8e8b02093a0e88591d90a262e7c8e689b30f82480a5cfc05b011a221c9e893fb295a4674a4691fa962f44d48f281b70066159c885805b162e457403f807d239a467428094a8962f44d48f281b70066159c885805b010a05740ed8b1704f20ac415091b1233a05cc0454b17810a479456d918d09b64674041827d0a3e3a0c5b444dba216016c04091cd0b86140426d4adb810a63b40824567a26a159c03b806f00f601e48ae905f239a46740d480331d22463456d91e5162e14045cf93e927ed2b6e15585292a8a480a2b3c567231a2b6c8f2852927012b6e7b78567231a1d148e68adb233a44d4080905f006606dc2809561173f017c046474580aa56aa2b3d1350ace52cc8ce45678202417c13e8ebf239a147c9c585690b8247ec8ec870901fe43742a991f70e8a0ac48d88567289a144c5cf915c9d7f00f48ec870f0202417c13e8ea589fa4faa748c10120be09f401a86e9002601dc03d915d239a580c8f28529292e521426a913523fe16340d481092af5159e080905f006a09f402f81b5012222249bf95bd23fe221c9e886e91ede3dc42e093f7239a147c2b385632732133a0dac1bb036a4794a4b9134887710ec07f90dc887703747b6810120be017c28a975b08753a2ea5e91f69d07144c8ec4e7b89f647625cfc5e323c92ce68d88289231a3a048fb829f167263bc5a0d1d90aa6437259cd1c123b21544594c10321b92c76144918c962f01dc03d85c2923f087410d863b123d068600b8013034105de08483a5035605da023c0472b492b96237982694eb0a34af0489d8bf6227214ac00305290c860018320858307bc16046f18a021bc24fdc9fb14e92b7e1f1983a95b7000cae2429b80060a6a55cc67b15712b4623f906e85470a8c7734ac989f63a2a55ec66d221d2aee0018f8c859b0b4416642618452098217dc91905f5106e20d9894956b11b4bdd4821a70a4c8a3b7c46310411b4e369876e8df3122c37c4aa988b25b22549c0032b4d2a3e22b979c852f000c14b4a7faa3a2e7a367c48b0d9d29de2c1861314d529b6ad483d69093423c345437b88de0dea421c4251d4d120611982351046121422142f5889a5cdc9dd419b85ea47f425182f50462466c21280210052217c248848b108647ec188848107460eac8d691590336071c25087e78cb6219a240c46915a22b6c1d3c44d2e7d0c463f3886685eb0c4417a884710bd0c4636386c1090a120217ac6c70d821ae411883a723e20c443cf84850916212417a8775067e47e41588ef7151d0bd636386c106221e7c4249203091612141178469084a08cc1c082f1045e463c118919f1ee6040c19780ff20c2443413e82f4874f08bc8c78231233e09fc23486c70d820c443cf84850916212490183a714da41821d3d2030462467c7b986c70d72040488682f5065e0abc3ba8ef7151e47e217aca7914e629dc17a83a7089a4f549dd4a6d845e463c36c805f006a616cb9d808e94cf1b1c3608231233e25b48cd4a578d82008407889d911ba188c276856e9447188c34e437187be0d0c1b84a0f846208bc86590cd218e435c86d82f904fe29ca501c44b2f3527f6238923c93f73a0c55e83e51575257e270895e93e3185c9e549e795be0f7c56449db8d82128c21286b9046208cc117832f07020bc406b81030fce5be440e87431d35207653c8a81148a283c3ec8a7e8fd3073c20747e782362bda2f8c1cb03ae17c23ecc57b25110e0e8b086c1004200a4082856f0706068405384ec87070064010818509c202b21c0c6c70d721dca159c7dd0fb21aba112c45902a70f9424d411b803200a408d881d044a18440a982b313b618444f386b90d961f9c89942b39476207408d82250c221ae436587e7005200640a98a2313f627f440e811b044a184415983dd14762c8c237847108d62d04533881315bd089640e811b044a2ad4a9882b38d72006401486cb045e054cbb24225903a046c51d86b9003200a436587e9103a27f408d89f10fe619bc1128739103a046c3378a3b0d72006401486cb046a08bc0a987e7073210944278855155108961598a3b023620741ee844b14da126c48988ad044a280c76d8a4d1e09089651d811b07ba0acc52b822507020e0c9854a579476112c591881d0d72006401486cb02a61f9c52b8a231d7d0ace51d811b103a0f744fe970f075e0acc77f975516462c724f8c81d023628ec35c801900521b2c3f48a3b02362074549847108de11a44f8866f14ce160c2f88ae51046213c42a8aa91ede4cfa572c46b08e229b40cb8ae494cf207451d86b9003200a43658235045e054c3f38a6707322aa45a088551d212a4e1ee844b09363b6c48987d5115a) (q (ReplayFast.packedGroup 6 0x1be019803d00a659a48fb806f04822ca2037c03300a659a48fb805d007a4dfc4c58a392a9a47ea035c05d0c9e00ca02ec0332b8e47944c2805500664c6c8ce870323fe00f4a838d191316263c9bf888d00ba417c1548103231a437401d95bc80bb3bbc8f24055806646c402a918d00b70a9c0234055a362015402d829d2339016e8d8805d00aa00f4019931b23fe1b547b68703055e417c01a805f00b64794afa8269131626244c7937f262e22344b5824304ce02441af836908e60ae40d883b080b70154157805d0066014c2d4966900b647da02ec055055e1cca02ac05520be14b401e8d1880b7417c02f8703006a00f4019931b23fe1b548ec87a90bb90156113803d0066014c151959b29ce07448ce915d00b201bc03a910b239a12bc08191d921ba13ec56480b100762da44958161292100f60198279007a46c4023918d051609fc82f82a32339011e37b8980807b09e40198053051a0a24141905f231a467402386f72b9e051c12c403380b647bc26f80332362017401e8279051a0a24141905f231a46740249467008e1bdcae7825704b20b9418e96432b9500f601e91cd00ba01548ae806b036a00cc8d8805b23de44d40f591ff14ea401482f919d2a9a47ec9d491d883d7017401e91cd006646c426f805b23de44d4a3385a720be573c28189cd2ef6463202ec03d239a00cc8d884df00b647bc89a84ef0a56417c146806112b9015601991b100b647bc0da805d163a01520dac4df00b647bc36c86d5231a159c8ff4055807a473401991b109be016c8f7913500ba46349e488c7111a01548ff946720be140c4e64055806646c402d91ef226a01748c693c926fe262c01e91cd00aa39eca83405d807a473401991b109be016c8f7913514ea417c1549518807b015401991b109be016c8f791351ede3dc428e803d231a0a54ae7919d0b4e16942cf828323fe1b54802915d2f161c6ca7791fb1e4a442c03291d904ce1e9c4c8403d89be147402a80332362016c8f79135007a1b649e4828926fe262c02e905f28ce47fc39781b522ba40140d5919d2bfa1c8c14f97ec836b5e2c38d8b9e80bb00cc8d8805b23de01748ce89c10aa9017601991b1226a016c8f793c9118e223426f8fa922ba14b470f4055806646c426f805b23de44d47b787010e061bf48e6919d23f6147414a8fa91efa5534187918d22ba170482f9363279201740d48109073a1ec2019c05b23de00cc3808901239900ce26f805b23de44d47b78f7109aa467414e85f120be07ac019918d00aa1bdc7e08295052e095c8e6807900fa0b7c281910b22ba09c40d481b483d7137c26a919d053a17c482f805b23de1b6414586a128c647ec39881eb0a3a47348ec806127511cc602d91ef09be0a742f8873283d713548ce829d09be17c482f86a128c647ec02d91ef051607ac86e94bd23ee1d3c3d186d9226a00f41138a7b1d76262c9bf880912fa090c3e291ff06b21bcc3f646a180b647bc1459135007a020458b45f1809214ac0eb95a483d713548ce829d09be44d42f891ff28ce417c4e0873111d257548ae910b220207aa2f8c4d5233a0a7426f805b23de44d44be88c1113e17c4444905f00921a82444c4ef053a140c8e6950d29a63df4a5a915c8be344d44be937f1316016cabc91ee89ab016c8f79135045217c48c6827f148626a482f805f09aa013c86e8889134e47fa444c4d5009e437411485f1231a016c8f7827f148626a482f805f11a21cc626f85a700b647bc36c9135007a2224446937f131e25ac1208731059647dc3d09472934f25f4463888d11a1135611485f1231a016c8f7827f148626a482f86d9226a13548ff89a712f9135602d91ef04fe44d401e84df0de6169c26a851d162f2c5c8ec49a9a26a00f426f80490a56519c157810103ae5464056810314f647fc885915d00b243744be80b11351290e26f805b23de270482f8049055e1a824e0c05b0a5a47ba2f8c4df00b647bc02a82a70be21a84399c52d20bd1a8627781d7015a01d48ec84fb239917c626f805b23de17c4142905f0a564e022f8c0550dee0a9c12b96ad23ee556486e95d123fe137c02d91ef226a17c482f852b066e3b148ec45f18daa017c01c808f8e66263c446808e89bf016c8f791351ede47942f8905f0a2e1a848e684df236224044e0918d00aa574414a91ff233a1b5414294f49383016c8f786a1239a137c8d8890123ca17c482f8517226a1b6414589c129ea46724e0c05b23de17c482f828b0db21a848e684df2362240489a91e50a2e00cca868081053a4574a31805d23f6504c8ec49018e061bf48ce91fb0102177e14e946289bf1a848e6805b23de47942f8905f0a2e44d414685df231a1554ac18901233a1bf41ce84df23f5177e02d91ef23ca17c482f828d0d42473428b91351ede0a548ce8703202a22344c785df0e6a47dc3d082e923b21e9c9a591fa8d4344d48f285f120be016c8f7851700c21a848d8828d12bb4ff44e646a180b647bc380913523ca17c482f81b70a2e00cc7b786a1231a0154ae891ff0daa164c4e0895d050a45748ce807d052d1a860db8e7c8be34794350918d0be2473402d91ef0e02290c36c8b411262263c399872d04fe4674aa68b9fa3f61e9c8ec4b4180b647bc08091d91592442a2f8d1e50d424634521805b23de44d42f88279053e0abc8ce95852361) (ReplayFast.packedGroup 6 0x4040218081045e2a840cd84251d4e006423390d9061a046c51d8863103a099c157835f102d0066212810302021b0400c80210052118c3f3820310be0a7405480a502ae08cc2b784ed2a62219a119c101053a02941578231046a21041e989eb2355066e0818101008602041188f63267e43640cd919927f244220b0c1010086020436386c10d720c9c19c8333094e128c3ba8a710eda3d84240933f0f3e51d2021c0810d8e1ae41188269008608cc19984a709461dd45508f6102c24cfa119c08104d208cc14d42978b9603ec52f423390be040413c829d0621010e14d8103020209a413c80810d821ae4365823509520a9c4118267052e0cfc02185c90202099c14b84a90d82008443394c10812029c0eb830109da4cc2021c233045e10ac02142a784d212a4040885e853b208c133829704820cfa14bc4a3052d0a6e0408231045e3abc74d429793b60cfa138d7f92482486c13e908884d309e40408231045e3ab48c791f104fe467a040c231045e0a7404082690206281a134c271020a020414e826904e20cec11782a70f6e0a5c14d827f06cd0a6e118829a86cf4b5487d855325cd0c8613d9258855b49ec920827f24350a9e36086b90ade5d443e14269866e44e2040c269053a09c419e833706760cac118822f0f721efc3e0883f2aa215bc1538103141e5a3c156830d06420d7c04088bb15150d7e236846f14910c861958a130103154c040430d9522032c50f42ad8d7200640108029040e080c1d4842508c63b0c15689bb1cf216d2156c231046a08bc0e281d107a227ec66942a78f820a74118822f1d350a965568a910572115ca1742a38d8e1b0435c86cb15de2a64557971f14650a7e5b38021005215bc52b89d90bc6489a134c45d1d4e0a74138833b045e09a408183830efe1ee43db8a67231e09fc8f8429d86762a0a14dd25d24a2154c8744271867609c4541429988ae4ee43b69636852f4604872855324690a56513903524220a149184271820209a6118822f140e1f0474d4267846208cc247981c848307b4232933e8433118425241eb8cb219d430f869683770574c2941b58d8e1ae43b995cc82c32aec7d3827b1f7d02be3b28a708123188c9e54081846208bc8c39199221209fc17c91e90f6e47ca037c233045e1194178406ba6024bf4c3b96651e2501a60a2937080cf0934403405d87960f1c221405b80c602c44384033806647048ec854f0aa247dc86e920305da207a02ac3532d8d011e15886e7220500f670f82870fc100ce01991ef00b63e0482f403380ba473402d905f006600f42778047231a01ac496889500de442c033809100e2071408190dd0162038c1058fdd26e217041ce8055233a09fc034405580ba4734380803d09de01bc885805b20be015404891d9008e463408190dd0162532c17980670db255344cf80808123016c82f805d00de0244ac5919c8123017402d905f007a14ac8f285c322ba01ac498898f1266235402a8047231a13bc8e6803304fe24a4034898723620e748ff81d107121032040d1fb16724ea2037c05b0202417a035c05b20be476402e91cd159204048854055808e463402d905f23b201748e6805513124f44564910b08760a7c8ce405584f2011c8c686d9007a13bc02e942b2399011e0198055007a13bc02e91cd0e02016c82f852b23ca011c8ae94fb1262263c8ec89871c0a09e430791f6808f1bdc02d905f007a13bc02e91cd0e0200cc0298f6f1ee2043c03881c5270e02bc023919d0532095c12c95e90b2a0df422183cb0432572c88582f32995011e02d905f007a00cc08781c500d647fc36a807109de01748e688cb04f20a0c02391b080d716cc464405d80b6417c2938521007a47ba02dc05b23de01748c6806b0e8a4732035c05d231a016c8f78f6f0066014c035915d0536467438782ad23620a04c7690dd23b200c4752406b8066016c8f7949723ca01748c682ad23623dbc03591cd13624674190807915b501ae02d91ef00ba1d148c6405d806a00cc02d91ef00a656ac8e691d900ba467413e870f1d490176019805b23de525c8f280532b56473435191ff00ba46c401a82a5273e45740d894b309b63a0a02ec6e1006a4eac1b282872bdd016e02d919d00ba00f439380850066476429c806b0b52577c8c6406b80b6467402e91cd0e020a2c01a8ea480b7016c446898f050a00f427780330d4647fc36a95f480b700f4277805b087e463202dc06b00b600ca035c2850e0600f42778033236215548c6806f00d6437417396e523fe541c4c493d109de4fec04991cd037614748f2406f8e0600f42778033111a263ca83805480d7017c27788d080bb020401e84ef1ede14748f291d900ba47ec37e87a7052a463414580351d76263c4468ed722160c34ad4829d1dde46c202ec05d04f2518a02ec05d0bbe46c202ec03d0a3a47940198f6f03760a54187918d26c600d41ce95fd00ab1a8c8ff403d8066014c98d91ff007a015402e905f2702463401a95bd26fe262c035966923ee14b439a87a923b101ae9c0918d00aa00cc98d91ff007a017482f80352b7a4dfc4c588c5134a0d942c685a906ce145c8f2405d80ba00cc029807300d6463437b95cf053209640a380ac80d701ac8f28055007a00cc98d91ff06ca01bc2c68091118a4dfc4d2898b130a0d9a048c033263647fcade803b1651))) (q (ReplayFast.packedGroup 6 0x1fec46946fd889a1bf2398c29d09925c42397c2b1055e14ea390cb1f13fe12b425981211f5e60aa381c81b0ff600ca37ec7632c22531237dc34d07f24da237cc6d31d422be2376d3b90eda27144a0855c8db304844ff46d592921662369c5c914d11b3e00d8a3c8d9719d432d869a8d8b19ac0f484b3096217fc47786c48baf12cc25787fb0bad1b1e25984b1121222ac7858a3c8c6307a425984b10c7222fc10945c98b9218c2361c0dd042a488c45e87f313aa58e4327c4e129865f622e4c6c30b9217763368b428b931774361864f0b9207a425984b108b2242447788ab122226f445c8f053052458c41693bd022e1f5436386cb02ce06ac7e58aeb26162bb2365d877042611bc57f46c7822e1b1cc3b8acf1f922b9a363c4ad095e06b40d491b9238e148482b46c38bba07a425984b110aa1b0c22c86c708de1b2c48488ef1156244445c8f051f9606ac10946cb88de172433586cb163e1b3c1f38b2b15c2160c40994488d9f116476d849b007e1f5448988ad1e0a045c9858763164d1b2e7858b23115a0f9c595891315c24eecc4e8ab68d8f216457c46c592aa16d2361c6730b9228f42f7c65b0d2d16e61e585b90de65c422eec5c90bba17bc34e885b15f117be2ee86710bde1b0c2e481e9096612c434b865b121223bc4de89cf0d8a1b0422c8a3714820c9c9bc8a148d8b2bcc3258a208d87172434e81e9106619cc34b865b0d82116432445ef8b921a74330866b0d2e18f431f86c30b92198434b863f0c7a19ac336869d140a2cbc27094492fb24cc42f780f303165032361c8590d522bb22eec5c90bba1a72360c4b309621ae648489bd0d711a8605381da8bbb177436086a10b924f2c31f863d0ce2125442f8b2b09c25f64a2493310bde1ed43c898dd0a72012434f86b51032062c4ff46c18d4217249e5863f0c7a11bc42a86a9074e2c9a354d7d910825122350c5c92796196c33887f1089a07a425984b10cd6242445589bd2f9e1a8435488550d73531459d46a9964a29042c98f048d4312c40f484b30cd623bc45c89cf08de623a329c8130be5193e2e493cb0cb628f22eec5dd0c9d194605381048c9f2cac27086710b9207a425984af09624b044f893310c7a504406e94490bde21040ae8b430cda481c55e464b8ec65d8a324ca2110b22902318c5c90d39163e3b1858e8beb138459a45dd8cd607a425984af096227fc3188ae10bba235c4aa85cf0b9a05743f9863912c222d44a585c90c9217d451e4649895a12ccb6a8acb0c922c7c3ef85968c934dbc0a08205155607740ed8427084a0f741fe808507b62a1412e8239051d18c633581e9096612bc0b8860f8b9e14b44aa45f5895a12bc8e391b91e0a148408b81da8b93188c2e489fe8be319ac2efc5b512b622fc53745c98c2e1724595866b0bbb07a429645c98c2e17243358b2a8b9325542fc85b51655170eb1489608b6b12cc25781670b9d16ce33d964a87570eac4bc45a58cfa5f2a2cfc7d51fb115fe23882b9089239fa2b3d27b21760a0492c45558aaa4a9c27b92c48aab143c281928e8a5b12c425988ee8a4f1824b3e9683138e18c44a789f489bf1134ac097ce87c7137c1f183e71bb5137e5c883df1749136e72786071cb5135603d938a852f0ec48a680bc81030a5c0404441b1a237ba04ac27b0129092e387824b088112f63328667198d12ee0d0959a858f0b1c05e448188ca081a135c919129e244497e84710cca3ac4543406d80da09ac9fd443f887e12045a7812b1751120608f8125186d10fe6078b8b02423772034c7c72a8d006600c806888770064596409d80320272215c0190f310f2e00c857e878f0064354401b8032006a1d8c0190ca10e0e00c84ba870300643f5437d803220d21b4c0190edd0d9e00c86d286bf0064361431180321cda186c0190979064e00c819286170064390430180321bea153c0190df10a9600c86ec8547006436740f5803203d214fc0190d890a7600c8652828b00640a2429b8032192a133c0190c91090600c85f4846b006418542318032260a016c019005908be1008203084a06d631d821e8337196ca70414f88f64c4208dc0b9084503ee9de930325e102be15c9842810303ec868406f87d61f42021c0cb2f0e3ffa014d29d141a4b5428790b0804303c44a140198032010c04086c70d721dcc8fc8aa1065e06d45404019808602041c080191d420c9c19c8333094e2a0453880af148a29cc22b94c51ec226f424092fd2d722a2200cc0810236217c411801913b6090200cc08110be01bc57b808110ce020400c811b067e066c1af844d0cb64f2c0a7842508c6099c36086b9046200840148235045e0f744f382b507a60f443a085e50c460672134d30504671134a62414f8102006408d833f10be196c9e5882303360d7c22681ed0d8e1b04839933f01fe25b42b78233029e0f74133c49912264c14a628e9284671b0435c85230e81066e36386c101e24d9c1d788630f3e0a7a08dc0430102066c078823304ce046ca0388628467066c04089db1d4d066e021808104660cbc0cd42338086020411982670236218c03782a284cf29e41868323054908ce04093da82c3036c082406f81e6099a00cc0810d8e1ae43b9810302020064a9c974f1d9100660b081030086020400c89db065e01bc753819b94f2046c40e40af815e2a0200cc1610206) (q (ReplayFast.packedGroup 6 0x3b4c46145dd8042205c25684b10aae15643b185dc8be31b043348021102e12b425886950c9224ec2ab85590bbb1db405f9605146e0cd4508431b8b1e2cac2f88a3d0bba19a440b885b03ce1a5429689bd139e2cec9bc9345156e0c6c55545dd8bba205a2f8c81710b207d432d801b2aba045c5a186c1102e17c42e685c9095a12cc2588b0d14d217f40f4876e8043008440b885b0b922c342bc8b3a8043172458694430d3a17e435c80208d9f205c2e689dd13da04ac57189e88d8f1fcc2ef40218d8e008432d87410d3a17e42bc8b43102e299424298310fe63a9c531866b0bbd1b1e40b858f165e15e4c188b268d73008432d8741102e163c35c86690cda3a8452e46b98d72057451e85cd096612b425889611296166409586c10bbe1fcc40b85cd0b1a163c3da8ae315951b062c78b2a8d73163c2f28b2a8d2b12cc2588669121117360108af90b9a2c7c5a188590cb2537a2efc4b3095e20622eec859168517362c78b2b102e1ae434a85dd0be22c7c2e48f8f161a173453485df13fd1ae62ee8a3c8d2b177436788168be3163c334866d145e006c52e45dd8d82205c2f88833163e177432c861f0d2a079c25984b110b6116435c46c18be2205c2c788c32c76057439945f1902e079c2c785c9161a2cac4ff86c70cd217c453488c302ba183a2f2c6690c1d163e40b8ea10d82163c30c87ed0db2205c36081e70b1e184425984b114b21794592866d121222ac7ff833315291fb636081e70b1e184425984b10fda29642f28b250cda24244558f048bcb163c308861913ee205c2578a6510b24efc2f285e115ae05948a847ed8b1e18642fc84ad096616644a888b513fe3c2c360c6c1102e163c30885f90cde172451e865b2c0a5574b27869b017e045c42d87ed160615e458c47ed895a12cc2588599129a252c4a089c30aba1d8c9dc8aa28d831b0451e47eb8ab21a942cc46c1902e581405f801b2d425a4c42d88351675192625684b309621faa2c7c8172d521b0401085c9095a21c4444881d0b1e1fb43244889a3ce470cb0b93a109a247c4024851720c121c636085c9144a163c43846c18b921a7442d8859103a15e47508a2503ce2c4452a84590cda1b02438d6cd160d20d625884ad0ab225042599011121617762ee8a68903f216434e481d8d3a216c59d481780422be23f6c0210e82172425684b30962289451085791d42282c33687eb8ec6570a3a0c1e703d228847508a0a8c1f12cc257860e8b8f60243a04423a60a22b47828a4d2a5d07e62e38f128043008459d842303f2597a211c4230cb207e49e546c79656173630289fe88471b1c21185cd0cea4c745a188dd0f691ec625684b32cfa1dd63ef93e28d8f17343d8842303f254ca2e6c423163e172458685cd0b921dd22e6c8dd0fcd108e5a18423163e1b1c2e647e78bfa2caa3bacb0d0c1627fa363c65b0b922c3430585fd13fe591459545cd94d228f40f3847103f212cc258866d121218c43638775115605744ff83dd2a4a4bda211cb4303f200842e484ad096612c42118b1914c607a433689091156251c2cb87d50b9a28dcc448fff158e2a8c41091b88b9b12b425984b103d224244a38599022e165c32d949f0fbe2b1a211cb4303f2108c52c85cd2d5228aa2e6c66d03d212cc258890911563ffc19b8a9488472d0c25684b3096229a40f4866d121222ac4a389bd0b2e16643ea81170846196cb3e949f1595108e0fc85c9095a28f4c448fff159646e44108aaa83f307e45a187eb147a1f9c40b8423102e1fb42fc8a6903ce12cc257846f165619ac296863112aa05c42e68ae10fe63bea40cc52d2bcd205e010885516751fb60fc8b430c2218642fc87b10fd7066c3f3c02116751f860ae8b668f6b2c7c59586691066172425684b3095e12c440d8ae10ff617344aa894911de16640f38fdf022e28f4af294588e434cec9dc41f98bf207e43da87210c2229a44ff867508e212cc2578b2b0cd21c0c5708489043e05742e7895512b6246c25a8acb2a3a28f40f3852c8e0720cc1ce87028f8b206c01947b5906618645348675263a206c0198b2b0ff62b823ccc4d1099e004c90547218b9218ac0fc84710bf22c7c25684b314d21c844ff8a3d1d1e196c565949f2e1e045c570859911f24bc23b7d5a10b3107e633681e908e217e425684b3096207e43cc87b50cb6242448889470ede166408b84a1088a12723b7c76f13ed1ed60fc866d03d211c42fc84b3096224242968631115624444a389cf1e2612b42598a3d163e4bdc7ff80233112165c08b8aab07ba0e9456587d508c259c4570479983f217e40d387990f631c8451e47998cda07a423884b309621e644848911096a2b2a3ccc1f90cda2c7c25884b303d224244a3865b0bf212b459841f98bf2187c30881f913fd1dd60f484b309625b6c18241f983f22caa3b7c61f163d1bf625684b3096217f42ab86a50b2d16d625684b10df907e633585b503f254aa010c0210e8b1d8c39b402194d219d43a285c9095a12c43b1844d298a27144a085570aba15e405f8a250cb600823a2c5c90b1e15e4586458f895a12c42c7473788de2a1a37cc6170da7217c34e45c98da60ebc2e486f914d11cd627093308df32d0c5b3815d08ba1be430b873395c22cac33485d712ae275478046f996ce0574078845d0df22764998877f09c212cc2578ae11656) (ReplayFast.packedGroup 6 0x26bc89495df224609149bf898b0e5a44bc2c7c51f2741052e3338a68816703e40598b2b0296123426fd36f2dc602fc2e18aaa891b2cac2fd8b1e878f210c102414b8c0627fa059c14b0cca12cc25880b3040a4dbcb719445084a111405f87d52e0a20b44de890903d216a2059c14b01f217e458f8607078e3d640c297052e1e11a404e80b309c22afc5748ad50fbe0f561ef84de8167199425984af096217cc3f9883b139e3d34477409dae0e061409f96af1e82076c059809d16190f1e2fc848307aa199425984b112120f1a241c13f1e825abc1d88189012e076a1eac1e914d10f1e4de967d1595052e07c89ff0c1a052c1bec609163d06d641d883d0fe61dfc327414b9066006ca8e8b0d289629a433d970f078e2b844308af908160f9c8d941398cf6160c09c814b036a4fb414e802d09ce16ca0dac67b0b0619740f6821d261a250c14e843529f103e607c8a3d07aa06d4010436b88ca591a0dacb2b0cca12b425984af096206d4241956f0d1610644b89305105a3d1c7ab8f4d0a3a29fc9c08f3b2b8e0df4778836b1495120e3168af886fb19ec25684af091a120cc8380b3043e0df402791b90bc646d22aec8132f9a15842fb43d5968600840da83d48a33213c429879310cd0e062bd85b486375fa49dc422f8b0e063c09b9556836b199c1c040f9947a06d4117936f040a5b8c213842501a6033407c80bf003612b425984b10636298454d81e90cd61db4484893b0ab90c6e33183810b91086e0be8187076103e607c80f50602086a117c1b50a3208bc098813d022e12b4259831b0b32251c4a985c9027e006c2ee8131027a12bc44e815d14d2146e07a891e8637006c58a8a5901ea163ca038ad7164a1fec18d422f803612cc257851b162a296433185c9040208bc232815d152a173c4ac93b88a37006c2e98a610b2e034c06685d70a362bc22cbc01b095a12ccb578201158a11943ef8a9b0b2e4f847ec45d7803612b425880bf01a6033406b83011536088c3b68ab10aba5284b7545d38cc612cc25785c92d5e080423285d312aa173c0ae822f0f62292a2e9c4ad0966252498285970fbe4ee454645c9817e034c06680d70b520c045b345c3895a12c437645a9895a12c43768a468a370c0428d4519836a19ac0f4801b095a12cc25885192d5e3b9405f890912760e042e48a9a8a3319ac0f4838100362c5428c8ac48b1f5c2420f80e70059146625684b309621f7c2e141b5836a27fa20fc0eb2e050e0625984b103d255ba18dc663096612bc66785df10fe107cb6941b58b1e059c0da8a0b02d228742449734836b163c0b481670042198c28c85c1036a174c25684b309621134ab7838106363d1c7ab81ab0b523bc22e9c15d14a22b4c244957c870312cc2588849083e55ba0dac45f02ce05740da84a10cba146c52c41b582ce29a40ae8167036a05a4aad85d307022c7a0dac45f0296012c52c8207090606d22e9c15d003e01ec03c85d302ae3f1c56b45d3895a12bc8da85a9238d17263b6855c8b1f008425784b30cc6173c43f89730d150f1e22f8483078d146600d86c50a32163c51a8a610ba6006c2eb863b0c8217242eec7b1158917262c695df095a12cc23184cd281617244a38599022e0e64100842f086e0334c0a874c8b9317042e445d7803612b425984b11fa62a6c3b69361158a118ca4f8207022e02fc2cc86a50ab9174e2c685c1003612b431491b88b1f14642c78669096612c4ab745cd80ea54ea2e4c31b0d29163e2c685c10637006c25684af1eae3d3418d8f468a37120c0da955c8a331b145a183d5875e29a218dc51d0c4d0086599801b902e17342c6858f0b92006c1ea8021165e28bc2e985188043175c1ea801b0042205c2e6831b1482196cb02955d017e045c25684b309621faa18dc8170b9a16342c785c90636146c2e9d65d0c55146e40b80210bae29943f983d50b9a172425684b3095e12c45129831146e1d8c2ab86fd127624fc3ef89531272252c50d85d30a361664b6781a913b90c6e18d869c8baf0f5400d831b0b9a17242fc85190bfa2c4434c8a248a330f5400d831b0b1e2cbc34c8a2e87ab17342c785c907aa2c143f383d50036163c59785d70b9a12b425986d50a31175e40b85cd0b1e048409589f92d9e2b0a28cc3d50b1e205c00d8b2f0b922c142e6831b004212b425984af096224dc28c9831164e1d8c395855714fa24fcb51894b158604ac2cc43d58036175c33585dd0bca17c41ea816714090f5640b801b0bae17742f2866b0be205c4573847f02ba079c18d83fb208e109c36383d48be3079c30745e58cd6079c40b86c714c917762e685c90bfa2c322ebc8171d4229a200dc8170b9a12b425986c10cd2006c0f38695128e17742eb85fd0bca177c2cc859702ba1fec08b812b0faa230c5278fc91495175e334852d12aa205c2e685c914aa230c0ae85e50bae17fc56a963b13e5177636086690b9a006c0f3852d11721a54455831b102e172423e8eb30bba27cca6d988915aa5a5c55f45dd803611f436086690b9a079c29688b91d661a544a3893503ea008440b84ad096612bc2fe851b0bca177c2cc808502ba05c43f9811702561b3c0ec84011595006e3608669102e17342e484ad096617c40f485dd127624fc4a9894b0c92196c00d955d14aa045c2fe85988c93205c2e685c9096612bc5128a0b0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ea43dc6832e2617b40ae85f910f525869de8d9880cf02f403382f092bb13aca5f495b86ca635a4acc679108217da0a2c14503c5255e4098ad08ca756a4bee818b0ca5255662e8ee119c1254621b81150b29253633c97cc928f14e429986e927b124e627095390aba24e249fc3151d8124eeaa6984092530b0c05e481580e201d4b25455d8cee24dc2b7856d2a2a17dc2ae8815125124e633b856f2a2a51ec2fb493789c252fa0c8c73d09ad01560c88054926b19dc2b7856d2986150c38cc71928011ab666986ad05065fda356d18504f6465a190c0492ae10ab6156832105060a2490845678ace1ab4844828524810c8619092309267474c8d282832325068e0d19039209e06e482b49318d6254f2496d3632d86595413796cb2fc124ae2f194be92531d543cf40d1805a034405e49258c3629aa48fd6952799242e28b850b2119241e453982c90171164405480f9c6630d47858ba69017273cc7b89d48a6314c40248538817319dc2308793017241c440797cd06622804217880b06ce093c3f283990726051c20749018d063b7247cc62f23a123466fb88d11cc923a633291e091af17e427098cf0fd6199c23786c31669234eb87840b07c646ca468d88918b1232ec7c849c8a4f324c655852716bd23262b085d8918b231446484f5200d23268e4850f20a523168da91bb0a064142461c04900a6076a45fc05302b122de420856e913f1ba426b489ba7021ba483148898f26504243ad0a721561e8c85441998332157633c855c87c721d41f18e0090f31f346624537856a577c29b487587c621c65cc83ed1b9d21b618a883c90d3376c3ef8e309087210c9ad484f8c7a567a421d659288920f61a683da8d5b1ab42b34419883223ba410d37d104120d600197fa904b11c440ec47b2f4d206640b8b9b07be2e4a40bc3e707da3742293c1250a4d2026303868e8aab155449247ff8c7e02f23f7d51528e217dc2fc87f313411fb64e4891b20ed1ec6223892681b306243d840d181a203623f5cbc10c1239923f3c68b12f6246c5e084b51bed003697e8f1326024bd4be798c5060a1f1c36d8eeb00191f7622689fc8e0f5954b658706882f105c17e47cd8fbe326a3dac57727611ec60bf802c8f172ed48b18de882af007c00981568eef182472e476f976239a23b4c4112c111a263278bb48abf181c25f8689250a157a3a0cbb10919036606c802c8e674d9c6d0423d847a08fc360439b87360042398c86523b51cb6a1991248dfb39b4b198e108ddb3cbc6b846d98c3e1ce22c7c4710b1d1b5623291148d9f312c6e48bf48d8f37a43ef8e5a8d8b199c66546c18b92177235cc48f20e11abe6108c1107c22f9a356c28d20fd1a6679a8699305d0b9616f82e508851aae4b886a7a60a4ee46b946a590ba476a34cc6eb3015183e40287dd0c1d1a563e387690bbf1e2c4ca85de8c9f0fb46f44649904a4e4a318c1150059189e238846f1999183e4b485ca80b7217c3654005800a016a159c005056517f600288b684c300141304011800a00422f8c00510f117960028868801b001400645df800a258a2eec00512cd175e00288088ba7001435745cb800a25922e4c00510e9170e002886c8b6b11bc2368c88810302042e545b38fbe4f322d4c12130991676af2886f28b1165e24f83f11a49163e2368db88a5b1df48f145199e5e35ca273c45305dd137e1f395fa899b1a34259c97109634c149dc44afa68a4ca477644ada7020e62246c62923cd0e0623892fb26f10df648992f084d709ac9dd437188da4eda14dd3050c9509161358262836740a4799412d8762444a002c12d075e00120a5c8ab12de26f47f497e30d190086245881301f10016534800508b200140108667096212cc0f38907138e5d8c00280210cce12c425981e70c7222d40fd852d12e2154c3464139891660f2096cb430042199400284b309625c544b8868d03ce241c4e3812d116a116478e412d800a00840f384b30962199431c401b8b06632a002c01b000a2cca07cc67d0a3102ce99c8370800b001451e409d92226162002c0f901660014096814b13fe19742fc860d0c062d0c5868af9165602742c1867914d2522ca03813927da1cc20a5c12d0cba07b42fc84b309624d4caae89ff0c1a180c5a18b0d1656208c2c181390cf2195c53480b703d2199c14d88ef09ce22e4b2593bd03322b82096c37d13fd027625984b103d2199c23789090c6224440d98304801f4ecc9784005800a137c58f400581f202cc25984b10b1a09142468005001e2d0c57c8acb2026114c3ef8a691ed2199c48382ef138e2cec7ec83351555003e2c6813f135e577c3bb8af8800b03e42c6848d0c0e069c2fc84ad096612c43ea877d06b2118cb57809d017e00140078f4702962422007c04f2815001607c85fb0c0e163405984ad001e001425984b11276251c2ac859d0af612bc0964245848a045c09f8acb095a12cc3ef967d06c74f842ce424581f202cc1c0844d0bf6181c2c681a7095a003c00284b3048a26f44e189c91296246c2cb859d095e04b41ac877d237e577c8c58363093d12be35684ad0d561a9c44c889b1356262c3ff872d006612bc3e684cd162646ea266c6f309ae13343f744af895a12bc8e591bf0b1e47b22cbc4b30962164c77889090d0a44aa122c58d000a1aac35384af277220b4b3e87d50b26) (ReplayFast.packedGroup 6 0x5f7226fc1ed31850e2e1c58834833319340cc44c38bf63b52036c70f00d912de2e08702807b00d401e4173851605ca048c65b01210bee22482fa87971124751439b88de3402112c45931f106ae2358224808b069c25b401988960e02006c00d0aee01141e580191b5a02864e683371acd00661e580a10736011405d8019098606ac6e289cd066e360205dc46d08de323a00cc7932fb25ec405d84e10cee4bbcbf388890c9a006406e84c30cce5ca410a86092602383448892f08987277464743cb801a15ec2bb8e55008a00342bd80a106fa0e6c3418cd5089a199c26f8e1d004206ac73b437d88da11bc64640a1873600342bb80450d060f2c43b886101e2234c0508ed1187a0df470440a18d06218407880a111a63b44710837d18b10f2e006857b0aee3954006857b008a0ebc0788ed12f625d543bf97f112be17e49d38e76873700342bb8bad001a01142bd839b177a0f2c2618bc08797138433b87932f625f6497780dd16c6496c2fc94c307961cec2d044c396c606ae23881ab2896235a1cdc00d0aee01141cd887717822eb4050c4e108e219dc07897b10ada1fbc3bf8545053a4e9c05085f90f6e14e21cdc00d0af62ef21becf2306f9065e1f389b0808b003402285771c4d01161cd8045032e32cca258e46832f5becb2d868b12de32cc2618e46808b0e6c0cb84e10cee00343418021174a01143c988892f625f6497780bb0c9a0064b2d80dd0aba269c293439b832e1a0c1d7886111a5065e5d2800d0d0601140cb85b910c217dc30991e70736391a2fbd6fb2cb61a2c4b78971115a203c65984c388fa130a2dcc4e10cee1a0c010879311125ec4bec92ef01ba02ec32685f70033138433b8a770c2601dc00c85b90bd917deb2d8cb30abb61744c89728832f1a0c006804510ee218427086770aba160c53b8613032e17b43f991e70d0a391c40e883b18663c8c4e7455d81e2596cbd8877f1c8e28c46d344c389c219dc98092fd042a084c06e815d2f6254543bf97ef0bed0e6eb2d944b196506aeb9493a701ba261209cc15d01ba04e20bbc2dd2e52057406e8938808b15ec721400f9ffe358a006c045098615742e0800f001a05dc0d5867b08de199c346897b123612d46c586670736133469e439b88de608406e86670d1a25bc980821302ba1a0c47487f321aa1dfc06b85a3073519ee23786670d1a25ec48d84b512de4c049de8971260a366c6c6834d099a5f3c1828d3f0faa0f741f8901f19d506ae64884710cca113434684cd12f631bc48d849b07e20cbc62e400d970e2d6c238866521aa6084346896f12e225ec98093051236084c031800c82ef05dc647866708de06aa0bbcb8702ee2d6a0d5c68d12de25c44bd9301115a246c10981ab180d0e6ebd8898882ef11bc33389e5169623a4346982112de25c44bd9301115a246c10992f7209a008c084806302ee00e4061839a8abb130c6d341ab88964bdc0d58fca8987130c3ee84c308da01140078cd70cce267a261c67b08f2003c02296fb0d1a25bc980821302ba5f9406e855d1c8e25fc74c877f05f21fcca889193067656a2260c4c309821b022aec0450f5904e627095390ab9011602289eb0cce11bc4fb868d12de25ec980891b042605745c28ed908de12d418283dd1b3204e46c549f7808a27ac333868d1e3225ea4f6c1090009228e4518bac93d7003c6478045001e26ec4eec33718fa27362368b3c937711b41d38cd4808b1a0c01080450cf520669dc8d4a8cf7003c65940458cce1a344b79301174a4ef4700400f93da03c4768800f075e5d545c2804513763cbc3b684cd0cf64f3c332822f103126ee69f89bb1a6519ee4e68bcd181101164f680f11da2003c1d78b852eaa19ec022833713d519ee0788ed10cf6119406b822f0ffe08044ee8ea716ce0a74028891308620bc49828ea8808b113417780450cca30224f5cdc31b2e26ee3328e8925e1011622697550ec60bbc01f866507ce366a007c0f11da227b44f583af008a113400789fd137608bc40c91a50676101a4ddc44d13fa31647978d80808b0ebc4f589ed089a27f402289ba90ef1244078887693d727b41d789eb066e03c4768800f88da27dc3328f390d1a003c70e49f79c4239dc1f38763279d27ae1d789ed089a27aa4f6c9ed1b4d21de3c988770b4927ce3b691f893db1a0c0788ed1075e2184723847b12fe1dfc88d856f26c60be492849eb93fa2f024f4c3e71aa922ce15c88b293cf1124beb49dd896a4bc46c149db9696192c5c149cda5e22ff24e0c46d30b126ee5be971f16a926c6225986c91a708bc46947ad9c863ce472341958242374a0c7c7670f5901160788ea716ce1094218818f032a0ec4b588201053a011408249af889226fa18dc44d063526ae2708934845f19ec11789ab01a6033407a829d043926ae33d822f0292146c14e80f50ffd22ce22a81e7068622ca4d4c3af1965269eb7a83688293118c0a48200934b1d8c6bf499f889a4eda3ffd30d08621ffc4a1499188f2363a4c4c62f28ed1e469b193730f2215ba4c3c4531a8125162878944930b1dfcbd84983895224ca4c0c2e905ce577c040497d88b20bba088c0dd02ba04424bcc47f204525b6ad4950f078217ca4b5c785146125a62be8f38904f209cc3149678cee5f34ba4842a87571c341d54965a3e24184142919e924b0364492496390fa)) (q (ReplayFast.packedGroup 6 0x2f2c361c47d16e118be3bb862e8be732d46d482111c75170e7808ca48a33003428c860d180e31341088bd48a33003428c85f30b851a967508e3a8be717d433285f30d1a25bc97e865d1e023a84700465d9d4238e22e1d5930b861332317ce1530ba3332266c4cd19ad170e2e18a9712de4c0497e8f0114de32922e1ce1319964ef4980814a8a33003419b85190c1a170a28cc519152e25c4456871d1f7a3d72306cea1186517d67508e468be73a846118fad0d15170e2e18c4f181208445eb45c397aa11f45b88c4c899b3714737821188f22dc2104d3051b9105de11c82d480ab1d9c0bb400d801a4d9c02a4177889222ec20e840c80ab01545b1805502ee207410886670e060822108c00d0aee15ec4448baa841313345bd41bb8b86224a0bbc5f3103a199c02a8177174e2efc799826912e105de40e8055001a05dc4b792fd2d6a1dfc0dd85770af61eb45d541bb903a17cc3418730832f2dec7ff8b5282ef199c006868d1e661a2c2bb85f9175603cc2fa414d8eda31ea02ac00d00aa05340bb832b0c5e08420bbc87702ee15dc3528cbc82ef1a3c346860d0cca1b0a0a6c971260a0154006831d2e3901562f98667103a01540a68f331c3a390c33380fa829b207402a814d12e24c14333896f26024ef41198e1c829b0154333896f26024ef42f98e0080ab20740068055313a05da02ac00d0be6207402a831d12f6246c4b893050d06219c9df82630f2d015640e81970be61a0c43393bf02ee25bc723868310ce0154b2d81bb28d2479a02ac00d260261dc0ae92fd2d6a1dfc78987f32ede0374910826d0646121c02a814d101d015632e8055076208242d184270ed11c3e9dc8d48832f20742f9800d0e0620ec3878865104e1cec4568913032e2f2c5e28bc908d661620cbccb3032e329239dc5b90af60846079879d0d1e5ec4108470f8cce21ec39d868d0e1e22263ce87ac90f71cec0bb483b8e0620742f9800d10766274432c87712e225ec456891b0cf63a34238988c90770034c4e800d090e1c0c2f98683103a21940bb883b069a25bc3bc91f910f60f74b04876d134921ee4bd891b10f61db41828bf290f725ec48d8971260a22b422c8fff1f96192c6af4877af4620d20bbc66702ee3ccc73b483b8646203a41acf3319a9209e4b888ad2b591cee333896f0e764c046198ed918492076195800c801f003c61a480f882246cc3f5c4b90fa70fbca1b47ad81e65ec23cdcc6b047231f23cbd3b91b011cee4b78971260222b49de8fff1aa91c768b18fff1a911c1e66a81b318f91c0e18e800c82ef199c345868d02ee1c3a361ccbf0d4b03cc3cb97b0829711640a5468585de35f2317c5770af603cc3ce97b11975184e2bd96de8be70c9c00645ed895249722d8c4732d79156e4a7890f0ab5161e22c93428ab308e414c44df84620202206cfff01965e7a17bc4570eda3ffc06588ab116260dc48288e12c4106660ae984c80db11ecc73400d80da15ec2ac8dc103321564036800d2772271c4a789bd26023a842bd85771caa33543338479042a084c34580dd081906662ac806d0af600341998d7c82ef1994419944b0d09055e9dc8d3c80db01b42ac800d06661de4750938919a904e69dc8c7a82234ee469f406d82ee199c346896f260215640cc806d170a137c2fc813910264efc27089ab022217ca09cc6670d1a25bc9808dc52ede04e4c3b406d82ee199c3468971260a003419982f7001a0ce40bb86670d1a25c49828559033213bc1ce84e10b0e25343cd81572eee471403691928b0f1a0c352455d89c206ea0abd3bf1026253457185f312b21fac309863d0b0e117c103955d02ae0ec20bbc19902ee199c346896f260211e4bf280dd042610360ae840c82ef11e42ac819902ee476a255c85d0955156619e800c89bf199c4b0440d8bf261a21c1cea1191d0bde9dc8b7b30ba34ca0ccc00d067a0662108ccbd0c1a2d8a0ccd1db001a1a0c42e81990bf2157440e874931fe084438389828423160c33c88130bda56a44c14199801a1a0c42e80090d1e25c449e821103da117c40e874905ee210401981990e0e47448e991930c5e1974a8e9409282a557410388c9081a14f42b280bf070647148d2855900b213d4aa0419988be07b438e91d10c5e1974a0494152aba081c2b2819907050bde22f84850cf2253442991d10c5e547431781ed0cba23b4a0484df104e1f4c39d4211801a3a8440e87490d86160c341885d001a0bdc4208333095200cc10887071266464c2d891a484231dfc3478971260a19e438e87eb101e0844381815d14d91c7624287ac8b431c74bbb42f7903a1d243478971115a0034341885d129a1c1c2d083330ef2475c8c991d323aa0be417b87a32fca16e22d0c68310ba20744a6868f12ea22044b8930512de4c044ed85a112aa20d43b187ae906b1cac6d6481d86720032407c68f12ea22044b888ad0b72063c6388bc5147e2d623f7d3b916f11fae4ed8c07147e192c6c447ad92ae0fd4adc879b2eed1cee2a295dc8e1f15dc2bd8e548e0711e443d46c38d0623e2342c5f90fd6633c2fa847d0d8519ee63f8fff17ad06ee97e93010cee5bf4c3b8f130c9a06ea2fbc6650d1a25c445685b91e7231bc0d98bc68b7331ec7ff8bd28b433234c2e8d968abb5adc45140d18b2a0342096c017025912ee0e584ba82f30fb40bc452792da) (q (ReplayFast.packedGroup 6 0xc7e12396571d724622123c6ab0d1507061778c56832717dc3338f3312e24c1432586ce82374ee45e2411182221a2a077c19301de0ccc08d80ab048e1a04248800d18460c741978997081e38e4331868b12e6380445381691a220cbc1f481c1010a1a6208dc0ab0236091e006831d066e0c7c301824730ba32ca18fc7030af638da14bd8672b45091e6c78211193d064e18e80ef001a0ccc0c98e390cc6180c34589710902035c2d182470c060a5c2c08663001a1a0c3148867201e43e44778549259d0a5e0bc80aa83270ccc077800d1c72064c0554247995608446cf419382f2180c331868b12e24c141a68461048e064c6199305115a5f52123c2970c9636941088cb08327091c411846121060b0c245834d03de5e84127824d053e064cad1886d073d0a5e5ff8211179505e6245907081df003414b80ef066605e2077c0ab001a1974077429786660a5c71c4313992608446c242c18cc6180c3458971260a0b0410884e71b490b06c548cb0852f180c34188ed10d218a42964263996608446d341798cc6180c3458971115a376c8b18c3281df03bc362868b1e6604466119831231103be4b888ad0f163132055c2c104c602ac00680ef022239bc33186030d1625bc4bd9301123654ac0bc936718fe279c65341798cc6180c345897b12365d5411183e702f1088e6ab89c11b35044608884dd08ca035c11186630c062dc4345897312f6229c48d82973026080408b81370a36057419781bf25e20fc46824297a5e2329a111c0d70b46119470a8e5d0c5e0f9c304981304024bc408b8137122a241c28d411189ba205c08881798cc6180c2268848822337ac47681791cb903be16082630156003420c81111cde198c301868b12de4c04a958cd701de0c4c20f82230c76191c0c6829706d1044618f8e6f0cc6180c345897112f64c1448d93bb0221106600680ab04c60b0418f8e6f0cc6180c345896f12f64c0448d952b09820c8c195849f07e21062260c45d18fe2704648431f863e198c301868b12de25ec980891b2a56130419785970903035c23298130902080420f8641026e16548414597a94e31b2260c31d063e198c301868b12de4c04a95897b1236130425a846d11da05e46da44c188ba327218fc0d7098216e418f8deb0b4639744fa897b12360cbc2cb45b9863a163a260c45d2b250c7e25a8919129e3ccc19b8e6c8583098c62c8263015600341608e6f0cc6180c3458971115a098c7ff8d8085830b0473786630c060c7c260844b276a137618e9754863f198c301844d0d1625ec48d846d09360f9c71042c1863e39bc33186030b720b04260c31d18110b0633186030d1625bc980952b0b7225c41a68461092a1a0c2e884dd09825f1c16044c1869a130467545d18cc6180c345897b1236529a2dcc68b12f6246c23694a718b21a2c4b888ad069a118422592f71092045c1ee8391048e34c226ec34d17ae31b4260c3f71e1d0c7e260831f0cc6180c3458971115a0c746c6916318110c7e6f58c4f1b72458c45a89c931520c7c73644c188da130433186030fcd13066f589ef189d098e05584c10c063ba44bd891b08e2098c26e98590c0626843fd8d5489bb02ac26086031dd225ec48d847130b2098c26086c308ba31f2266c8730b95130613180ab001a13043538912898311c4c2c8d7284c702ac19b800d04c6199448c894f1dd212367999188883333dc2738d2e865b1fec2e8410d89ba51fc19640ab801a12342dc80ab099a5c3471d8e450c0615ec2f9810d2dbe358a086d70d1c762d9c0ae8ea7084a117470180f10af61a1c4b89305129225bc4a98afd01ae23b420c82011c6618dc29f85410ec6531441481172a6a3a542cc84150fae01643fe810d0981106698288ed1c6653142c084188be7003424680ab099a5c3471d8e45196a2dc420982ee899b3a840068327099902ae2dc848d001a19942f986ed0d4a1c742bd80ab0c061a1c4b792fd1eca3c0432f40ab8e6615ec33286831eca1e144e989d51102253c0c786871ab623b4055471d9c3a38dc78087fb15be05a44e88dd910fe547499a8e2e8d4b1994352857b0e06180c3618687193e603c4b74703995a2c246fd46ed8be6003422e871c8d4b32c43618e368be7123475085f28cf74ee46b845f3801a17cc193857b1e720ccc33d86c3191d19ee332857b1e72640469b45f38666003433286830ef217cc30186c30d164d5409c45f39ae21db480c45b98b7217d42f985b9091a3a8430186630d1625bc97e8f0108ba37fc7b2865fa6ce363a2f9c5b9001a1a94246800d0cca17cc71b86ed185917ce75085b9891a0034ac985b90be6180c345865f12e230d414d8e448cbf564c301868b12e222b432f83330cf5197e301868b12e24c145b88211082653141938dc28be7564c7368e3b189e06cc1998d748b730034ac9848d0cbe1b0c2dc8703196206cc2bd8f3918e60c7464145b98c061a2c4b888ad0d8616e42bd85f28b730ccc2dc465fab26197c3818e370ddb06cc2bd8f391ab60c746d0465fab260c9c19985f70af63ccc79c89711802197c69b45f78dda312a2f9c6c3064e0ccc2fb451996163802246c32b067a391c341800d0a320cf461185f31c725c343458971260a25bc97e8f01091a117440c448d91da218424645f3801a0cf42f9871d9c721b0c659451986561462381cc35185a) (ReplayFast.packedGroup 6 0x11b459147ed83ba0764053862486bf05f43bb4115ae0e3d0407a40eb860218f431d821f043a10bc07580f506be04523f3c09f0601064e33481928faf07643d6c0a530e904d61a981352ca51b0607080df0d81008ec2480228f2f0fb4678478b814e18840f1478187ea0d3474e87432e961c4c568414f8572053c06e96d710991dde05293208ee31154b604769895206f21c6c01f00260e323aec23918d11d6624c89bf08e236fa094c109025200123a8c40303b11d061f3870684c71124131473b814e5e5239bce0702e23932398d839192d039e07380a50a7e0762367d1810aa6485a353c44d07be598a209c4131c7d034606b80f50a36060406844138d4e104c18e873088271a9c4198863018e104c6dd844d0e6e1b3c62898711e3e07ecbf191da8d9f11c419786cf1a4d1cdec5a98988e6703b401647319066218cc5c471d843607621d6cea716ce10c40bd81810602099cb3942ff91ee239497e878526f2097c3b8866105fe108406e83ad02ba0872383c47131a9175622585d48e0715a408246a78d4e38fa376c0ff107d1b0e16287588837106c48246a78d4e1b0c3b18e708d9f23b47728e5f1bda0fac7ed46c38d860c742268e73298a272448d93bb1b7d1b1663483e519451b0e1d7873719a11aae04b802c8d530d34c3946a7b16a1de434246a5817e5aba344c67d0b411a1643391f8866b0ae419a468181da631a2d0c48b272256e42d08852841f037410781da8a7f04cc0a1802c85870b0cb3942bf8a7e1e043ae82bf0ea119ee4718ffe8b3335740658c2e845708ac11689048a831fec5cc416f89c250444f8416d8e924b9a008d6ab0eda032c2c0866b08b2079ca1682d92be21f5c46d88df260224244a59635042e15042cc816d02de04a443980108cbf2d9c0788e290c8f20fca9d94be8c6f1db455a462f8d96196c33a8ea716ce03c422e84251286128406980cd021e0a74c2787b90add1826c0893b88c0755ac4e2433585325acc4de432993e2185c31e863f0d521a72131c2632d190bee3c2835684c75d644d740c7818e0bec19a82fb1772031c194963d16f62d4c1318b848bfb0ae417b415388da054a2fbc459137117ce1f28b9885f7031c19b80c706560bea2e8c463293e04dc1d8820685f72e145bd89cd174903260f485d10eda0ae4226846d11724c0445e9357260a23ac48882fb30fa61fc7ec8347135e038406f80c90dc217241f288c704851756c4483eb2a15174623683df06862c3c4d745b9ab5203745a245a387be0d0c2bf4597a62a59fa1bad33906e916562b8856f0a8a13941884549a5264b2c28690a68a5b3eec39f8d68899b2d345ce812b1711130629d87150a65123e93390f30aa249d2196c47b06590e7e3be91f4818f2ee41cf83330ef214b45de83330ec621640639605017e0c9c5bd845727722714470968d1709031e2a480c716924ee44de92fd064e2d2cb5c84cc818f1d8c3258f2f0b22031c4de89c72602220c782848f09823a845ac448f93c60bccb0d848f16b115265be8f2f16a914b6ae689f316f113367508b46898319b43b184590c9616449a189bd138e031c4f29301110661dcbb789ed1e090e7e2608ba5099a0e7c4e4891b27763b745c044dd821217f2266cba5099a137429685490b2a2e0c4e68b788b2b0e9c2368b848a93586c5b1452d863a2ef422694c51392246c9dd845d16b513763a28bbc899b2e945de844d298a272448d93bb0fda2e14b0d8b5d08d661b4c2c83e516b20c645ab44c189822eec5d38bbf089a53144e4891b27762e1c1d3846f2c362d92260cba508262ef2247d87713da5dba209c76308e22a1a1cfcbb704662e820a4c14901e90da64908b00865b1e143d541699e0205a41964313862622aa198c47b2f6624343fa87f909990c4e4a9933484c711643b682b9081908460788b67107e15bc5bb949f00fe0c420c9c1690ff64cd2077c2330cf502ae05583af01dd055e224857b320503be07780ab0326198c301868b12de25c498093052a565c7430186630d1625bc980952b092a1a0c0ab886726ca26ec647419381de1254055800d0d06064c108886726ca05e60bc8d728423003405580ef032635cc66581790eda11bc24793cf20e21a220c9cccb089a199c17783371cd505e64e68db682af180c331868b12f6246ca53896f260254ac1988c6a82371d8c62b411187ea55b2077c0ab075e046c13180ef001a02ac08886030cc61a2c4b89305062605e49dc8c7302ae104c5b8415785de357a088ccad1ab6199c9dc845705de044208dcea104c603bc0c986030cc61a2c4b8930501560034341811b30621de40ab81390ec6547431491de82af180c331868b12e24c14108832702ad046e1b486030cc61a2c4b893050236180c331868b12e24c149dc839e82371c1c08d439f96e2104c331868486d360c4055419384c603bc0c942478d061d020c9c0ab001a064ca8e8ccb1762199c1234193b062064c665426381560ebc13142c189b2173a131c263073e03bc1b480ab0d063b74160431390324ee4c2e8c7285830b041894263873e03bc1b480ab0f26198c301868b12de254c1318cb301e653cc0b3856f0fe613642ea439f81de0da40068e388223271c4a7811086d302ac1d7833d0ef20da4193833d073e10662bd9388873f198c301868b12e24c1409c821102ad0da600686c5067a)))) (q (q (ReplayFast.packedGroup 6 0x2ac5a943ef8ff63c04b098e9487730f9438343b59e024bf40a5435b889e11e40de41458c2a051219ad6e302821c72196c45f31c10b5623785d4859b027c0e88630855b59f43ef812b2dcd0a4e364978503f50a3622998be850b4eec14d891284ff1ccc08241bd85721d94149835b059a5a9a03cc83105a901ce13f906d245e0a14907403d807a01e403981bd06660c9c19c8cdb19e2339c6938d2b089e4d0c3368ea118d106f603c875c80e701e401e81bd00e60ccc1938d451a7235dc6bd8453268619b47508c7880e709e403c803d08260ab40398dd71be2113443f925280e709e403c8413055a06f401e8073063a62d46bd8d5d08a6494a039c27900f2104c156803d067e01cc174832d04f2104c1568863051a49fa039c07904f2104c156803d00e60cb6aed84472f6a1d62039c27908260ab4431828d24fe0a3413c8072851b09e441d41bd80f200f41658779316a0cd419381bd051a361c6f68df108ae0cb49dc428d859662d43bc823910ba48d20dec2792b0e45940de960709520a321aed2350952485a19ac2cb316a1de413c841310c6069c156927f080e0cd491a82391bae37c46a09252866b09e4b0596072b0e452c97390bf03520a148ba83c124b901e619b833b067a0cac03c833507de117467f4335866e35e403c820b06560cec19e8337066a212467f82ad0e62031a19ac337067a0cac3b4803d07d6113c3ac84b1122501e6195833b067a0cdc19a87c10f7a581c03c8cdb19e231a4673837b07de114c9dc876d03d20ae44de96b3246901e619b833b066a581c3db87bd0f8201e4195833d06ba0ab41dc80c704f60ed47c08097272e61ec928854f248d0ed613894b330810d7642498db24350cd6195833b067a0cdc1ae8cdb19e231a4673837b066a0fba1aec33d066e0ed41ae8d4507d635721aec33d076a0cac01e835d1bdd0ed61da833b066e561c03c832b067a2124c6d917a876b0cac19d833d066e00f41da868519b633c46348ce706f60cd622993b903d20cd2342c3b905120a1c43090ba87731ecc1f58d4510ca361a1dac079007a0cdc19d832b067a21241f798db076a45944308566876b0cec19590632b521e8490d83b50f7e40cc07f86ce86bb08e422783eb1b4632bc83c82b90eda07a4149d69f05aa0d7447097ae80f30cdc6bc803d066e0cf419d832b00f20f7442483ef0ed20ee42268499122e2364ac380850472460414988610822029c0eb86850a2248aa03cc3dd06560cec19e833700f21f043de960710920fbc6bc870384721db491a407986560cec19e8337007a01e438183dd10920fbc3b483b9089a1264489935710c21f0c18a8105017e35e43b688268ed3357411c87b28e0701e4195833b067a0cdc01e87691ef250ec38147b390da3572381c8610e051e5e44987968e0700a43e187030d091da619b833d06760cac1ee803d10c21da2381c7030a6901e6195833b066e1ecc50488a32b5209cc03c856e91470cdc19d969b0f7e0f74195833d0ed1222621394f6909b005c00981a4904f5a343648d868ed30a541f7ccdb1a1a0c6c67342838202501a01ec3af007909fe141827f051641f2141d25704fa42e201ec3ef06660c9c19c833d0ef262d43b48d29007a561c081828304a63e04413884d04f6439c921855124992136c5a877921c646042a8921c904f62d43bc880fa1e249bc2a892648507553443d425384a60a0c144827b24a90a0e91682832419094e93b921704fe48fa01ec3ef06660ce412996070ed20cf43bc98b5064e628438b9777037a1d24a4e84ef0dce00f2129c76907de0cf419998b50ef20ce41938d290f26095412986b1002609cc146c889101e0a0c146907a901f495414090b68f271e4c4078287051242da407d085051649da3c9d217245a0a34835476987de0cf43b443ef87de1d76433875d065e2074c5b475d8826069c40743ef87de040c19b833b065650ec3ae8d290f261ef43db887b114662823c9d0630f2621ea3aec33b0812122c42683ef066e0cac19d8103104e1e4c1ee8d291bde50ec43d875d11471db46bc475dadd208e43ae8d5d08a611bcb3148278676209a449c89312161522449c5050a22144c84845a5856210421f7c5a50826069c1f7832f101f219c4074889a4ee4214142923e836344b488f81b1207121fe3b18dec90ef429c2f484ff21311e5eb9090a4855b0ab43cb8d0c8ebb1d7463c46859aca36ac4e68e24807b46ac82d915723ea00f48c343ef8b4a62d41f786848b4b0fbc19b833b0b4a21fcb038d291bde21dc6bc487f8b4a0cac19d83370f2634a443d86ad2b0e60ba43dd5a9127e15ba1dac3b5230121dec6982390d9f1b3c87045a59052122c2d2884d8f825eda2d2c82909160cec19b83ef0b4a0f0c2088d29109a3a6c7bc808090db368c432c2b9053121363c980a7012e0404c7a856e909335146c3831b1bad20a619d840887df0fbc40e8829066e20ee20981a7082120a640e83ef0ef2209e204848b1cad2076197833b0ef10fbe40e831d066e0cbc1748073882624c40d38072855b0fbc1f88dd680e7219c694989b136e486c93d82ad051609cc0399088903b1de4504833b06561ef440e43b5a42a0ed4909481d9a525a6c356827300f201cc08248178202547c2b747fd89d20f423fcc0ff280d1dbe9e1821e896b069cbb6876e86eb111c1ba84b48feb) (q (ReplayFast.packedGroup 6 0x1b3c05c82330fdd1b3e1ac8327031d1236055800d0eba1da45ba86671d711066331800d0919099620c8bb480bf017c13e931904c91ace79a852f0d590c7e18f8c5a8b6f000c1c9452d9f7614b439f86f10b6d1506aef8b7e8a3713f495e44ab8a1e46e220cc5c1103600cc2a08bc085df02ac1778bbc881b0d649b3818e87ff0c44100424788aa10320c7c18f07fe091c19e83f508fe1062123c18f07fe12ac1ff80ab031e006c33185c10d320454123851b091b1234345451b87ea0d3422d851a848f116c2e086832a3a0ce41998b630c522ec435982470f021de423c897105ba4c140ae8ae310825ffc3f743ff822a006c05583ff16c62e64c028bc087ff063cc1880ab0036170434c811516c611e45cc817105ba0ffc2bd91888d67198c2e08bb10d151aae22d89788c5b330c6e48c7489570fd423f98328833116c34184aa876325c49828cd51b9231f218fcdc919a9063e08a8699003602ac198846d0cc6063ca8e83b516a5063e5b185c117624a1a064c0c929b502e65d18eb916dd006e05c833d003502e600d83330d32045400d818f199611e40f4845b063e10043bc84191ae20ae47978c4b027e5abc05f80b8863f199c18f418f80360cf40c740b9a772115c3b680b8831f1a64355801b0c5a0ccc00684010762116c341885d208e0ce4496818e8c5b1a64355801b001a121433c86fb0c5a0ce4c438333031f063c62b8f2f1af9063e23c86670af63cccbf2897112ea4c14440864b0ef22fec3b6818f05f24662355c01b022a0ccc66a8779083118b600d800d08020ec22afce630c0e39521d8cf41027e5abc06680d30762036404b81d885b717dc45c4225813e1aaa0a5c44b0cce11b44e0809d1226089498088ad0c5a4bd205cc9bd138a241447083412f220b6a00dc01b0d32045405c86cf1996199c236814b076a31320a5cee5139a35ca05cce3900371acc00d86990d521ffc19b84790cce27341da8bfa803700342af86150d66199c3548827106202e4619814b0036391a418cc331e5e3582413cebd0019157e35986a90abe30cc79783371ac1157e333800d1dca38c46b084832d5e1db430d80bf0abe389a359c1150d321aa435987ff066e1c2a3ffc00d1e824c9cb5783b101da25723f3c2b92d311f7673286071cb11ef623c866725611ece0a386152f811da60558bb28ebb02ac5b047598eca115c17d4751b1ca56fa38ec6670d160a6e14d89708d531a6438e84790cce1aa43a88759076a315a3acc479074d1d46721866712fa30ca398c5830cee13840538533099224942a2856d81d215b238ec1150d3226ec659470b98fa5c7c5ea46b3822a32ca354c6a90d663b94367c0ab17691aa634186a910ce38e43bc91f90ec627346b846b39dca0032354c00d1e8204fcb5780d3019a0ec406c80970ea20cfa34cc4b11b1506667ea80a7022e06640f04685869a118c09f96af04361f5a1bfc44d06fd04a6237866712de25c498088ad25ea085497b81292099157e2bb855e8cff37242be963e896312c408a8c8f066634f422b866705de0cf46e0462d89ba0852258c1150c5a323c6d384b1066e34f2258c4b10cfe3cbc603467f8cfe3af46d9467fa50e17e42fd84831b6d18b625881a7022a323c3338ab31b4e3704237844d304e4e3469e92f5042a3b94603862d09ba22b448990768c5b113446544dd80c6137499545e7880212141998339264e04fcc8386a90c766364081869889d313a47e345d581761272185cdb7103600cc6e287fb1b310456750830b022a376a164c6b305910c2e1d7830a8a3725c47878b52866302ac5d2430b822a0c2c75083311c8d0ee671c86011c4d0cc607388dd06610dae2fd8c468663206c28c8032861704540558ea1174904de23d82b908aa079c76a93a72f6615d44b7897112f61e1c3fd876b120a22b4590833102164caa08ac1151b160ebc09b41818bf6379209bc137022a0dac1dc817b982e04b6078867f1d4e2d9c212817b03020ec409687ff06150ee623688dd077237d428d8dea877360e446e844b0cca0e046f38dcd2e3e0ee46a3832f19e50dae09b81150baa179a068c36b1fa61b54098863f01a1179e24a88dd30722d9c0bd8181096e0cec19b83b117ba350460c8c110772302a2eac137089611b425b80bf0e1512de753843116ce3aacb3987e6826f04540558b90822b04dc08a84b101ce36dc6cc84b7075e371208ac22f001a045480981850c62027c0a185f91b8a301c2ea81d881cf12241a6970907f2060c742841f01cd17561ee85e6826f0ebc09b451b8af6198c912440791ba39aa108c449308d04de1088137080e0cdc240c46d074e39da203c1a708da1254341833710c660e41d68b67013e0354126832f2d3a418486f918f0fba18b45438a070a265cb209bc13701562f021dac44b106e2a1c2a993b6826f08441da8407090208bc1b580d7302604dc28d80f52fe604121dac21101560034332844b0702117419b8b97076a2eca108c2110baa03ae99396af01a6033407545d58baa0842318c115028604540c2809f03b5175646e9839139a36042268665070217545fa8bf117f20ee419d8bd88bab11b424e89fd1e46244a108c5d5045e5474318877f045e11741084631815611b44e68b7516fa2dcc2fd93a68bab175405589cd16911756b8f80ab16f512c60558b84882735b43038d66880f) (ReplayFast.packedGroup 6 0x11746cf8df900da601a0a5cea1185504fe1ef8706813b3a84031809d027e4d9c75388dd08ba11a46ad8da1116637ea09fc1152f52375204ec1e70cc617ec2c08e47013a04ac22e8b6702ba0fbc6a5961f115622bc4568909129625c42a386868193032462c413b813a198c2fd80f11d4e2d9c234815d18b204fc46d891112de1a1c25b80bf07de2fc45fe8c1b0af604ec19d8bdf0472084209dc44f1c3a30c409d8c04827f4bf44a98a29113a1dfcaa1413b87be26fa036cd5900da37e209bc1470f15039642695b126da036a064c7fb184903062db984a813b4d9c08a406381820394064835900c604543788359013a032606480c101cb3af405c40c986b2018c06484b101ca273409740e586b2018c00d80c9096211e43318bfb076a3582064c35900c612c423c80b90182051c00d85c1022a116c20080c90bf206d40ee80a5012e04eca37987481930d6405c840108b6030403184b108f2051c16e815d0f1606d43eb8009013e025c217843708721dec3c740c186b2018c00d86630b82045425880c1319a1a2c4bd891b01924eec65940c986b2018c08a801b0cc603940608bd50b8263343458971260a25bc97e80b90d0a0cf42e18cd70bce0ce418f40c181ca0d64031801b0b8212c405c80c1026e0dac36785fb077e1a1458d80c91c1904de060835900c612c423c80e50036198c05c868b05ba25c44bd8171260a246c09b8c4706fe30ca09bc685103227046aa40c181ca0d64031801b0b8202e420080c10bf20dac30085fb027e3f5472540c186b202e403184b108f2039400d85c10d065ca416e80dd02ba05c4060813f184a1a0c22d904715c63f1c19c833d2b5222dc42e40e586b2018c00d85c1022a12c407298cd1daa25ec48d8c7d138232cc1ac80630036170408a80e5319a3b544b888ad18fa481408b80b90d06116c20080c1026e0d3423f8fc90672399cc72977707a504de34183590172018c00d85c1022a0394c668ed512e222b463e9205022e03044b792fd0cc6170c426900119ae215c1d840e586b2018c00d86630b8212c405c81a708f2039409b85f90c0217ec58d8e4b02960efc2008198826f03941ac806309620ae423c801b0b8202e43418ed505ba25bc4b8897b02ba05c447288ad123648144e08117018238041fc81371c8e122c4d1907104ba219cbcb877f05f903961ac80630962006c2e080e50d9e1ef46b040e586b2018c00d85c10d9e3b544b888ad096211e416e815d01721a0c78d80c188021fb204ec063022a31f2031c063017203949b38ebd17aa3cbc35c80638656039405c806307f2051c0d58ebd064611bc04e985912264c143ae85f90b3e5d3204ecbfb089a11bc33383590172051c2c681a7013a1a2c2fc974d0faa20b4182825113790276226846f0cce25bc4b89301115a4bd4206821480c706ac237809d06b202e40728ebd0b1a0bcc0d380c130b224444899301260a018c0e0982729b6312a060c1ab06b202e40728ebd089a11bc04e83230cce16340d3938d01824bd410a85f9060a2fec206caa709b90306333868b12de4c040608d54835702e40728ebd064e20c2097cf2f1865027619183590172039475e858d034e18543d9812f08de11340d59827060a315c2378667013a09461288a16860b02e40a388ad116a244c4e483052f9e0f742de41ab889a11bc333858d271a4bd410a8daf17f2354c54f8cdd09ba4cf40d5412f8172039475e83270b1a358422b812f137a271c441835901720c9c3339301034e30cc20682510425103623e8475081a380a128d30103d2085411584dc8383372470e412981e61a52072c12901724c9c31d863f2d1202e409486850382125407293670d06219c3bc91f904a20c8cb7f849e84a302e44898919260a253c12884830bf21a3c2bd813884a3633476a8e74838303949b38327196506d60f181d90bf20942072c0b902520394b76932681cb1bec0949367017203940da81c108fa1da419383bf0aea1a161fc86848aeb15d440d8033304e1bf23b4c0e50bf202e42418128838317e405c8129090619520dac5f9017204a424186ce81cb0394193875d0cce1a2c4b89305025f372472140e5864e4a1c6b040c1a9b635ca031c46f0cce6164501891112264c0445692f5042a58940318109018a030409780e511222262094d367038231f40e08bfb038235b41ac80b9034e0bcc0e087810ed204a42378667101617e433384131b0206d436747818f021254206412988de116433381e90d16496c16e8971115a2c8409484dc8f0307043b4c3271ac10ec61d8868a8ebb199c345897b1236625a39fc667096712cc34541c1a6ce1bc479786670656115c0e046fb864e1032378cf2f17a90016c3b80052edd0dae1b58c4c8d9f35cc2fd8d6c8d734d9c63e46958f3a20fa2dec7d52e9915d632a98cd0bf660147064287850e258c8444287850e621490d4287850e21f4918440d8d061ae476e41978a4615ba0c7ce9d0e8d02e605c8359063a063a05cc0b906b2063c35c800d0aea02ac0cb96571e5e54745a94197801a1034ac985750d1625c4456951d0156065a2bac0b906b2063c35c80b901560d640c782f3081a1e840068bb116c6564c0f4868b178225c423e9305274e16f43828b7b08ae15d44168b210ec21a52246c48704da20f220cd303312d02e620680ab091a198c20c8971260a))) (q (ReplayFast.packedGroup 6 0x48ca0eec06300da077209cc0070672018c0368139000e07741668667040a315c0ab867f07f6062c39d8c3c859b115c66a8bd50f360f1c66287650256270c3ef88f506e601e20eec1dd19350016003833d0009055e2279431184a2fac0ab934910590016003806d00c61a0c002877910ba0ce419682cd0cce0c1438186131a590c16341885d0ef2018c3fb91f8859b1a0c42e83050eda3a7c635400580c61a0c42e82cd03ba1df4900800528610b360038339027201b419a83fb03161cec19382cc866b018c5ea8c9b08aa31ac11c921f055b0ab46624305993232743328612859b335c66a8c8f070e32f209cc007067a001c0318779059a0c1409c81e90cce0ce43be832d066a5b7c731876d0fbe0efc91985810472348219ac1390cce184a09cc06d2846018c3be87790c2604e466489bd13861db4b6f894b19861f342c0901b15f50c16036806303ba0c12166c06d00c60cd41bf81e90cce0b341ea861307a50f563098c4487a75b7c1df858118950efe9dc89bd29e210321bfc37f0cc62f3cb558cc086ff0dfc3098bd286ff5aac3098cc2866b0c1433382cd0c263052182cc950cc6184c64c42cd8cce032c75a414f8f0a053a104c33d000d081634598a712e2082473141dd8cce184c6f94185821e0692002c6670d1625c445688d131120014731406fa38641848f88945233d001e003806f1ac1034e71884bf1c4d01be003806f00c61a0c0ee82cd028253240698305030a08141dc43058ef2219c4f942cd83ba17e400380630d060efcbb480a70efa21a4900876d10ce47d43dd98aa83bb01bc16681412992034c0ee8185830a210a166c06f000e01b4031877d10d2478c0ee861b0e7e0b3465441dd800e01b40ee84b2859b4ee44e28941138e253c3b683e10aee5b7c2ad8667017e5b8c6554205814e0504a6486210f16076c10d882883bb198c3338cac82af113c11c83d2800f0774003806f05ba055c18280630d061df46b687df07aa48046aa802110c1055e2268667040a24644a7868d0d1615dc2fc86cf02ae359a102c2dd089a1ec47e58d551ae60f741f5813b19be35b4052833482af029c0a0878b03b60f740ab41dd800e0dfa0c2c14126b60774a6484c9019a0362013c18b2641001e59f806f030a170403681a700c6326c9dc89cd138e27244a7891b004e1ec410281dd0efa31ac05280070646321a003c7cd0872456c82e80931142001a102c18b18be0c8c64041dd828218542c18205299207740ed8427019a025c16644398aee2022206c77527710f862bb84bf0f6a18cc2ab4305828218549ad94c9009e033442180d90d4102ce0598926830b2cfc03783e10282532405f806d030a0c121f7c66310690616195890103090f8659f806d199601b4c66866309650c1631b8c8e830b01b403781850282532459f80bf07c21a0c430877913e506160318683030a21843be86c72401061603683ef089250e432a85fb060a26f40c243efab26633425943e18c6e0cac64743d387c2503a1e3c0631b9220b431687df19310e6e23c8da6836711f423c8da8826b05f409a406f906206cc333846f076a01bc60389cd17f506ce037806d0e16323a0d5c5773205055e0ae839a80df0cac0378e4302ae199c03781aa800b199c345896b0009042633381b2818b05f4016400592de4c04c3b8971115a11549029625018a042498081e908fa08ac00241aba06e3cca0abc06d196601be0ab8d7d00de055c62b971f1b8106662be928880df06ac0ab81991afa018c6f9846f00de0ec61918d2c8333315c0abc1ab0fb2199c031815717de066479941ab80da06ac66a437f80da31f20d5c06d18fa01540d5431f8c2a1cc2182d30125fa07e60fc987685ef629c6b642dd80c6352212ec32b180d09461918bea836b122c1ed419992f6246c0cc41ab80da2f520ccc44720d1052e0ac81f10b5d049e1a183df024d03d698281c080db0ebc03688dd078e03d40a59367022a117470a8d4f184236dc0f3847b0bf9052e07a9367029606ac0da845d022a3a840cc8d4a836b11747508e028357052c9b38663035611c41da41ab9b8a27346c0419983ce20942fe8d8e829706d407ac06d11ba0f1c07a9367022a052c0d581e71aea06646dc414b97ea3004750814b1859088e15c81e705ed07069dc8bfa836b01b41e3845d184906ae32e88dd00c637a40d58d7281eb03d40da84771e02273c0e081e726ce04541a1845111d63a846d382b91ac1070607a806d078e18320dac5f501eb03d43fd8f0113a223ec9b381150fc2247207ac46b00c606d46fb80f51b0106d603683c718b106ae23b80f4830b4ee46b6414b87be0c6a036c12d00d904ee78a84c2813b11b42388c0880db0ebc22e814b26ce027475088dd03ce04540368e5d1c1635ac6d885a31c5501b60f3813b00da38ca09dc13b03063534b8f8d9083073c0497c87b082974d9c08a809d1892117460f814b11ba31020a5cf0113ae246c3d8814a827735bc707846b01eb0f7c3e8409da6ce045409d988908a222ac45692fd122625c404e84c3022a03d42c781ab09364c740c183dd07d6198434585f90c0e06d207ad70508d20614b83970f022a1ec424d822307ba1994b3f8ee90fe617e455c81e1013e03d20dac77703c2029c68941ab8f62364c4e08d4e82773a849b388dd08ba04ec6264199857211cc17b406da6ce) (q (ReplayFast.packedGroup 6 0x1401e81f91a920cdc6f941f983f22fecc5396411ad907e619b81f885b704ac2c0967d137a271c4848883066a58720fcc4711066217c62b8e6b03563354c5393131cc6187cb0c865923ce191416d81f8876b001474d8d1482af1e5c0ab84ab0a92142494f43ad800a394a059c44701650e1e2c082cc86ff4c14c544373800a34a21b8c0051c310dae0028d7886c70014668406d84fa01b21aec0bf0c6d0d3e0029880866b1f7c2a5854d06c616ca198c66926850c163b68d5e860300146de42ff800a3982177c0051c7d0b9646a950485bb02dc3e740c981923132166c4bf08190b0ea1d960b04050ab6b85945c85370724c35426b8bf2166a0cac4cd04ca0652104c2091c8d0876180821c84cb047c0928c2a8307032c6aa417d9b3219ec69e40b9909a230a055cd4b19f208e46e3400d82fa554a002c005017202ac5c8800501560034333818309ce2ef20c1c33d000a0cc400680ab000a060c59f8b7a83070c740068667015600140c1826501721a645c7844d04d509960c18005001a199c22382ee83070014055833716f627345c2400d800a060c00280ab001a0ebc22e8264830702ac5b1406b9c5e629c6ec4063a6024bf4035976f0b725ad200dc84709ca1e3a003c8251b5211cc7014005800a0c740028333059a001c3338063003625f4721401b800e006c23c866703050916c538e628037001c0318005059a37043ec83331b4d001e0028333000a06ac64780070036198c00281ab196611b40c1c3b500c5001e00281830356323c659846d00c6112c00382cd0baa280c48c812b129e331418f83ef199506ae1d680d5096d060e002831d0306018c00282cd1b5a395414283331c4d060e002831d0305066623a846f1c01060e002833300c60b340c1819906b21aa430092870e3a390a0ccc1830cce018c16681991c8615f414d868c8333018c0c182cd058606646f94183830626a4166818300c6112c1d78cd501765cfa003c0071935060e0d583270306396416681831c4e091472a41ab83560ccc00241ab830639640c182cd00c619946d68e27003239520c1c2ad000a0ccc16681831c8e12046e24183859a018c0c181ab1b4e25a472141ab8cca112c0d582dc858715dc16142dd99aa32cc1c08c8e830719941668063000a001c22882dd08ba0b941c08e1d0306101a172c8dd06150b763328da71c860d3c46e83b8859b0cdc00242c388a2640a0d5c44b0355018e0028337000a0ccc031427f819e1cca031c063000a035c232820102621b5412080cf04fd0346076810480c730cc62b80d100c6199c273426b8af60dc2031c2ad00c60ebc17a8bc680c7001404e826b01e2117446e83ad065e03542bd865100c509ae5e3826b17ad034662b8eb7000a001c5ea4063800a001c223835901a20c740318c4f184230045f386af0f620bfc48840638cc60b0c300868712de25ec97e891b00c61afc9bc8bda858730740c18c3e855b0c74002405f806a017a125c46d05f905a633481688413170428c420588e61f9a0eecdcb096906ce00182e4830311bc0d941159dca1a12073c6b701cd006e1ac801a819f033c16140ab834e02aa036c4f70495019e21b806680c730d42238927184d001e18e8114800b001c19e81811afa0604003806d000a3e3c63e866700c63ccc4b893050c96139c5f741819e5e082400280071f1e315c00380051f1e018c1938dc9138a238460b8c07151e08e419c8bea82af17e4449407d80fa4e5a09dc7430a7500160028d6d000e00140ab81810cce018c16e877d0fbe59f44de89c7240204ec4a788571ae61a2c6c0855d082506060028d7d0ef20604031877d0fbe15ec3b192d68303001416e415780da001463e4109909a0762002c007067a001c031810907ba0fec20280051c3a398c6f98d2d089e0d0c3ef876d0472247a002c063000e042420280050efa055c6f283270559055e003840507f61de42fc85fb02ae06043b287df09524baa0c0c77900c61fdc67a8de90d32373c293825f0bd9055e19380068213001c03180050bf20774053806d064e07840848cd51cc607a42fd8df31b8239ac227967d057211e40c581568213001400381dd014e04241938063059a081419c832d03020ab66d98d1d057215620c0c7790bf21fdc0c08cef055a3782166c00702120c9c03180050bf207743bc877d014e01b42fd820506720cb4166844f066a194c18281e906ba11e43b287df037a49f21aecce90eca628219ac44f0efa63346db8d2303d21b1c23c81bd24310b363bc87f719ea37a4156c6533141081600285f9000e077405381e10212117c193806300da1a0c42e8339208e0cb4b4e827118d633a43ac8d3083bb001c084800500c6157c3b3877d0ef208146f281dd07ba10141968d1d04720d720eec00500c601b400381090abe1d9c3be8779040a077426d85f9064e0ab419c832d0e92194c1298d1c855b15ec3b387dd097a266c6d942058c0e377c3ef91f483bb18047254157a7a63872084c2ad02ae311c0848e6282af08140ee8005000e181c16698a7066a0fec2028156866b1cec0c5833902ad0b36c538c3c855b0774003806d06720b32102c0051e5e0daa0eec0631e5e305a09cc79b0559001600280073062018c003877d00da04e419c8779065a077418286670c26398c696876d04720812182ccd50f3633143b282058fbe) (ReplayFast.packedGroup 6 0x9c429f81d903c60a1c1d195df2fa20d521d1c5352b520e8a143c53f08c214a4c3582950e86201cc72839484e30cdc199804704ce00f413e886703563b94230831d065e03b427286510ade54e405f82e705c20c34143827128325f6c4c683c90d1109f619b833310ce09f218fc76307c10c3623d8481108a104a14ac0d52c1d09f619b832f0be9099e19980a7014a0cdc0e3c8670be9051606785e7008e05140f08333065e0cdc43385fa828b011c067818901b2027c06a8145007a0cdc0a19793049a28b4a524047866e011a0bfc76307f5011e01e832f063a0fe4bed832f066600f40e381cf06e6075c433827d0bea0a542918047020a5454041951b04cd011e199803d10ce0cbc0e381d704fa17d40bf83f906e60a5429481d5019e03b407f80472c1e201a13ec32f063a0ccc01e83f9038e07540bf81cf16ce0dcc0eb886705d20b9c126824f06ee041413f81f12a36161413e81b30c7a191432685890c4a135c249842b0a6a1b0c186884a838f0ccc01e886707f20c74197817f019e0c7c0e581c72d3a06ac426837308a203b407f827f100e07c44b2827d90ce5ff402381b3049e124c9ec95d2808f5ff4230839909ce011c3a1893105e210c4bcb834f2472498413e90c488a30ccc433803d08c20cbc067810505ce17d414a85310dd21b9c299839900fe201a18fc03d019e0c7c076810108a10c7e1998867065e0c7c05385f4863f00f41fc832f03560ccc433817f019e0c7c27085310dd2132c29945318e864f64b8c44e788c21b92270c31f0a72132e27284518a7e076a18fc749098a4b5496e91712176144c2dc854a828311442a5814109ce1d8c237803e82ff033c2f680d902fe062413381cf039619dc01e832f066e0cccb0788670bea0c7c27084cb0a62251c97787730e86639444245ed819e17b401e832f066e0c7419983f9125a219c2fd81db0d0214fa2fdc61b0beb1d2426291f08bdb033c2f3c2251e8200f22b3cf2b2a350e8e2b3837285f700149e740a390c60a54209847b081a0a1424d409589ba0bec1e9400187461f1c0518805000226d446a80948bab19cc34f86968b87237409c45a98cd6059c2d44005800a5d122dec005188516e600287368b6f001436240c7800a031a2ccc0050b3111060028440898b001426245b3800a62d22d7c005313d168e0028b948b3f0014be4459b800a5a2a2c7c0052f05161e00296488b07001469c457d800a322a2bdc005166d15de0028d948aeb00146fe455f800a386a2aec005175d156e0028e2c8ab3001471a4557800a39a22a5c005197115260028bd08a8f00146514527800a32ba273c0051c4913760028e3c89b700145c644c9800a378a261c005177512f60028b50897300145dc44b5800a3542259c00518f112c60028d5c895f00145b544ab800a347a24dc00519cd120e0028cda89030014634447b800a343223bc00517ed11ce0028c2e88cb001462a4451800a30e221cc0051825109e0028d2a882700145f4440d800a349a203c0051a2910160028c0287f700146dd43ef800a368a1f5c00518a10f860028e5e87ab001473843d3800a39021e3c0051af505060028e50826b5b8c0a081350c3e033410d822503b50efe00287d3018d0ee620884b9008a44921c3c61d2bbd0e0642f962710b90d6e42a93be868719bc5b380f112561a6a19ac6750cbe1a6c1d7885e866319b42c342f7800a314a16dd04f235214548d2426b8cb6527a122c579260d07e60f382da827f04e4177406380c6244209cc03d024f049c0fc83af0272332c6268de903d211bc5728e6b1dfa17f46db413985960ebc3398449027e094417b826b048a0c8c36c813884d7079c22480bb048a323c1358cd4848b1b6412242f78ce61e8477e86d90176079c2fe83c684a3326c1288ae51be5094677e971f1b1504fe60b813f182e315c17b8c072c362f5423787650892598c1f5825085ef1d9423686a72b6a3094489963b135e2f5412ec1e906b504fe33988552cbe1b6451185f9188e0e1c61e412783f2049c7978c4c824f0974b0d963b03f211240f5813f03ce049c6fb8dc51c42399415c83df0686588c1c0412783f20974b1d813f03d60bdcb1d8b6702ba049cb558e0c85ef58ec3048dce827f112462c8c17027e309212ec1f91e5e0972122cae5048904e663583eb027109ae0de84ae84bb07e462c8c1717aa09ac603825d10be0efc128425d982e0974135c1e908e219c436c8c471fb60fac1ad8beb0676315a0fcc1f9066209ac7378c4d000a39a433998a70db2396a135c26b007b001401e426b83f20cc41358335077219cc1e986730db20c7417b43d38db2629c1428db287733604142831d1b890cd65fd8c59066a06ac5ea43358ce611bc36c8c471fb60fac1978bea84d70cc40fc833504d60ebc0d58d80870323c4554426b870219cc36c83b91afa09ac6b643c79b8236cc135d65f0fbe09aa1dcc6730db2629c19b8e628703335c73b833b1a620b5433886d91cc90cd662b833717f50cc660b8d49066e0cd46f941f9906607e43d0885f07720cc462680051cd2629ca2d8e5a866307e41dc8331000a20cc3d0885f070235e4142831d1b790e06334844707020f1cc53831d28b635b21e3d8a728b636ca198cbfb088e0cc418e8c06877f0014629847107d63f6ca2d8c46877307e460b83359a920a1418e8d8a83f3))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc0fccc330b5238e20d5c39b1965046e6cf84791955036605d844d0932598c48988ad1e0a046a030c9a326f65c8a023c6430c82118410c878f081e211ca0884e3041d006e321864108c2033c17080ff0dda006ca5f40298052011c9e581ab03f20b5423080610052090406c8337065e033c20b843b0a66130414a84e502764e54403853f073110ee37489b32206504220bc53b0a72577c272853f03c6076c1fc884d100e55c41cc41f986660cdc0308047080e593c1208139035638e47188ddb186607e4659440786520cd216ac04700c20cdc199828586521be2107c13b05e228b4883413babbe093c09d41f98cd607e2046d5a92f7a14e2030c337066601847218029008e023421d8285063a03640148061066e083a142c061066e011cb278c56811b023403080472c9e00a406c8337063a315c318820f86fa105c66a408d80c2011cb2780290482036419b831d066604e46f988dd088e0df40468cc3080e3112046c32f063a0ccc19b80d9048200a403080472c9e04e446e8df3011a0df4107815710de078c1ee8fda841f0cbc19b8748811b392468b8cbb05aa30ea030c047065e0cccb278061041e30cc046872b1a21083e107802900c2090406c8284882f112c203c49d1222244c98088ad00dd0a16237844d0af21d8ca629663138a0f7444081e30f5e21bc3938156841f0184b27813f065e0ccc107828517861cac22685790ec65332142c32f027e018419b828485eb1a7419b833310bd0a162e2808c841f31841428bca80c3593c01480d9063a0ccc09f806119520bd464240618e8a3674614841708f21d8c4de89cb0b224c04030406f88de41349958061817e045c10781048033344c6838d1b18c62f8c672866b003100a61998029066e390c1998029008e593c619806100de0a16395808d8af21d8c203406f866600a41978d108053018419b8047065e188c3a4824101b20c74046802900de34b2014c337008e593c199808d18ae112c0f3831d00c200a442f83af06fa0cbc30c82410b8a1274489891b115a4c147318e6b0b0219ac7f497630a9a18e2046c04700c2593c197831d011a1cac5f5828519d1023602383332c9e186409c86230482208419b80470c460184197874901b241648e98509237501be82c91d309fa14248e491bb2b52573c74d4061866e011c311964f063a018472a8c3d050a36b2030c333008e188c7134029808e188c19980291c4e0c7406c8241008e188c19b8333065e1d2430c964f034e04e441080612b5201ba014c0470c460904199832f066e036401495cf0e921864b2781a710421e643be854b25d2430c91b8e7d259100a63118749005101be3a4806e80c315548f891cf238641840308037011a2b7444342418482187c0234241848219640234241a796011a0a3c1472809036602381010206090419b833301b2217c34e861903ae074c0e6861f0ace24a42c4846109cd16263be854b2401159e31f95268a9704e443445318c7e553a28cd53b29050f86427964480bb0174b4e40d9808e19cc36c81010206029c120809f012e0cdc197831d06661d2406c96452cde075c0e985310a96020474081070a321df443483e123da0a248d7451986660cbc19b8241014e040c02386730db20364b3781d703a614c418e8097013e1d242a585190101152eb3495cf27be529435883e104e61ab2298c333008e0cdc06c966f039a074c0eb96450ce61b64120813908c2033c27345199d0228b41cb44e7813e025c11288070acd03660538101008e139c04f80970d2652fca4180cf108254ec06c884e89cf19cc05380970d3a1a6c30c8646841b1ac410644e1889611bcab943358c461b4a166c3d5092a315c5de8235059a187cb5442cd9be6593c6be865b1cc61604b3785f90c460b3472a4235adaa031a092cdf3024a31120b6c4710b2d04fe26587a1066a04fa0a3c097013e07340e98103020208d209fcea108ba3a9c1d7804716ce04b446e842f084a218c2d98779027e1384970814709ce100c262816c828f050c52d814709a242fc28692ac89cf1eb40f144e18392073c0e68391217e4e04956850f09ee4b9ca2a92c6866b237475087a10669082628c82091c75132e1d783ad1d421e8442f8343066910ee32f93ca882f192c614430b91ce105a0b4cea1075e05a4b0d845d06150c1e33a87f082d305a4b0d95311b6505a60b483af060e1e841cac85f06870d0c34e4307ac3636da0b4c3af060e031cb0d8dc50bfe16040b4961b08ba3662183d61b0cea07bc3d0963b08760ebc270858d1d423a9c5b388dd035612dc096842f084a10d4265865f27961bd40e782dd024e369a16ec30705ba0e52270d61b03d636ca265c6230d3a3a8442f44af8c3218c201cc1e70ec600e2249cea106c511de193830088a31154b4882d8880f2674bb1407db12201f479a43fb8ec61db469d43e199da3424c538be087931db45fc43a38e92055c203436789720a8e0d3859f0676069c2cf886705450d56191830085470f54197836b0eca61ba143c4af02ce120213ec86320c22b348c7427188ee10144e6847284cf0bdc797836a842b12c497884b484270e9c1f54145891603e4408880d05460d9c433413780a6135a01cc4590c96272c2c889bd00724c04115821313da0852023c3370666033c0238267007a09f443381ab026e118418e832f028a) (q (ReplayFast.packedGroup 6 0x185c688806b234a34642bc8d2c81b3103c0cf811b0c3a036409d814180d6344209dc749229e46a465081650b89036667c8bdf18be01ac22580d8823704ec0a08be118c2342408d8d0a82830f9c033413b97be33ec67e8c5f02370dec2d4406780ce112c06c8c5d0fea319206ccfcb2522244c1348d2080cf2f9c0338bc281a30404a5f85cd107d028e199832f066e00a4001831d2fb6028ca2d80d1081e18ac4c086b281a3185c3a4840f0d5a0b9c17480d881470cbc00180a301a20ccc014840f063a5f6c35680a300060ccc1978029063a5f6c207810301a2046c2958e810101046e3568e8101b34e0404040d18a5e5512051c333065e00a4207831d2fb6028c79a40c987e20fa470040a3865e000c18e97db066600a420780a305ce0ba404040a3811a418c04ac38727010236294954480cf1134948401b803600a40638ea708d211741978b67075e033c19b8333081e019cb27806b011a02fc06a829d103620dc064885f250502361998337075e0cbc22e8029018e006c035840f16ce03c400181052a32217c247406b87e20f9c681406780520ccc197845d081e0ebc19b85a32f89006e22e8b67075e033c199806701aa0a7440d801a80cf01ac046831d08ba0cbc07883af066e0ccc4318067020902361d7833706660e52035c02901e20ebc5b3845d00060cdc197831d06660684082945f0a4a15bcbf8801b841200ca001c337063a000c081810100364cc4a41806b05061c94a0d83a9010101ae00d93cb0666023401480c700060404a41964f02060cdc18e877f266219c439c8c3308b201ac4de89c72602220cc14811b1c5e32ac1228eb31c4624dc715406b88b2192c417806b0eb602042908820811b000c00d964f020600a419b832f063a023406386710e72025422598b30146127c48988ad260a4bdc08b8f230c96631441691a51be61d6c3ea958d08c23f3c04040a387e2112c0518913093a4eec2378c5c814722b479192f70372474204ac0a307e22f6c04a93ba8147127c04ac913260a08cc62b408d8006006c19b833305061b4a00dc003020600a419b832f063a0ccc00d845d0506168c431806721be476c24f8913089a4c14bf14067ab960fbc23d981f0ae9006e1998337063a015c00d83ef000a05fc543405786660cdc197831d081a11ec00283a6803700a419980030206040401e805700360cdc197831d00ce1374239852708b211e43b1864b012a272c4de867d10d6045c09093010ab63acc2ac8815011a47e40409523126902363b987e50dde16ea033c0030206040401e80570036529c48988ad063a00141f88101066e084c5918f05022e019ca5f9515007e17dc18f4067866e0c740028213007a0404081803f063e3ff43ea920900ea11847fe803f0faa1d6c2dd80670a4212b202bc461019e3f4c100831100ea52fa00dc029018d000e01480c7003600a419b832f063a0ccc02b8003022e0234051867127961ce4410986501a204ec1d7874902ae036209dc2f50145036606c982f070a3a6a06ccbe318c6341c06bc46f14050346ad494632821028e0468003022e015c00d8337065e0ccc05183dd070a03443a4827d084e11ec529841281a30cbc19b801b0e920ccc18e832f066e000c08b808d075e035c02b801b01460e140688e9b04de543ca3183bb0799035e23d8413000a280a068c3af00ae000c199831d065e0cdc014801b01460e141ee811701a256a42758e9b076a12ac23d84810c0a19ac14389e081a3023419983af065e0cdc00d80a307ba1d4c0a040a38e920a8c43384c524f5023606b8003019e015c06883108007015c2309647008e068c02b800300360d442308029066e0cbc199808d01461f943f18749081e540c74d83c5054a1b4c1d140a388c2006c0148337065e0c74199808d0fca16b43a4840f2a064f2c0a280a2811b0e641a6840e8007011c0d1800300ad01863a4815680071184014832f0666018400182e705be09341bb810504fe07c4ad7844280c3006c19b832f00c21a742fa406188c2006c0148337065e0ccc004840f10ce0d341de93cb073220843218a2d05d6020202bc029065e0ccc01e964f0ce21ce402b401b80520cbc199801b007a593c3388739018e015e0aa84110345011e0d88047035206dc8a94047a0ae06b4821401b88c2033c0148337065e0c74199801b10ce0d9c0238057020a023407683ff20c2479c8d98061226e06dc25c4061822e0e14503847b0826109c6718a0280af00a41998367066e219c19780bf01ae0b8417391b310ce103c22e830d140e3dd4be383b6808f00a4199801b06ce0cdc4338461065e0c7441183af008e02fc06b82e105ce0c345038f7523660edcbed40478cfa0d9c43381052366103c4288569128d006e0148337065e0ccc33893cb0d3a1b4c0638329075e0364272801b020a15a4023819f283a122cb3b81a2808f4f2c34e8337066619c4369801b065e1ce406c84e302760c74ad484e50052031c321863d08c2011c0d1840f069a12940da8399058a25441188056808f4f2c34e8337066619c4369801b065e1ce406c84e30276139423080cf0052018402382f100a626dc29d401b81aa006a030c32f066e19c439c93cb01b2138c09d831d2b520ccc36983af065200a4063964f05c2018408240d9928e5042030c431022e138c2b4885300c20f7406c81ab1c62) (ReplayFast.packedGroup 6 0x56e22984571a9105463b1876d19b904de2418f2f082504963849508823b50443e09442823706541328c0c822737cc08f812480031c34000410b8242132201fc03d075e000c46e80c71d420a8c0788ed11d420bbc2d7822f00fa042c1f585b3007d042e08580f11da23a8417785af045e0cac20288bb0b05042e179822f1d420bbc0788ed10b5e0d6446e8151026e056c08980c705e61134750811b1222244c97e8905115a4c14c64827104523c147f497632a5e042c08e86db0f92067c25a88970ec2174a0cfcec70f0e030c130415b85720daa09bc5af08ca130c2af83c707ce1f42089c8dd018e3a8417788dd045e03c476882f302a204dc226811b12264c14be7882f0db616cc13887c90236244c456891111ca08b417985af06b23c1408582fd0efe1e243c396f50b961e4443983e70676044a0a8cea103ce09c209bc44d0b5e3a844828911018e046e4e08214822721842079240821b112439040d990de134402481de80fb3a84001807d096200f406c8473045e11741d785590aea18241e940d980fa3a8400184b108ae4d9c1f79345137a0ebc22e83d3143215d203ec07d08da609c046c00306d501f69b38300807319b401c4075a4ee49b42a990ee80d70fc4721406780ae13ec8594057803600a428884f9213900a628a85130a35006e43b85e90a2e140495940198c7a5652001c029018e0064358806706660cbc014841100ae593c035801b00060cdc18e87eb00fa187403a808d04e65ddc00f801302a215ca046c7490fd61044c1782db1a3101d6a2d84110206040449d80750ade0234089407d8032019c199832f0052104402b867100d6006c0018337063a01f40818101127601d4a5f856f02261a6c046d41b108254641eb407d80fa019c02b964f066600a4197819f02aa1fac00c86b108220c742b99777305d01f603380572c9e0ccc014832f033e05543f580190d6210440018337063a1d2429786eb0ae65ddc79a401980ce0ccc19780290822015cb27806b0036000c19b831d00321d2429787432e96187430b8713018e0f5c0cf815b00f900660338333065e00a420880572c9e000c08d8137018e1fac00c8535011a03648d091a3209e1634086401986660cbc014806700ae031c3f5831d066e000c00d806b2c9e046c20895a9035a187430880192e9206ac2a182a6803360bc16d80191a2d06b63f5841102aa067c2b990630bc6056c12c41ab865e0c74ad4802900ae031c199800300d6593c033811b082219c44b3974908560a9c2b886bb0d8603b417484ed20c618740cfc155077104de199832f0052000c00d80572c9e019c08d813682775d2415341378822031c09b87eb0c3a185c0aa84d702b615ca09bc411018e571c26784d30fd615cc308815a8237040c08980490a56134a03ac5252a3e01d41eb80ad0bc6056a089c0c70fd6104483240d9818e1fac20891a8811b0554462843f224e44bc81c9129006e1c049f5828b1302448a033c0d900ce02341708080811b0ccc19b806b02760364033808c81ab455c0cf905a819f13ac272862a811b217c10c8f611e92153c7a9406780ae000c04a8057000604ec349806b069a118401483370666019c06a82e1011a0e642d39570811b5204252802a80cf036409d8461066e0c7417882c502261c640898003102e000c089810501da019c2f0851d2ed5019e02b810501da01ac09b811307860cbc001813b011a3a6c00d94bb01b211841788029018e046c338964f019e0cdc18e83330ad619340d5802d12a21614437861700cd06ae44285a731f9044e06c846105e210f4218832f000604ec0148057066e0ccc366869300d60d34338801b063a044c42f419f835244c20bfd155035244ba0b5c7a90f46475a089c8530226041449d95190369044e076893f0aca06d432b85db0226067206cc2e900d60d342308057000600a406c861d0c2205acae394e5073105ae17182ed066e0ccc09d806b08c25dfc252885e81b30b8c1768337066604ec366806b069a118451680d902d65dfc221416b82760cdc03583330916217a0a2c14523161b7c8be41458dc61b848df413b826e01ac1a6846100ae0cdc18e82cb28b6510c4ef864302760b8c1748931145a1294a1083b70886509406c8033077a20fc8e1918f22be467c90081010dbe0eac830413b80ae510ca2d800323f2476c2a785532386437c410851d01fe52fa033c0671a2104de08d806b00ae593c00d800300520cdc197831d066604dc8d986710289046e00d8337065e0c74199811b0275051642f834d08c2122c2d086c310260a7c420824f30aa21ec1c985ab30ca5074c0c413b9a2202ec1d38d2c826f01ac1a6846100060cdc174956d072616ac516411b87ba01ac1a6846100ae19c4b27801b00520cdc197831d0666031c1f88e43186632cc6d384590ec605ac07c8e471046122c2d0821905d65e840d9881105c6137cb9140f98cda4d0a06cd5df07321bbc09b40a3a07640fc283904080af028c035803d069a006c0148337065e0c74199886706ce5f1c7ba91b300ae03641dd950f15260bac07c81052f7a09f206cc333066e219c0518a0705ce0ba48ed90df0aa647e2051c003066e0cbc199810310ce17d48ed90df0a5615448e1406b80d60cbc01483330b460cdc20797d280d700a4063801b00060cdc197831d0666593c051840f01b2))) (q (ReplayFast.packedGroup 6 0x115c41789c511c22a3c11b81e908f226f44828341090a3d8422d87ab0efe19f4bcb988710a612a412994c701810cce102834706921b02198c603105d0cbeb26982a86530cf4177431fab525854ae581fa863b271c44189bd25fa0c743d5878508ca60a4261431d89025ae4213431988ee0bba17fc2eb0f5d0bde3b882f684cf099c17f43138eda0daa133c03d2a3a000c133431187de1664b46430d86d62b941b1421f84d200f41fa86ab10ba19e440985a083c7116422b8bfa831b07640f181fb01ca4fcc49194ef0209054e0b8979902a5048609084508293122420f85d10c76087c986818d01fe05220e8c619024d02160e8808503ae12a434e428f83a202140eb96cc83a30124053808503ae072e06893ca8093074404280a703ae01240e5874902f6074404280a703ae012413ec27d05c20b9c8e8427da3720a548db417ba3ba46ec13e91d2809301240bd41cb810a072c0eb81d1279618f434e828f044a03a417a43018d3a0bd63dc948285e3215451142ed8ce215b2148d53b01d2520a147d51b2aa610220e3c19f2a6d021604283f90079021604284010079021604280a70656071a042c2ef03ae0dcc05395cb07ba0214180844d06e2097c0a9891711b20a441478727046e5a3c14a9194812713bc04940438a1a010a175c72b00850ba6287804285cf142c02142e38a12010a170c5070085021e043804285bf144c02142db8a06010a16bc50100850b5627f8042859713f402142c589f6010a153c4f700850a9627a8042854713cc021429f89e2010a14ec51700850a5e28a8042852b1444021427b8e52010a093c495024d056e1fa815a800309ec0004177889e05da08dc11b09990676294819c8527069c3f5428b892a04e2092c065024900fe1a1803e800f5d54003416982d201f2143c065024a233c4ca82f90e121d3c3c641bd88ae06f211ec22704790a0e227829284ff21540f2427d8a0a010a138c1930b364cec137c23307a909a6001833e84cb182c02142619c8611341f3847525e24a444898e6b260a63141308c5704ca1db46be4265ac9e0f52130c3d51646108c7314259afa20e44ab69111034909463bc927925ca42e492b828102a10676063861f274105363b1814c825734245f0812b19d901c603897f329aa0672127c1e30346031a056c017003e02b2126c7230e2e07ea0abc1570a76010a030c061008509162bc80428483010c3158156847701ac69642319be60fb4721422f8aa63e8a116c1391c85028e02180a327163a1a10cc4e32e321c440fd408f8026005c77c819c806f00dc36b850f011d046e0d3811a823f047c0908d42842b11bc45442138bfe38c20a0c141019217cc5d2414182822db2044c0890085006e29c801b0085083e9c0959903f5080640790eb0a9e43b20fdc53503e3231402141e78a5a010a0efc4bf008507761899828837713649f8412d825a18ba050c41d048d00d616b82d9006a0aec0dd40438006359c0508cbd00862cfc71340a18086389c1d6961b1b5a132c0508e548087010c1938dac80870eb40ee84cb197a010c72c96b90662273c61e93052c9e4ee46b341dd867a3952021c3af03ba010c71341dd83ce000c6b383ad2d4230f40ee81de8087000c6b3876d197a0eb423798271caa3bf40cd8dad008630f20f3ccbd075a215442c8e550e8a389a0efd8311ca907760fb93651b5906e616181b588224d1a051c0a3036a450428a9142836b143c28491468217042c25e84db02561572085c5bd021610e20d9c471021905ee269990909a1056e1a6847f09d104460ac81da8123116c088407984761f6c3b580788047056c2208023012258f460b844102b6008c42d8de503be2e42011c44110d2056c0d9867503ba05ecb0d80230c5e305a0d9c86902b621e40dc8c170882593c6a4870f1392246c0d989c11b1506ce195815b83663a8443c8df3088206d4b50964f1bee056c07c81fa836b06cc6f98c1701222e4422c8de5305222d44e4864a836721a40d981b510f106ce1d78ea110d237dc23881b283bf0554c0b40918882077c0f38df703e2216c0488df283f70c9c6c5409182f621e422085791bbe02441938c170662362a0f8c44103be1a743118ddf0af20cf40d841e7903e60c43118df30af2377a0efc32702f621e40018d8b067a35242208df30eb21d946fb881f0c460ce46ef8779032a1d2439592d082f73a840bd81f50b8621a2011c1f51bca21a40aa8b9116460f8c001802283bb11c42368df70f2a362a0dccde510d211042378a0302422e440fa844d024e19bc30c80192cbe37dc79b84e111563c140fd85932fc647420dac46f03670e9c6f940239b1621a42208d490046305c1ae94588047362c4348d4908da379422081f5036621e40da8b91024e062c30c978104a20f841ee8df70fe6008a0dacd8b08da048450141b39bca21a4220963b172206cc591833b0fd506ce6f28869305622d44e488ad122637cca5393bb268a06546c583191a9106c66f987df1cc503ee33680fa80cf08bc19b951d018e0774314806710c20d3c40d92e280cf118c117882329161244033932f03422ddc3a683ff22fe1d5c14b4193889a115c2584067a91601dca03405784be064c47e83b28053069c0fa811f0e59006e00d80570052019c84d41ad8ec638720d5ce772c6638720cfc6b5111d065668e87df19e9) (q (ReplayFast.packedGroup 6 0x8fc3af85d684e3001401c87a101e209be42f807c827f1e841d7813f007f00fc0dbc03910bd04fe0db83af02fa04fc3d08ea7084a10bc22e80f116ce00e49b3826904de041415782a914b60e44104881b07c646c20bec7a1000a11740788b6700724d9c13480a902fa041401e826f8006099e0478b7701b506de1d780050d9600e43d0885e823f00e4619411387921d9c5fd410b8072000c3b18304819f00e41348403000a000c0f684630cb609ac839951d0ba25a4cb54837901fe033c366885f10d615bc8bf8847088501169c2810b0112011400181b7023e0cecbdf8112836f022402282450676044a085c1b7099e1ac42688013064a069c0858247048a044c42d833b0656011420882731135047e08f8bfa848f0c9482a41b7834e05549c28325099e1ac412381b702260cf49d087c309a2004c19d832b008a5184208889a836f091485881b703520b6c8b692cf2f164aea132d2cd256a5e2c8b44247864a57949c293a100f20224022833b0226087e12291d280f301e485b41b7836e010c14e82df22824e848a3417b884a4e4206cc1df2379011e1238003000a00e406c80c70cb2087c34e826502f6133c37b886f064a3b7c02383f707823a6c66f8f2f17d505ee123800500721a740bd82658f82217c3a4848b10260fdc1509390848f0014349824723b60994170810123e24fbc03e4265a3b60b8c8304247800a1a4c32c824684a73a6c0d9cd3119be06cc6884247a386476c9d0832523e20a5c8304237864a05ea06cc0050cb218641fc8f41031603640f080a5044a1a740749483292a05ee13e817a8347068c11b91bb053e472211bc2e1058a46d210fc65b0009081ea2483c514d508161fc834d03b21f5c05284250ff9068e8e291b7054a474a091c2b3024617c20cbd39931f5064e30b81a282fb185c39a415ba5364ae415390ae8293428414f90ac826f58b43a541258c324d3a08acd030ff634c207cc74f024a1c2417c899881d73df41eb40e79c2e1af40c740cd8c4617ba01ec0050f4200e419a813e8073039c066876508ae00e415c80eb1d420014a6289c511c25a3401e80bf2c0a03e49d7877f0f5611e45ea40f997aa1d6462c40cd867a000c3bc80e71d4200e40028c7d0ec603340f180f91b0221648fc40cd800a117c839810301fe5a84075833d00061de419c83272d265aa425184a9019a1e4c3a49419032d03ae001833919be00e415c8003000a03acb50833d067205441238bea81d7000c19e833902a2039c7508039000a03ac129845705725a3405f9605022a1d643b88bec822b00f45e140eb80060ce466f40cd819a0014b1381ed06720c9c001832d2ab20b241c540e7867a00e400280e705721db422b93b9138a238401e82d9017e581462b40e7867a000c6be40c18e3615a42768091ab62041203ec83f288500e619e83271b8201f419380050122301c42c8dc5070611f401c4091864e001403e80031a7a1d9422b838310b2371419c8ce9094e41ccb1380bf01fe4ee41ab89c50efe238444086710d9203042ca8d8a80fb0c9c002807d2d26301a03ec327067a370403e8dc5000634f43b28457070600141ab877f28861bb43bc90fe80fb023419e8339000a0c9c001877907f6024430b87491b8201f48f44091864e0e0c193833d000600141fd96a1067233a469e8c071b6e032c141817d0d56362a046c69d000901f61758ce880f3429c2a9903080cf1db46c0406384ca0224452403d88aa5afa01dc623279604a4369402180c62702002c08d0eda008401d803d00ce039c03c8005150d01e601e803b00ce039c010800306560c341ea40678042019c13789c912360f5403e808d089212541b38fcb06c5019e0638267011a008424a832b06ce0cbc033876d05f5019e195808d004200ec01e814906361012010c00306d6000c19485b307aa00f401d8457105e27144708021022a0bdc18c40218632000c19485b304ce115c41789c511c20f5403e803d00760d342c682f3151e5a3411b80210b320ce422d83f50926024409b838d08f21eac0ad831d0efe2534a0e402186520f5403e80210926149a010c03d08c6000c19485b304ce115c41789c511c20f54547823705e6031c4e1894b00760d343ac802106720fd40488393022e1f54b78821f0aad00861a6826907a60fdc0108393040e0e4201dc03d000600ec03c8193040a12c4293876d27724d9c03e89c507de0f5447082b905b216640758066840b01e401e8003040a09c425985470b6e4ee41f3833b0646271406383d50afa23843b886370d4a1522138c20500fa0f5419d858e840b000c10283d50656161c18993ce840b01f43b1859b279d01e601d808d00f2081417783d508f2609a103c1170faa5bc42ac4205811a01e415c82f3007600f4001833b08ae27342ba847b0eda4ee44de89c511ca238410285b106220b6406e877f08c602fc41f820680f30234105803b00f20cec195849b07de00142bb825f87ca043203cc355007601e417740c1848a0bfa03cc03b0006082c2c782708077099c001833908ee0cf41ea85b3092611e4060803b090612d41e3825f0f0a5ae407c830b13a500ee22b82b908f207a4129875927720a644c984270af6157c03c89bd0f5600ec47282bf120a1e0c199425391c227149dc40c180060dac001832706720cf42d98779007a0dcc23b82b907aa) (ReplayFast.packedGroup 6 0x31c01e800500ae188c30f807d0e92001c04781fa80fb00e400b8269018e015c03e978f0072005c13480c7000a00f402b8623000602a433880f32d260272054c0c7007a015c00b803904d201f400286231efa1d24003861f011e000c348869301e6027411a82c320c605440ca87792c1a027e95590bd05c64b5a04ec105018258c203ec0050c4600e40ec978b29da19c4079871b274609ba00bc007018e001401e80570c46187c04780030f420cac03e831f03f6022c42a87b90f7e1a4c004881b002e027c0ec978b28ae248c35898e527e6063412b96ef29de027204fc0c7007a001402b86230c3e1e8403e8007011e07ec04588550d26002400b881b0f7e1ee4348832b063e000c01681050ae2151406d82350586583404ed063032a02a497691f724be03e488e402d80f603a42b1853f005a04c40a540179036001c01c801700262134c7984ed03b26394025813d02860414145854b29de0824813408f89a221bc084408b800a000cb49944301821f0c41f8a092dc101f600280c700ae188c01e87c10f6e022c26a807c811700143db811c80e31b7437192948083460465b80412119019682282431182231c98b888d0116412483a909912ee420202ed16b215a4adc927806d2531016e02d928d0596425202dc2e30291015e01e8005018e001c0f0824f021e069403f80570d3a1f0400d4057818e00f402b80050cb600e4b37405783c2001c127810f034a01dc00180e5020900fe01c803e807b031c01c803d007f09a400286190da604a4b22403d800a186434e95310f721f0401e824f02ae05bc437403d800a1864298866f2ef900a60f0824f02ae043c45f400780720014014970f007a0cec00380c7095e5c1c20481010249001e01c805b007a116401493672e1e0cec1d78007034e103c0a0803f092e469448988ad260a5f8c826403f807200f419d800500525c3c0d38141081e54c433a805b03ea4d9c001805d011e0194038803f0eb6015a038cf8b00e1023e08d815510d244f2038c541072e441c3b7405d807200f419d800500525c3c0d38141081e54c4001877d153a0174032803f1dbe1a8c0c94065807a0cec00280292e1e00e4207953100b607d433a800301fe552c110930d085e620cc3c405d800a00f4014953100062a7401c833b2e1e05042078103064200fa01ec065018e016c01e80292e1e00e49b383af000e000c02e8e4280cb2374014405d9afa1f441f38e1c8053117401440579ac2369c71880cb013900a60028029060e4d9c01c805d06760ebc03280710c46031c0a08d111c0238e47238da700ae38c2038c08f00b90196014805d075e00e49b380070006016c002833b060e01c431180651445026640d80331d3602a2038c0c702822c8c3e88d6c80bb00f41d781ab0f8900a622e8b67013e031c01e805d00b600e40d08071013237cc118802880e301c401c805d26ce09a41578eaa813301c401c805d26ce09a475580050cea0404154809914b6088412c409f896e01c601c805d0012016c0fa803d000a19d40f7800301fe1fe4ad8954b04424c34369842f09121bd413386d9039e01c432f82dc80e307d4116405d80b607d40028675000603c4aa5930d091201c4133805b03ea000c03895b1020602b4002867501e24c3421a82212a9607bc9b3833b08620174244842f007207acaf2809f2716514c28c865f0d621fa437a82dd2ab2418c09580a2813f01c400281eb2bca016c0fa80032b62040c0789407007219d49868489015a082421a82212a9607bc9b3833b0862017440d820f03f6056c3e0869d0fd21bd4058825901461df42a5812b01c64302038c0050cea03c49868431067601c40828147013e18fc05e821c815b001433a80f1261a122421782212a960cec02d81f5000602b408184bb0b7e01c4c3a828a815b001433a80f1261a1224aa5805b03ea000c08280ad03d6099a056c05b03ea000c00280f1020a56c40568675261a122421782212a960cec01c95e502ae09043f486f526ee0a2a056c0050cea03c49868489085e0884aa5833b00b607d401c87c10d361a7432c87e90dea18ac073828a80e3552c08280ad00e1027615c812080b70014001809d17f604b402d409d875e00f404e8c57000a06dc365409d800a04b404e40a9822a348a04ec45d075e4d9c08f809d067602a45fe825f17b502a619d8beb023e000c07a80a9135d03d61f28c2481c70a041659248816349cc84382cb24d5019e698806707e24f3a057c499015303d4489408f800a1a74032c7b913b1016e1d78039000a00f402d8c56807b0ebc01e403f901e08bc100403d807a0014063845d01e205a409f8675007e0194057808f0cbe38841f3876700aa098c62c80bf1285023e0028b67007a00fc04787a126ce09c4a0d94790cea00e436980f104d207bc18380a902fa4fcc26b865b0eaa08643cf40af80ca000c6c04065807e00f4063845d027e05a4001878500ca27a40578d730e8210540ba40af800611740328d54807f1e8401f4065807200143d086d3007a031c22e813f26ce09a413c81690416112400583e710e21d9c02a8065184a00fca8e862a80cb1e8401c800501521be40a786691c25002e22482b90f0a11b4776891112264bf44728a1926ae20e49bc80af04961c3431a80650452541447588cd119e1f2c44a80e3001602c41a5826305a6)))) (q (q (ReplayFast.packedGroup 6 0x4600280c70002004c008802b03a1004e00880a5000a00e401396a9027100460088005067600e4369401186460cec00286230c32000c01c8007196638e46b08e431c8e369c3358767048a266a000c023018e000400980050c32001c001801100ca0a2c22684030ec61db46b98cdf1aaa31f46be846b0cd60cac0a98d3c80cb00e400180618eda3582008c0050c32187c0e786230bf200e403080651866000c01c806503c60044201881d0a960e7a008c03900da344401c80031ac219ac01c8003000a032c0cc80d31c022bd471881710b0201bc1958da705725a3400888db01ba254c16080a880df1de43a48e4305d645ba036c0391c7101961ee8003089a11bc03284971222244c98088ad1fd2060ca6d87d11ae50196001846f089a02ba030c3dd00a2001c652846b279d014600380391965012600380050c3e331401c800303a22f2c63996ab1925008e06380010026075c002861f0c46001c01c823508121df4158881d0046012443c92d725ca0a5c85e40498026031c00286230c3200040ea8039046a102419d81d70c3e167404f865b094211140fa83dd000611bc24c8913260a0124c54870e80930b3407740238026031c00286230c3200040ea8039046a102419d81d70c3e167404f865b094211140fa83dd000606b43fb801508d612641bf8912802b0b343b68d7080270014b5480c70026005400285311dc600e420387b92fb1005600280130cde00041ee80c7000e00e40019531004601243bc86d300a202941588403002a055c4c3877d10de57940ed810502ba53b406e856910a611a4030887910d25d7c24c4061a5ae4b9414a92de80a3001401c86d32c8a04a41344049800a1a741ee803900060122011c0050d3a0f7401c80030046012619d832b051e597c3e097dd02ae3e2c12940418eda3362011c3dd000e00e4001810b029a044c226849f1222244c98088ad00de029402440158046005416a82db2169005684f829d257d004e00080c7002a004a011d0b725b60b5c96140179bb630cc6d382231ac1004e0028013014a0ac40ab801b125e1e62009c039000e0014042869d0026005c26881570f82018200bc92f000900560008005018e00e4053869d002e00540ab87c10045005600a8005014e000c7c586e90036534c01d82f1013100ee01c8005004700ec13440158072001c00280a70d3a004c74b84c12936055a009c015002621340ed853f0811005e00080c7000e1cbc01180b9002d008e063800108060a2c397833b0072131c37986ef0a96007608591f4802f3a5c0024001800a031c0038003002e029400080230c464bcc0f0810f109a069400e80772d520582011c001018e005c05280050082019402882352d26000c19d80a51efa0014032800700a201b403f80710392045c32d861f011e00241918691005a008a03fd62d026e2a92011c09f015a041405f8003004601fc12291a48047027c001877923ee008c055926e813f1df400187790072042c434809e815b38740d880b31be5008e001844d0ef201fc0118d5506623662011c77d07be0e94011917280ff06b41ef87f680e3196c0ec84a129da514c21286712d261c6c429838080db213409e81d880cb001c0f0824f00fe0612028c0a506760014001877900a219c402180c1271613b438f81e500665cc40d54051800e0014052861f011e00247be80030d221a4c021938b09da0ad435e818d00a200b404e4043802603b404e40418082001c06380050002005c05280430c3e023c19d800303f60aac09b805d0d221a4c3a8806502160534089828b072e045c06b4065814a07ec19d87510072217c15580030ef201b442991070a960192036c00306761de47b080a503f61d4415580092aaa1ad40368249072e04cc2c586570a8a15940b0406d80061de401c854b015a4b5a032c05b25ad017683091c3054e473a020c005046a001c0638001002e0294021861f011e0cec13c800303f60aac15081372e821d4407181c9015a4604020805d00e201941b29167210249a4931806d2475038e0fd875100065d04056918102b603f40d6810b0fee256c1ef9270815b016c12281b080570cec32d80390055010e00080c7002e0294002800703c2093c08781a500ee4cc2000c0c7000a186434e80c7000a186449780c7002e00e419d885f00061de419180a501c6001430c81e10312093c2e080e501e221bc05893630002010c85a909305ce42da021c04325420a74951404385d2010c96d400189b247dc0ae833b05561d4438a800104ca02b485440f1802e0cec06380050072101a073d5df0a3e0ad2072c24f04ee17ac05885370a661cf402985d4816321bc05840e3800a1864b5480050c32093c08b80d1800e000c085814d01ae044a058c0b1213e42d41519092816302c495082d7251502c602182a7257d02b60219294800302ac056907b20d6000485e40ad85c60b7c95040aba10a0b8c932407d849e21bc0ab4057ad52001201ec1cb0009005e063803d002e015c08080050602015c080800500fa02a633894bf0ade1ee434d407d800a040c0e994590c3e073419595cb012e029c080803900060f64276953b04fe1ac4c7295ff020e0e5c093854b041202ac94091770742497a02bc0a7000a00e4134874900ae187c19281a307b20344a2194f310bd015e0538039000a0344b374017802e) (q (ReplayFast.packedGroup 6 0x35843b285c10002001471893611bb6004ca578c33014207e2009c011007238c42c08001042600340018d6108ae059c33581e9000a03fc00989bd2989004e4a989090b9e14f40dd4011800254ac45c93050466003600080390006390c6be84192a550006063800100220034009801500ae001400180190206055c02780db004a005c0c595310221005e02b8015000a006407f8103000650ec0ab804f003a121c00b832b01b602d40f9801b0a621a7401c846710be59bc32488230ce619640cb8275003d0076002869d0072008a00cc01500ae0014001801d004e04040ab801b1ef256a400c86710db21df400fc28b0072152c00f40198032062ca9881e11186081c2684027800a1a7401c801d00470bd4134401d865603cc08280a7007e00f200bc005020659040144015800a1a743e0803b0e91004e00280c70c32187c311800d002200040098017002a1e640114015818e0004008800d0026005c0028619005a0a2c0c380150c3e188c00e81fb0116027a00ec0050c32187c3118039055a4e2c2a58026802f001430c802d0516073c0e48187002a187c31180390006551400b81fb01463df4a29812b0d6209548314017800a187c31184cf0de64e1430c828b0072000c00b4013818e0004008800d002a001430c861f0c4600e40018013005655140fd859d099e4e1414586f3002f012400e832b10aa060400b401d800a187c30c80390a960a2c00e402b818e0004008800d0026008a013c05b256e42b41539298804700142b380150c32187c01c86712d264fc42b5828b01e61df42a5831504d21edc0fd8095003f01cc6884013800a188c013865b2ac6001430f80270efa196c00182c303da188c30c87991efa005401c802303aa516425080ff084a10a421688890e3e13b43389693003e5a9432b8561062e09a43d087bf00263a6c0ca401380e6004a011c0050c3e009c3be865b00060b0c31186190f323df400a81d907ae418c098871f317a0654b5284ed0ce25a4c839807b001207fc2b080230f421efc009c01321724b4c17192a48027004c01592af248a03e488b402b85c20ba4856401380264aaa011c1950efa09440a887790045009e00286230c32187c3cc8f7d002a00e4001828b006e00ac27686b10e3e5c2c12a83d703aa028c095854b00e5005600286190c3e188c0428097039a0c9400a80270ffa122c02181a307b203aa021d727038e0f5a013c103086e0d4cb398224802b040c00a835301ee089200ac0050c46186408081cd010a0054ac5941e801b00440008005018e000c1a683f9004e029c04b800d0c3e18640e681d3064a081419580150e92068a006c097020604040028003003214c402182250a7e0032021c3f9069a02f41638431085261d40e29834804f031c00083f9000a08d4008802703c2093c98f81870086518c02990092905014e002869d0286045c001801b29b21f0406880b1113e014a021c3f9000a07840c3824f0a7e14c417683f9000a0784127814303164c7c02180532bbe135c3519107272200ec178819e80a7001434e853b0f8200ea013c0c700020fe41a68005046a004400186230c3e186476f80270656014c02e81fb006e13b438f806480bb187c31183f9069a0174389806582f6083202ec3f9069a063c3a3842530d607241e8405380063df412681fb04e652cc04840279dbe0d3401c874904d207c400ac4871efa5aeca0f4011800200140638039067602941fe8011046a0054311861f1dbe009c0fd82a100a6217c02e40538c4619cc4d1848b0536171a013c0050c46029401383fd1efa00ac98480439efa0014001803709da19c404e871f01d203141eb403780f60242015c003000a4e2c3388042802b00040088005046a0d6406380a507fa0cec01c809b2d0e1ddc98f853f022e050c00a86d3103a0344419802b006e14ec07482a10e7a21ac09d4037818e0ff413c839d09ae1a8c28f80e70da20f3c8fb80370126421485b90bd07e61bfc3e3880111fd00de445888d1206263c1f992770dfe5faa015c5330322006a00ac005014a009c04d96870a7e0a441fe931f0676000c00a886f03ce5d040584015ad0e045c19d80d08023001400a869d0002001400a80c7014a009c00896930515004600280c70c46000400880151df619ccb0c83fd014a0cec04f8037033a02540ec83cf056900560028001018e0294013833b0072207400a810b0056188c30f877d10d2027c96b90bd033a0a5c972402b800a00440638001014a009c00a848b0ce6208c1fe809b06be093c0158037814a0cec00286d910de027a015c0a5000a093c40e833b02163d8401c87f10bde1df443481fd02b24b5c87e80530aa24aaa013c619004d005600280110ce6031c14580cd000a000400880c7051604d43be881d091619cc052833b0056171c00a91d5048a06c47f082e321790056063828b03ea0cec0018763002900b60e4821b28b100ae00280c705165aa400280c700020a2c09a859d0cb607d4008881d0ce6208c1fe80a50676000c0fd8f7d00e20ad40e4813d04b60f5c01686b1108213b402c802b006e4a8c96882e3216d00de419833b04f2000c00a91eb0f4a492c1439118805700140638001051604d42ce81f5103a029419d82790006008c00a87a904f61e8c43a8037252d008e3be801325564aa494a87a70361004e17082e92151) (ReplayFast.packedGroup 6 0x340038ccb003211bc00d8001001a00240078b231cb5006e006800918990066006800900d9005e0028009001a00040038039002238e46918ccb1cb60fc42378b232d523132004c0050cde006c3f880190012001433780170bde0cac00080070072000c00e806101761db45fd8b231ad9007601c8003001e018200dc009000a005c00d808d2a621f0411b401b8012001434e801706760014004866f0002069c01c87c10d2e54c403e8411008e103a00cc0050012005c34e87bf0f721f048ef91d523d205bc14a4017801200149e580170072217c0948024801f00041f8800e802f0234004c01b000a184430b866f0002069c01c800300120f7400783bf00d60fc40648edf0656034c6b08da7008e0ae4002869b0f7e1f043b6829905124a8a004c00300121de40048021000a185c00081a700720cec3df80188013007c01080050cde00040d380390046005c32d869b00120cec3e0801d082100260108017000a19bc32d869b03da00040d3803910be00242318027081e0c8c067402787ee2534252830904d100260028617002e196c00481ed0046007c0108001034e00e420585a5129a23240fd4017803e006c00286110c2e001c01c8003010202fc00b833b0646009c717810b01b1009e226837d004e125a00bc01f0042008c04080bf000a185c3378001034e00e4001840f0822011c1a6869b2a8a00240fd8017093e009e48988ad260a41340e040178bc6178400d80050c22185c00080390006005c19595a907b610cc2ec80b701b6012c02680d51d360102011c01f0206020200fc0050c2e184426793850042008cae795c706b2167435886d109a200bcaf283252742006c0008003004e007c8c082470112021c0d4824311824dfc4c5802b02e643dc01492d0805717e413280292192178c87a4029844e0b445fd80c30232179200fc0050c2e000400f8297058a00a42f1902b0aa60352014d02f0aa6427a00fc0050c2e000400f8078804f001430b912b225e0a5c81c4023800a185c308859d099e1bccae395cf064a4e8400d8001034e00e4208833b1be60114011912f052e50f2011c0452b8e44aa010c0050c22185c000802127420c94ae393852bca01d40139081035e0b6c0114027852e40b42a990848043001430b8027209e00848d240278206419200dc0390f42006c012c269002309e400840238bc649a2010c2e32341007e8e9817f0596178c8e4401b800a185c00d8010803b07ec275801480371e84191874905d6087a00cc40f0822011cb4240179abe343c7178c310476115403140118072005c688833b0072390c0018d61001a38e400287650032015c30b86110ef216740698010803300e40018830802f003c0068001000e001400b801f0176007400d833b10aa066c69196170031006e00b801f004200744198001000e02ec007800d0072000c7358d7d04c2370470e82b9135e204c4a689110efe2394a1482fd01c2006a010c00718d60cec66a401f86560ec200ec0170006007419d8d7d139a370200ec00f0072000c0d940199a3a2c8c5f54017802e006200dc03310061c3417289b48033001c05d83a6802f003c001832319be001c635846f0219003e0068001034e001c01c800307ba005c007832302820a4c6358cdf1a46121c1a69897122258246988813129a0c3c9c8400f8002005c1f6800f07ba00340d380070072000c05d80190c9e37cc1f18d491936362c15c81e90892625c48892fd11ca5ae46fb848b102625343bf841a8033005c007800d000605e40028039050a0014a9883dd1dbe000c00d80190ef2020200dcdc1003636ca00cc0bf07ba3b7c00180190c6e35f200cc0bf000600646b6801b848a077c8db40198eca2ad200bc00f001a00e400180051a2238e47218d61064619bc6d3801703ee30cc32d951d04d617bc4f895c701a609148db40178072390c01c8da71bb6001c659800304ba358200ac65b0ba1003e01c833b1a22000401c833b034e0504195800507ba0034003800318d6337c6748d2306b60084698400d801a003c195833b0002001c001844d2ea631ac6478c7d07e20c6a009c0050ce209aca5780ff0b29003e000805102ce004cc3b88b9115a005400780568027003c00296a9001e004c028800d0656001400080390006597c6b18167030238cc61a8369299d003e00b85f900260144006832b000200e40018005001e066c723400f82ce19ac00d847906c222e4456800f10aa51043f98ecd0031006e5ff8d351b52367c22a81dd10aa5ee200ccc2b1ffe356200bc00100a2059cc3b88b9260a00e400193b91ac1004e00680510002059c0098017000a196401c94e11c8d004e19d80390026344200bd877117222b400ac03900063d72009c0050cb20cec00081a70072000ca8e829308220b0c6ed93471ac100461229294801b001c001800d18fa00e46598cd5000200143b2823300aa2f540098c6b064602ec64793cf0c6e0fb405f8010802727144708007000631f43b280391966000400283f1279e0f2c20e80bf02ee0046a578c9a801b00340018039002235843b284570002059c33581e9000a1de40098659025e54746ed80150646369c9a184790572391c146867311721fc410b8245260e06f406e91690efe0be4937856f2a1a493200acddb1ac2069c1618d110526104411c92168027003400180390022))) (q (ReplayFast.packedGroup 4 0x2c0dc8c66802b0014008951d0cb200240068001034e00e40018e6d06760b0c00e401383d2006424f891311e6244497e9301000a00442268659001a000433680fb02da61dcb5a822b02be058c3828013002a1d3c3b58017120a0d142ef401788420aec167836f02460db200ad305051a20ac15e87c70c1d004e336816d093e244497e96b50e0a4c04c3b816302be07a4115830301f6244c9ab82b90afe037c3c38345047a0844c3f80bf0406045c1ba86db0bba175c2e489ad006201a410a40118032002400680070022332a005c003001200340038c77199a09e419d83231992002c644401180360044002800300020cec0cd846f00ce0004004801700360084007849f12224bf40d3862b2d6a1dfc00940118022001400d8021295e040c07f80bf08c6005432d949f000207b400b8009001a069c01c80030c56003c6b98269022e17e42248fcb122624549ab88a7037e070c0ae815f02ca008c6908e1104da2f9404183850a463a6a011c15d08920bcc02c8359004609b45f2848d01060e141c4838f2842148c28e8145056e0c24169987d02d6017c8cb4023834e103c56c91050ece00d2010c009001a37a400f8001000a006c32d8009001a069c01c800307da0044161841122f608e4691401f801200340018d72803b06d4692401b8012) (q (ReplayFast.packedGroup 2 0xcac2da88bb003d000e00f801900120034003800315ca332a001c0190002003c0068009000e33246258ac1003d00060018009001a35cc00c800f001200340038ccb00321d140028009001a00040cd8e6a80030044a8e8009001a37a400480070032003431380050022547432c8001034e00e400180150026) (ReplayFast.packedGroup 0 0x1a00240008c4d0032001c004800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38259 : (runProg 6 (evenMask 217) (s38259,get4 s38259 0) p38259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h38 h60 h62 h64 h72 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3021 u60 60),Z6632,(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z4112 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z718 u80 80)⟩,⟨Z1451,Z5109,Z1451,Z1451⟩,⟨Z2247,(R (R Z5660 u60 60) u124 124),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z130 65),Z3335,(R Z6831 u104 104),(R u65 Z130 65)⟩,⟨Z997,Z4298,Z7730,Z997⟩,⟨(R u93 Z1581 93),Z5223,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z5958,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3582,(R (R Z7053 u16 16) u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1172 u24 24),Z4552,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1827,Z5359,Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z6206,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z543,Z3769,(R (R (R Z7403 u16 16) u80 80) u104 104),Z543⟩,⟨Z1345,Z4974,Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2791,Z6362,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3051,Z6692,(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4147,Z7533,(R Z774 u80 80)⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2283,(R (R Z5706 u60 60) u124 124),Z2283,Z2283⟩⟩,⟨⟨(R u72 Z180 72),Z3427,Z6853,(R u72 Z180 72)⟩,⟨(R u88 Z1022 88),Z4354,Z7749,(R u88 Z1022 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5248,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z5994,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z472,Z3633,(R Z7180 u104 104),Z472⟩,⟨(R u88 Z1232 88),(R (R Z4664 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1848,Z5404,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6256,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z3830,(R (R Z7434 u16 16) u80 80),Z562⟩,⟨Z1368,Z5007,Z1368,Z1368⟩,⟨Z2170,Z5536,Z2170,Z2170⟩,⟨Z2840,Z6424,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3242,Z6758,(R u1 Z45 1)⟩,⟨Z906,Z4187,(R Z7587 u64 64),Z906⟩,⟨(R u93 Z1498 93),Z5172,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z5746,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z255,Z3488,Z6881,Z255⟩,⟨(R u93 Z1070 93),Z4442,(R Z7781 u64 64),(R u93 Z1070 93)⟩,⟨(R u38 Z1729 38),Z5292,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2514 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z498,Z3675,(R Z7249 u104 104),Z498⟩,⟨Z1254,(R (R Z4726 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5432,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R Z2675 u124 124),(R (R Z6298 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3875,(R (R Z7451 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1394,(R (R Z5055 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2189,(R (R Z5581 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u88 Z2884 88),Z6518,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3313 u124 124) u126 126),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z953,Z4235,(R Z7632 u64 64),Z953⟩,⟨(R u93 Z1531 93),Z5197,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z5844 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z317,Z3531,Z6948,Z317⟩,⟨(R u88 Z1124 88),(R (R Z4503 u60 60) u124 124),(R Z7826 u64 64),(R u88 Z1124 88)⟩,⟨(R u103 Z1796 103),Z5328,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z515,Z3733,Z7311,Z515⟩,⟨Z1317,Z4931,Z1317,Z1317⟩,⟨(R u103 Z2015 103),(R (R Z5461 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2743 62),(R (R Z6330 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z616 u80 80),Z4056,(R (R Z7470 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1415,Z5077,Z1415,Z1415⟩,⟨Z2223,Z5632,Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z6562,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3025,Z6642,(R u1 Z11 1)⟩,⟨Z722,Z4122,Z7494,Z722⟩,⟨(R Z1461 u124 124),Z5114,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2255,(R (R Z5669 u60 60) u124 124),Z2255,Z2255⟩⟩,⟨⟨Z161,Z3352,(R Z6838 u64 64),Z161⟩,⟨Z1004,Z4310,Z7735,Z1004⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5966,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u1 Z408 1),Z3594,(R (R Z7077 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u88 Z1178 88),Z4576,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1831,Z5366,Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z6216,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z547,Z3793,(R (R Z7407 u16 16) u80 80),Z547⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z5517,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2805,Z6376,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6704,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4162,Z7550,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2291 u124 124),Z5716,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u72 Z186 72),Z3437,(R Z6858 u104 104),(R u72 Z186 72)⟩,⟨(R u88 Z1027 88),(R (R Z4358 u60 60) u124 124),Z7759,(R u88 Z1027 88)⟩,⟨(R u88 Z1650 88),Z5258,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2496 49),Z6004,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z477,Z3642,(R (R Z7193 u16 16) u80 80),Z477⟩,⟨(R u88 Z1236 88),(R (R Z4682 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1858,(R (R Z5409 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2634,Z6268,Z2634,Z2634⟩⟩,⟨⟨Z567,Z3849,(R (R Z7438 u16 16) u80 80),Z567⟩,⟨Z1378,Z5014,Z1378,Z1378⟩,⟨Z2177,Z5541,Z2177,Z2177⟩,⟨Z2852,Z6434,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3255,(R Z6771 u104 104),(R u65 Z65 65)⟩,⟨Z923,Z4198,Z7603,Z923⟩,⟨(R u29 Z1502 29),Z5177,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5770,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u38 Z266 38),Z3496,(R Z6924 u104 104),(R u38 Z266 38)⟩,⟨Z1091,(R (R Z4458 u60 60) u124 124),(R Z7795 u64 64),Z1091⟩,⟨Z1753,Z5299,Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R Z6070 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3708,(R Z7267 u104 104),Z502⟩,⟨(R u29 Z1267 29),Z4906,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u38 Z1928 38),(R (R Z5440 u60 60) u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2679 u124 124),(R (R Z6310 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z595,Z3879,(R (R Z7455 u16 16) u80 80),Z595⟩,⟨Z1401,Z5061,Z1401,Z1401⟩,⟨Z2205,Z5592,Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z6536,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3317,Z6800,(R u1 Z102 1)⟩,⟨Z960,(R (R Z4243 u60 60) u124 124),(R Z7697 u104 104),Z960⟩,⟨Z1553,Z5203,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3542,(R Z6970 u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u88 Z1134 88),Z4515,(R Z7841 u64 64),(R u88 Z1134 88)⟩,⟨(R u103 Z1808 103),(R (R Z5337 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),Z6146,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z522,Z3739,(R Z7372 u104 104),Z522⟩,⟨Z1325,Z4942,Z1325,Z1325⟩,⟨(R u103 Z2022 103),Z5472,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z6337 u16 16) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4071,(R (R Z7474 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1421,Z5083,Z1421,Z1421⟩,⟨Z2230,(R (R Z5640 u60 60) u124 124),Z2230,Z2230⟩,⟨(R (R Z2994 u124 124) u126 126),Z6578,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3043,Z6660,(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4131,(R Z7500 u64 64),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),Z5121,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2269,Z5694,Z2269,Z2269⟩⟩,⟨⟨Z165,Z3382,Z6842,Z165⟩,⟨(R Z1014 u24 24),Z4326,(R Z7741 u104 104),(R Z1014 u24 24)⟩,⟨(R u93 Z1595 93),Z5234,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2467,Z5974,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z441 65),Z3614,Z7088,(R u65 Z441 65)⟩,⟨(R u88 Z1183 88),Z4587,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1835,(R (R Z5370 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6224,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,Z3800,(R (R Z7412 u16 16) u80 80),Z554⟩,⟨Z1354,(R (R Z4988 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2151,Z5525,Z2151,Z2151⟩,⟨(R u103 Z2819 103),Z6388,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6725,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4168,(R Z7556 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5144,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,(R (R Z6862 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R u88 Z1033 88),Z4403,(R Z7769 u104 104),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5264,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z486,Z3649,(R (R Z7197 u16 16) u80 80),Z486⟩,⟨(R u88 Z1240 88),Z4692,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1865 u104 104),(R (R Z5416 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2651,Z6280,Z2651,Z2651⟩⟩,⟨⟨Z574,Z3855,(R (R Z7442 u16 16) u80 80),Z574⟩,⟨Z1383,(R (R Z5039 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2181,Z5566,Z2181,Z2181⟩,⟨Z2867,(R Z6448 u64 64),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3261,(R (R Z6783 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z929,Z4211,(R (R Z7611 u64 64) u104 104),Z929⟩,⟨(R u29 Z1506 29),Z5183,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z5779,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z281,Z3503,(R (R Z6936 u16 16) u80 80),Z281⟩,⟨Z1114,Z4470,(R Z7803 u104 104),Z1114⟩,⟨(R Z1760 u102 102),(R (R Z5304 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2522,Z6090,Z2522,Z2522⟩⟩,⟨⟨Z506,Z3715,(R (R Z7298 u16 16) u80 80),Z506⟩,⟨(R u93 Z1287 93),Z4916,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u38 Z1937 38),Z5449,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2705 u61 61),(R (R Z6316 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z605,Z3883,(R (R (R Z7461 u16 16) u80 80) u104 104),Z605⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨Z2212,Z5597,Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6544,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,Z6807,(R u65 Z116 65)⟩,⟨Z984,Z4254,(R Z7709 u104 104),Z984⟩,⟨(R u29 Z1557 29),Z5209,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3563,Z6987,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1146,Z4535,Z1146,Z1146⟩,⟨Z1819,Z5347,Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z531,Z3759,(R Z7387 u64 64),Z531⟩,⟨Z1330,Z4956,Z1330,Z1330⟩,⟨(R (R u103 Z2027 103) u104 104),Z5495,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2773,(R (R Z6344 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4078,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1430,Z5090,Z1430,Z1430⟩,⟨Z2238,Z5646,Z2238,Z2238⟩,⟨(R (R Z2998 u124 124) u126 126),Z6592,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3047 u124 124),Z6676,(R u65 Z22 65)⟩,⟨Z767,Z4138,Z7519,Z767⟩,⟨(R u29 Z1471 29),Z5126,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,(R (R Z5699 u60 60) u124 124),Z2275,Z2275⟩⟩,⟨⟨(R u72 Z173 72),Z3412,(R Z6848 u104 104),(R u72 Z173 72)⟩,⟨Z1018,Z4350,(R Z7745 u104 104),Z1018⟩,⟨(R (R Z1628 u24 24) u64 64),Z5243,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2484 u80 80),Z5986,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z460,Z3618,(R Z7146 u104 104),Z460⟩,⟨(R u88 Z1228 88),Z4659,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1839,(R (R Z5379 u60 60) u124 124),Z1839,Z1839⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,Z3825,(R (R Z7418 u16 16) u80 80),Z558⟩,⟨Z1358,(R (R Z4999 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2158 u46 46),(R (R Z5529 u60 60) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u103 Z2827 103),Z6408,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3233 u61 61) u64 64),(R (R Z6749 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z894,Z4176,(R Z7566 u64 64),Z894⟩,⟨(R u93 Z1494 93),Z5152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z5740 u60 60) u124 124),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z3462,Z6871,(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R (R Z4412 u60 60) u124 124),(R Z7774 u104 104),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6024,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z492,Z3654,Z7206,Z492⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4710 u60 60) u124 124),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z1869 u104 104),Z5426,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,Z6288,Z2660,Z2660⟩⟩,⟨⟨Z581,Z3866,(R (R Z7446 u16 16) u80 80),Z581⟩,⟨Z1390,(R (R Z5048 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2185,Z5576,Z2185,Z2185⟩,⟨(R u88 Z2875 88),Z6508,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨Z88,Z3300,(R (R Z6787 u16 16) u80 80),Z88⟩,⟨Z933,Z4227,(R Z7622 u64 64),Z933⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5191 u60 60) u124 124),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z290,Z3512,(R (R Z6941 u16 16) u80 80),Z290⟩,⟨(R Z1119 u24 24),Z4489,(R (R Z7817 u64 64) u104 104),(R Z1119 u24 24)⟩,⟨Z1765,Z5316,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6102,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z510,Z3722,(R (R Z7303 u16 16) u80 80),Z510⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨(R (R u38 Z1946 38) u46 46),Z5457,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2731,(R (R Z6322 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3963 u60 60) u124 124),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z612 u80 80)⟩,⟨Z1411,Z5073,Z1411,Z1411⟩,⟨Z2217,Z5604,Z2217,Z2217⟩,⟨(R u62 Z2953 62),Z6554,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,Z6812,(R u65 Z126 65)⟩,⟨Z989,Z4270,Z7720,Z989⟩,⟨(R u29 Z1567 29),Z5217,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z5874,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3574,(R Z7021 u64 64),(R u103 Z344 103)⟩,⟨Z1167,(R (R Z4543 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1823,Z5352,Z1823,Z1823⟩,⟨Z2574,Z6192,Z2574,Z2574⟩⟩,⟨⟨Z537,Z3763,(R (R Z7398 u16 16) u80 80),Z537⟩,⟨Z1336,Z4962,Z1336,Z1336⟩,⟨(R u38 Z2042 38),(R (R Z5500 u60 60) u124 124),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6350,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4099,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z694 u16 16) u46 46)⟩,⟨Z1442,Z5098,Z1442,Z1442⟩,⟨Z2242,Z5656,Z2242,Z2242⟩,⟨Z3016,(R Z6612 u104 104),Z3016,Z3016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3022 u60 60),Z6636,(R u1 Z5 1)⟩,⟨(R Z719 u80 80),Z4118,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z719 u80 80)⟩,⟨Z1453,Z5110,Z1453,Z1453⟩,⟨Z2249,Z5662,Z2249,Z2249⟩⟩,⟨⟨Z139,Z3337,Z6833,Z139⟩,⟨Z998,(R (R Z4302 u60 60) u124 124),(R Z7732 u64 64),Z998⟩,⟨(R u93 Z1582 93),Z5224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z5960,Z2435,Z2435⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3585,(R (R Z7068 u16 16) u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1173 u24 24),Z4563,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1828,(R (R Z5360 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6208,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z544,Z3771,(R (R Z7404 u16 16) u80 80),Z544⟩,⟨Z1346,Z4975,Z1346,Z1346⟩,⟨(R u109 Z2110 109),Z5509,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2794,Z6364,Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3147 93) 109),Z6694,(R u65 Z27 65)⟩,⟨Z776,Z4148,Z7536,Z776⟩,⟨(R (R u29 Z1483 29) u61 61),Z5133,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2286,Z5710,Z2286,Z2286⟩⟩,⟨⟨Z182,Z3430,(R Z6855 u64 64),Z182⟩,⟨Z1023,Z4355,Z7754,Z1023⟩,⟨(R u88 Z1641 88),Z5253,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2491 49),Z5996,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z473,Z3637,(R (R Z7188 u16 16) u80 80),Z473⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4670,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1852,(R (R Z5405 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z3842,(R (R Z7435 u16 16) u80 80),Z563⟩,⟨Z1369,Z5008,Z1369,Z1369⟩,⟨Z2171,Z5537,Z2171,Z2171⟩,⟨Z2841,Z6426,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3244,(R (R Z6764 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z907,Z4188,Z7592,Z907⟩,⟨(R u93 Z1499 93),Z5173,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u38 Z256 38),Z3489,(R Z6882 u64 64),(R u38 Z256 38)⟩,⟨(R u93 Z1076 93),Z4447,Z7782,(R u93 Z1076 93)⟩,⟨(R u38 Z1730 38),Z5294,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z499,Z3677,Z7251,Z499⟩,⟨(R u29 Z1255 29),(R (R Z4727 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5436,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2676 u124 124),(R (R Z6300 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3876,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z591 u16 16)⟩,⟨Z1395,Z5057,Z1395,Z1395⟩,⟨Z2197,Z5583,Z2197,Z2197⟩,⟨(R Z2887 u104 104),Z6520,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3314 u126 126),Z6793,(R u1 Z99 1)⟩,⟨Z954,Z4239,(R Z7689 u104 104),Z954⟩,⟨(R u93 Z1532 93),Z5198,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3533,Z6954,(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1125 88),(R (R Z4504 u60 60) u124 124),(R Z7832 u64 64),(R u88 Z1125 88)⟩,⟨(R u103 Z1797 103),Z5329,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R Z6140 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z517,Z3735,Z7318,Z517⟩,⟨Z1321,(R (R Z4934 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z5463,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R u38 Z2748 38) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4061,(R (R Z7471 u16 16) u80 80),(R Z617 u80 80)⟩,⟨Z1416,Z5078,Z1416,Z1416⟩,⟨Z2224,Z5633,Z2224,Z2224⟩,⟨Z2982,Z6564,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3037,Z6644,(R u1 Z12 1)⟩,⟨Z724,Z4123,Z7495,Z724⟩,⟨(R Z1462 u124 124),Z5115,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2257,Z5687,Z2257,Z2257⟩⟩,⟨⟨(R Z162 u8 8),Z3355,Z6839,(R Z162 u8 8)⟩,⟨Z1005,Z4314,Z7736,Z1005⟩,⟨(R u93 Z1592 93),Z5230,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5968,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3595,(R (R Z7080 u16 16) u80 80),(R u1 Z414 1)⟩,⟨(R u88 Z1179 88),(R (R Z4578 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1832,Z5367,Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z6218,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,Z3794,(R (R Z7408 u16 16) u80 80),Z548⟩,⟨Z1350,Z4981,Z1350,Z1350⟩,⟨Z2133,(R (R Z5518 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z2810 u39 39),Z6378,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6716 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4163,(R Z7551 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),Z5141,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u124 124),Z5732,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z187,Z3451,(R Z6859 u104 104),Z187⟩,⟨(R u88 Z1028 88),(R (R Z4359 u60 60) u124 124),Z7760,(R u88 Z1028 88)⟩,⟨(R Z1655 u80 80),Z5261,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2497 49),Z6006,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z478,Z3644,(R (R (R Z7194 u16 16) u80 80) u104 104),Z478⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z4683 u60 60) u124 124),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1859,Z5411,Z1859,Z1859⟩,⟨Z2647,Z6270,Z2647,Z2647⟩⟩,⟨⟨Z568,Z3850,(R (R Z7439 u16 16) u80 80),Z568⟩,⟨Z1380,Z5017,Z1380,Z1380⟩,⟨Z2178,Z5546,Z2178,Z2178⟩,⟨(R (R Z2862 u24 24) u64 64),Z6436,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3258,(R (R Z6779 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z924,Z4203,(R Z7606 u104 104),Z924⟩,⟨(R u29 Z1503 29),Z5179,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u38 Z267 38),Z3498,(R (R Z6932 u16 16) u80 80),(R u38 Z267 38)⟩,⟨Z1095,(R (R Z4459 u60 60) u124 124),(R Z7797 u104 104),Z1095⟩,⟨Z1754,(R (R Z5300 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z6072 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z503,Z3710,(R Z7286 u64 64),Z503⟩,⟨Z1278,Z4907,Z1278,Z1278⟩,⟨(R u38 Z1931 38),Z5443,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2680 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z599,Z3880,(R (R Z7458 u16 16) u80 80),Z599⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨Z2209,Z5593,Z2209,Z2209⟩,⟨(R u49 Z2908 49),(R Z6538 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3318,Z6801,(R u1 Z103 1)⟩,⟨Z962,(R (R Z4244 u60 60) u124 124),Z7703,Z962⟩,⟨(R u29 Z1554 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3555,Z6982,(R u72 Z331 72)⟩,⟨(R u88 Z1135 88),Z4527,(R Z7847 u64 64),(R u88 Z1135 88)⟩,⟨(R u103 Z1809 103),Z5339,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),Z6158,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z524,Z3741,(R Z7374 u104 104),Z524⟩,⟨Z1327,Z4947,Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u104 104),Z5488,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 Z2752 62),(R (R Z6340 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4074,(R (R Z7475 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,(R (R Z5085 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨(R (R Z2995 u124 124) u126 126),Z6580,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3044,Z6664,(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4134,Z7513,(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),Z5122,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2270,(R (R Z5695 u60 60) u124 124),Z2270,Z2270⟩⟩,⟨⟨(R Z166 u8 8),Z3384,Z6843,(R Z166 u8 8)⟩,⟨(R Z1015 u24 24),Z4342,(R Z7742 u104 104),(R Z1015 u24 24)⟩,⟨Z1604,Z5236,Z1604,Z1604⟩,⟨Z2473,Z5976,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z447 65),Z3615,Z7089,(R u65 Z447 65)⟩,⟨(R u88 Z1184 88),Z4649,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1836,Z5376,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6226,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,Z3801,(R (R (R Z7415 u16 16) u80 80) u104 104),Z555⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨Z2152,Z5526,Z2152,Z2152⟩,⟨(R u103 Z2821 103),Z6392,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,Z6734,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4170,Z7558,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5737,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z6863,(R u65 Z221 65)⟩,⟨(R u88 Z1034 88),(R (R Z4409 u60 60) u124 124),(R Z7770 u104 104),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5265 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6018,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z488,Z3651,(R (R Z7199 u16 16) u80 80),Z488⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4699 u60 60) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z1866 u104 104),Z5419,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2652 u60 60),Z6282,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z575,Z3856,(R (R (R Z7443 u16 16) u64 64) u80 80),Z575⟩,⟨Z1384,Z5043,Z1384,Z1384⟩,⟨Z2182,(R (R Z5569 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u88 Z2870 88),Z6496,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3263,(R (R Z6784 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z930,Z4212,Z7612,Z930⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5184 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3505,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u72 Z284 72)⟩,⟨(R Z1116 u24 24),Z4471,(R Z7805 u104 104),(R Z1116 u24 24)⟩,⟨(R Z1761 u102 102),Z5306,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2523 49),Z6092,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z507,Z3716,(R (R Z7300 u16 16) u80 80),Z507⟩,⟨(R u93 Z1292 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u38 Z1940 38),Z5450,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2708 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z606,Z3884,(R (R (R Z7462 u16 16) u80 80) u104 104),Z606⟩,⟨Z1408,Z5069,Z1408,Z1408⟩,⟨Z2213,Z5601,Z2213,Z2213⟩,⟨(R u113 Z2934 113),Z6546,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,Z6809,(R u65 Z117 65)⟩,⟨Z985,Z4258,(R Z7710 u104 104),Z985⟩,⟨(R u29 Z1564 29),Z5211,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5865,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3564,(R Z6991 u64 64),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1148,Z4539,Z1148,Z1148⟩,⟨Z1820,Z5348,Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z533,Z3760,Z7389,Z533⟩,⟨Z1332,Z4959,Z1332,Z1332⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5496 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4083,(R (R Z7479 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1437 u60 60),Z5091,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2239,(R (R Z5647 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3048 u124 124),Z6677,(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4139,(R Z7521 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),Z5127,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,Z5701,Z2277,Z2277⟩⟩,⟨⟨Z175,Z3413,Z6849,Z175⟩,⟨Z1019,Z4351,(R Z7746 u104 104),Z1019⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5244 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5988,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z465,Z3619,(R (R Z7151 u64 64) u104 104),Z465⟩,⟨(R u88 Z1229 88),(R (R Z4661 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1840,Z5381,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6244,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z3826,(R (R Z7419 u16 16) u80 80),Z559⟩,⟨Z1359,Z5001,Z1359,Z1359⟩,⟨(R Z2159 u46 46),Z5531,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u103 Z2830 103),Z6412,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3234 u61 61) u64 64),Z6754,(R u1 Z41 1)⟩,⟨Z896,(R (R Z4178 u60 60) u124 124),(R Z7580 u104 104),Z896⟩,⟨(R u93 Z1495 93),Z5153,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z5742,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3463,(R Z6873 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4422,(R (R Z7775 u64 64) u104 104),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5273,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z495,Z3671,(R Z7240 u104 104),Z495⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z4711 u60 60) u124 124),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R Z1870 u104 104),Z5427,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2666,(R (R Z6293 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z585,Z3868,(R (R Z7447 u16 16) u80 80),Z585⟩,⟨Z1391,Z5050,Z1391,Z1391⟩,⟨Z2186,Z5577,Z2186,Z2186⟩,⟨Z2877,Z6510,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3310,(R (R Z6788 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z934,Z4229,Z7624,Z934⟩,⟨(R u93 Z1527 93),Z5193,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3527,(R (R Z6942 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1120,Z4498,Z7818,Z1120⟩,⟨(R Z1787 u39 39),Z5322,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z511,Z3724,(R (R Z7304 u16 16) u80 80),Z511⟩,⟨Z1309,Z4923,Z1309,Z1309⟩,⟨(R (R u38 Z1948 38) u46 46),Z5458,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2734,(R (R Z6324 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),Z4050,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z613 u80 80)⟩,⟨Z1412,Z5074,Z1412,Z1412⟩,⟨Z2219,(R (R Z5605 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u62 Z2963 62),Z6556,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,Z6813,(R u65 Z127 65)⟩,⟨Z991,Z4275,(R Z7722 u64 64),Z991⟩,⟨(R u29 Z1568 29),Z5218,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z5938,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3575,(R Z7026 u64 64),(R u103 Z346 103)⟩,⟨(R Z1169 u24 24),(R (R Z4544 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1824,Z5356,Z1824,Z1824⟩,⟨Z2575,Z6194,Z2575,Z2575⟩⟩,⟨⟨Z539,Z3764,(R (R Z7400 u16 16) u80 80),Z539⟩,⟨Z1337,(R (R Z4963 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u38 Z2044 38),Z5502,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6352,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4100,(R (R Z7484 u16 16) u80 80),(R (R Z695 u16 16) u46 46)⟩,⟨Z1445,(R (R Z5099 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2243,Z5657,Z2243,Z2243⟩,⟨Z3018,(R Z6616 u104 104),Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3023 u60 60),Z6638,(R u1 Z7 1)⟩,⟨(R Z720 u80 80),Z4119,Z7490,(R Z720 u80 80)⟩,⟨Z1456,Z5111,Z1456,Z1456⟩,⟨Z2251,Z5666,Z2251,Z2251⟩⟩,⟨⟨Z141,Z3339,Z6834,Z141⟩,⟨Z999,(R (R Z4303 u60 60) u124 124),(R Z7733 u104 104),Z999⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,Z5962,Z2440,Z2440⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3589,(R (R Z7071 u16 16) u80 80),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u88 Z1175 88),Z4567,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1829,Z5362,Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z6210,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z545,Z3773,(R (R Z7405 u16 16) u80 80),Z545⟩,⟨Z1347,(R (R Z4976 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5510,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,Z6366,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3150 93) 109),Z6696,(R u65 Z28 65)⟩,⟨Z830,Z4151,Z7546,Z830⟩,⟨(R u93 Z1484 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2289 u124 124),Z5712,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u72 Z184 72),Z3433,(R Z6856 u104 104),(R u72 Z184 72)⟩,⟨Z1024,Z4356,Z7756,Z1024⟩,⟨Z1645,(R (R Z5255 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2492 49),(R Z6000 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z475,Z3639,(R (R Z7191 u16 16) u80 80),Z475⟩,⟨(R u88 Z1234 88),Z4671,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1853,Z5407,Z1853,Z1853⟩,⟨Z2626,(R Z6264 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z564,Z3847,(R (R (R Z7436 u16 16) u80 80) u104 104),Z564⟩,⟨Z1370,(R (R Z5009 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2173,Z5538,Z2173,Z2173⟩,⟨Z2843,Z6428,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3245,Z6766,(R u65 Z63 65)⟩,⟨Z908,Z4190,Z7594,Z908⟩,⟨Z1500,Z5174,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5749,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z264,Z3493,(R Z6883 u64 64),Z264⟩,⟨(R u93 Z1077 93),Z4451,(R Z7786 u64 64),(R u93 Z1077 93)⟩,⟨Z1736,(R (R Z5295 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6060,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z500,Z3689,(R Z7257 u104 104),Z500⟩,⟨(R u29 Z1261 29),(R (R Z4728 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5438,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2677,(R (R Z6308 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z593,Z3877,(R (R (R Z7453 u16 16) u80 80) u104 104),Z593⟩,⟨Z1396,Z5058,Z1396,Z1396⟩,⟨Z2198,(R (R Z5585 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2893,Z6524,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3315 u124 124),Z6795,(R u1 Z100 1)⟩,⟨Z957,Z4240,Z7692,Z957⟩,⟨(R u93 Z1534 93),Z5201,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3536,(R Z6958 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1132 88),Z4510,Z7834,(R u88 Z1132 88)⟩,⟨(R u103 Z1798 103),Z5330,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6142,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z518,Z3737,Z7323,Z518⟩,⟨Z1322,Z4936,Z1322,Z1322⟩,⟨(R u103 Z2019 103),Z5468,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2749 62),(R (R Z6334 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z618,Z4065,(R (R Z7472 u16 16) u80 80),Z618⟩,⟨Z1418,Z5081,Z1418,Z1418⟩,⟨Z2225,(R (R Z5635 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2992,(R Z6572 u104 104),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3038,Z6648,(R u1 Z15 1)⟩,⟨Z741,Z4124,Z7496,Z741⟩,⟨(R Z1463 u124 124),Z5116,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2260,(R (R Z5690 u60 60) u124 124),Z2260,Z2260⟩⟩,⟨⟨(R Z163 u8 8),Z3357,(R Z6840 u104 104),(R Z163 u8 8)⟩,⟨Z1009,Z4319,Z7738,Z1009⟩,⟨(R u93 Z1593 93),Z5231,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5970 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z429,Z3596,(R (R (R Z7081 u16 16) u64 64) u80 80),Z429⟩,⟨(R u88 Z1180 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z6220,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,Z3797,(R (R Z7409 u16 16) u80 80),Z550⟩,⟨Z1352,Z4986,Z1352,Z1352⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨(R Z2813 u39 39),Z6384,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6720,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4165,Z7552,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1488 93),Z5142,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u124 124),Z5733,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z191,Z3452,(R Z6860 u104 104),Z191⟩,⟨Z1030,Z4378,(R Z7762 u64 64),Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z6008,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z480,Z3645,(R (R Z7195 u16 16) u80 80),Z480⟩,⟨(R u88 Z1238 88),(R (R Z4684 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1860,(R (R Z5412 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z6272,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z569,Z3852,(R (R Z7440 u16 16) u80 80),Z569⟩,⟨Z1381,(R (R Z5018 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2179,(R (R Z5548 u60 60) u124 124),Z2179,Z2179⟩,⟨(R (R Z2864 u24 24) u64 64),Z6440,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3259,(R (R Z6780 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z926,Z4206,(R Z7607 u104 104),Z926⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5180 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),Z5774,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3500,(R (R Z6933 u16 16) u80 80),(R u72 Z275 72)⟩,⟨Z1101,(R (R Z4460 u60 60) u124 124),(R Z7798 u104 104),Z1101⟩,⟨Z1758,Z5302,Z1758,Z1758⟩,⟨(R u113 Z2520 113),Z6078,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z504,Z3712,(R (R Z7293 u16 16) u80 80),Z504⟩,⟨(R u93 Z1281 93),Z4910,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u38 Z1934 38),Z5447,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2681,(R (R Z6313 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z600,Z3881,(R (R Z7459 u16 16) u80 80),Z600⟩,⟨Z1404,Z5063,Z1404,Z1404⟩,⟨Z2210,Z5594,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R Z6540 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,Z6803,(R u1 Z104 1)⟩,⟨Z979,Z4250,(R Z7706 u104 104),Z979⟩,⟨(R u29 Z1555 29),Z5207,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5859,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3559,(R Z6984 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u88 Z1137 88),Z4531,Z7849,(R u88 Z1137 88)⟩,⟨Z1815,Z5341,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6170,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z525,Z3756,(R (R Z7376 u64 64) u104 104),Z525⟩,⟨Z1328,(R (R Z4949 u60 60) u124 124),Z1328,Z1328⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5491 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z6341 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4075,(R (R Z7476 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z5087,Z1425,Z1425⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨(R Z2996 u124 124),Z6584,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3045,Z6666,(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4135,Z7516,(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5123,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2272,Z5697,Z2272,Z2272⟩⟩,⟨⟨(R Z167 u8 8),Z3385,Z6845,(R Z167 u8 8)⟩,⟨(R u88 Z1016 88),Z4343,(R Z7743 u104 104),(R u88 Z1016 88)⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨(R Z2482 u104 104),Z5978,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z455,Z3616,Z7122,Z455⟩,⟨Z1193,Z4655,Z1193,Z1193⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6228,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,Z3821,(R (R Z7416 u16 16) u80 80),Z556⟩,⟨Z1356,Z4997,Z1356,Z1356⟩,⟨Z2156,Z5527,Z2156,Z2156⟩,⟨Z2822,Z6396,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3229,Z6737,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4171,(R Z7560 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),Z5147,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z5738,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3458,Z6864,(R u65 Z226 65)⟩,⟨Z1039,(R (R Z4410 u60 60) u124 124),(R Z7771 u104 104),Z1039⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5267,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6020,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z489,Z3652,(R (R Z7200 u16 16) u80 80),Z489⟩,⟨(R u88 Z1242 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1867 u104 104),Z5420,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2653 u60 60),Z6284,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z579,Z3857,(R (R Z7444 u16 16) u80 80),Z579⟩,⟨Z1385,(R (R Z5044 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2183,Z5571,Z2183,Z2183⟩,⟨Z2871,Z6500,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,(R (R (R Z6785 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z931,Z4215,Z7618,Z931⟩,⟨(R u29 Z1508 29),Z5186,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3506,(R (R Z6939 u16 16) u80 80),(R u72 Z285 72)⟩,⟨(R Z1117 u24 24),Z4475,(R (R Z7807 u64 64) u104 104),(R Z1117 u24 24)⟩,⟨Z1762,(R (R Z5307 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z508,Z3718,(R (R Z7301 u16 16) u80 80),Z508⟩,⟨(R u93 Z1293 93),Z4920,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u38 Z1943 38),(R (R Z5451 u60 60) u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2719 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z607,Z3885,(R (R (R Z7463 u16 16) u80 80) u104 104),Z607⟩,⟨Z1409,(R (R Z5070 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2214,Z5602,Z2214,Z2214⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R Z6810 u104 104),(R u65 Z118 65)⟩,⟨Z986,Z4262,(R (R Z7711 u64 64) u104 104),Z986⟩,⟨(R u29 Z1565 29),Z5215,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3566,(R Z7001 u104 104),(R u103 Z341 103)⟩,⟨Z1160,(R (R Z4541 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1821,(R (R Z5349 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z535,Z3761,(R Z7391 u64 64),Z535⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨(R u103 Z2029 103),Z5498,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2782 u126 126),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z671,Z4094,(R (R Z7480 u16 16) u80 80),Z671⟩,⟨Z1440,Z5096,Z1440,Z1440⟩,⟨Z2240,Z5649,Z2240,Z2240⟩,⟨Z3011,(R Z6604 u104 104),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3049 u124 124),Z6680,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4143,Z7526,(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),Z5128,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,(R (R Z5702 u60 60) u124 124),Z2279,Z2279⟩⟩,⟨⟨Z176,Z3417,Z6850,Z176⟩,⟨(R u88 Z1020 88),Z4352,(R (R Z7747 u64 64) u104 104),(R u88 Z1020 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5246,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5990,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z470,Z3620,Z7170,Z470⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4662 u60 60) u124 124),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1846,(R (R Z5400 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z6252,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z3827,(R (R Z7421 u16 16) u80 80),Z560⟩,⟨Z1360,Z5005,Z1360,Z1360⟩,⟨(R Z2161 u46 46),Z5532,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u103 Z2833 103),Z6416,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3235 u61 61) u64 64),Z6755,(R u1 Z43 1)⟩,⟨Z900,(R (R Z4179 u60 60) u124 124),Z7582,Z900⟩,⟨(R u93 Z1496 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3465,Z6875,Z244⟩,⟨(R u29 Z1051 29),Z4426,Z7776,(R u29 Z1051 29)⟩,⟨Z1712,(R (R Z5274 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6034,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z496,Z3672,Z7245,Z496⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4712 u60 60) u124 124),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1871,(R (R Z5428 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2670,(R (R Z6294 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z586 u16 16),Z3873,(R (R Z7448 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1392,(R (R Z5051 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2187,(R (R Z5578 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u88 Z2879 88),Z6512,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3311 u124 124) u126 126),(R (R Z6790 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z936,Z4231,(R Z7626 u64 64),Z936⟩,⟨(R u93 Z1528 93),Z5194,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z5842,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z300,Z3528,(R (R Z6944 u16 16) u80 80),Z300⟩,⟨(R Z1121 u24 24),Z4499,(R Z7822 u64 64),(R Z1121 u24 24)⟩,⟨(R Z1788 u39 39),Z5323,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6114,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z512,Z3725,(R (R Z7305 u16 16) u80 80),Z512⟩,⟨Z1311,Z4925,Z1311,Z1311⟩,⟨(R (R u38 Z1949 38) u46 46),Z5459,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u38 Z2737 38),(R (R Z6326 u16 16) u80 80),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R Z614 u80 80),Z4051,(R (R Z7468 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1413,Z5075,Z1413,Z1413⟩,⟨Z2220,Z5610,Z2220,Z2220⟩,⟨(R u62 Z2964 62),Z6558,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3331,Z6815,(R u65 Z128 65)⟩,⟨Z992,Z4291,Z7724,Z992⟩,⟨(R u29 Z1569 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5954,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3578,Z7028,(R u72 Z380 72)⟩,⟨(R Z1170 u24 24),Z4549,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1825,Z5357,Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6200,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z541,Z3765,(R (R Z7401 u16 16) u80 80),Z541⟩,⟨Z1341,Z4965,Z1341,Z1341⟩,⟨Z2047,(R (R Z5503 u60 60) u124 124),Z2047,Z2047⟩,⟨(R (R Z2786 u102 102) u126 126),Z6358,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4110 u60 60) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),Z714⟩,⟨Z1447,Z5103,Z1447,Z1447⟩,⟨Z2244,Z5658,Z2244,Z2244⟩,⟨Z3019,(R Z6620 u104 104),Z3019,Z3019⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3024 u60 60),Z6640,(R u1 Z9 1)⟩,⟨(R Z721 u80 80),Z4120,Z7492,(R Z721 u80 80)⟩,⟨Z1460,(R (R Z5112 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2253,Z5667,Z2253,Z2253⟩⟩,⟨⟨Z150,Z3351,Z6837,Z150⟩,⟨Z1003,(R (R Z4304 u60 60) u124 124),Z7734,Z1003⟩,⟨(R u93 Z1590 93),Z5228,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5964,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z406,Z3591,(R (R Z7075 u16 16) u80 80),Z406⟩,⟨(R u88 Z1177 88),Z4575,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1830,Z5363,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6212,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z546,Z3774,(R (R Z7406 u16 16) u80 80),Z546⟩,⟨Z1348,Z4978,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6368,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),Z6702,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4152,Z7548,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5137,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,(R (R Z5714 u60 60) u124 124),Z2290,Z2290⟩⟩,⟨⟨(R u72 Z185 72),Z3434,(R Z6857 u104 104),(R u72 Z185 72)⟩,⟨(R u88 Z1026 88),(R (R Z4357 u60 60) u124 124),(R Z7758 u64 64),(R u88 Z1026 88)⟩,⟨(R u88 Z1647 88),Z5257,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2493 49),Z6002,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z476,Z3641,(R (R Z7192 u16 16) u80 80),Z476⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4679,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1854,Z5408,Z1854,Z1854⟩,⟨Z2628,Z6266,Z2628,Z2628⟩⟩,⟨⟨Z565,Z3848,(R (R Z7437 u16 16) u80 80),Z565⟩,⟨Z1375,Z5011,Z1375,Z1375⟩,⟨Z2176,(R (R Z5539 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,Z6770,(R u65 Z64 65)⟩,⟨Z920,Z4195,(R Z7596 u64 64),Z920⟩,⟨(R u29 Z1501 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u38 Z265 38),Z3495,(R (R Z6886 u16 16) u80 80),(R u38 Z265 38)⟩,⟨(R u93 Z1082 93),Z4455,(R Z7790 u64 64),(R u93 Z1082 93)⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6062,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z501,Z3707,(R Z7266 u104 104),Z501⟩,⟨(R u29 Z1266 29),Z4904,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u38 Z1925 38),Z5439,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2678 u124 124),(R (R Z6309 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z594,Z3878,(R (R Z7454 u16 16) u80 80),Z594⟩,⟨Z1400,Z5059,Z1400,Z1400⟩,⟨Z2199,Z5587,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6528,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3316 u124 124) u126 126),Z6799,(R u1 Z101 1)⟩,⟨Z959,(R (R Z4242 u60 60) u124 124),(R Z7696 u64 64),Z959⟩,⟨(R Z1552 u126 126),Z5202,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2386 45),Z5853,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3540,Z6966,(R u72 Z328 72)⟩,⟨(R u88 Z1133 88),Z4511,(R Z7836 u64 64),(R u88 Z1133 88)⟩,⟨Z1800,Z5335,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6144,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z519,Z3738,(R Z7345 u104 104),Z519⟩,⟨Z1323,Z4939,Z1323,Z1323⟩,⟨(R u103 Z2021 103),(R (R Z5470 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u38 Z2750 38),(R (R Z6336 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4070,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,Z5082,Z1419,Z1419⟩,⟨Z2229,Z5639,Z2229,Z2229⟩,⟨(R (R Z2993 u124 124) u126 126),Z6576,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3042,(R Z6649 u64 64),(R u1 Z16 1)⟩,⟨(R Z745 u16 16),Z4126,Z7498,(R Z745 u16 16)⟩,⟨(R Z1464 u124 124),Z5117,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2266 u60 60),Z5692,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z164 u8 8),Z3359,Z6841,(R Z164 u8 8)⟩,⟨(R Z1010 u24 24),Z4322,(R Z7740 u64 64),(R Z1010 u24 24)⟩,⟨(R u93 Z1594 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z5972 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7084,(R u65 Z434 65)⟩,⟨(R u88 Z1181 88),(R (R Z4580 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1834,Z5369,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6222,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z3799,(R (R (R Z7410 u16 16) u64 64) u80 80),Z551⟩,⟨Z1353,Z4987,Z1353,Z1353⟩,⟨Z2150,Z5521,Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6386,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨Z35,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6722,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4167,Z7554,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5143,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2294 u124 124),Z5734,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z194,Z3454,(R Z6861 u104 104),Z194⟩,⟨(R u88 Z1032 88),Z4402,Z7763,(R u88 Z1032 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z483,Z3647,(R (R Z7196 u16 16) u80 80),Z483⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4691,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1864,Z5414,Z1864,Z1864⟩,⟨(R Z2650 u60 60),Z6276,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z573,Z3854,(R (R Z7441 u16 16) u80 80),Z573⟩,⟨Z1382,Z5037,Z1382,Z1382⟩,⟨Z2180,Z5550,Z2180,Z2180⟩,⟨(R (R Z2866 u24 24) u64 64),Z6444,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3260,(R (R Z6782 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z927,Z4207,(R Z7609 u104 104),Z927⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3501,(R (R Z6935 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1102,Z4467,(R (R Z7802 u64 64) u104 104),Z1102⟩,⟨(R Z1759 u102 102),Z5303,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z505,Z3713,(R (R Z7296 u16 16) u80 80),Z505⟩,⟨(R u93 Z1286 93),Z4911,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u38 Z1936 38),Z5448,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2682 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z601,Z3882,(R (R (R Z7460 u16 16) u64 64) u80 80),Z601⟩,⟨Z1406,Z5067,Z1406,Z1406⟩,⟨Z2211,(R (R Z5595 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6542,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R Z6805 u64 64),(R u65 Z115 65)⟩,⟨Z983,Z4252,(R Z7707 u104 104),Z983⟩,⟨(R u29 Z1556 29),Z5208,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3561,Z6986,(R u72 Z334 72)⟩,⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6172,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z530,Z3758,Z7383,Z530⟩,⟨Z1329,Z4955,Z1329,Z1329⟩,⟨(R (R u103 Z2026 103) u104 104),Z5493,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2764,(R (R Z6342 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4076,(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1427,Z5089,Z1427,Z1427⟩,⟨Z2237,(R (R Z5644 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2997 u126 126),Z6588,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3046 u124 124),Z6668,(R u65 Z21 65)⟩,⟨Z750,Z4136,Z7517,Z750⟩,⟨(R u29 Z1470 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z5698,Z2273,Z2273⟩⟩,⟨⟨(R u72 Z172 72),Z3403,(R Z6847 u64 64),(R u72 Z172 72)⟩,⟨Z1017,Z4345,(R Z7744 u104 104),Z1017⟩,⟨(R (R Z1627 u16 16) u24 24),Z5242,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5980,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z459,Z3617,Z7134,Z459⟩,⟨Z1200,Z4658,Z1200,Z1200⟩,⟨Z1838,Z5378,Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z3823,(R (R Z7417 u16 16) u80 80),Z557⟩,⟨Z1357,Z4998,Z1357,Z1357⟩,⟨(R Z2157 u46 46),Z5528,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u103 Z2823 103),Z6406,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3232 u61 61) u64 64),Z6742,(R u1 Z39 1)⟩,⟨Z883,Z4175,(R Z7565 u64 64),Z883⟩,⟨(R u93 Z1493 93),Z5150,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z6869,(R u65 Z227 65)⟩,⟨Z1042,(R (R Z4411 u60 60) u124 124),(R Z7773 u104 104),Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5271,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6022,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z491,Z3653,(R (R (R Z7201 u16 16) u64 64) u80 80),Z491⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4705,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1868,Z5425,Z1868,Z1868⟩,⟨(R Z2654 u60 60),Z6286,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z580,Z3861,(R (R (R Z7445 u16 16) u80 80) u104 104),Z580⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2184,(R (R Z5574 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u88 Z2873 88),(R Z6504 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨Z87,Z3299,(R (R Z6786 u16 16) u80 80),Z87⟩,⟨Z932,Z4226,Z7620,Z932⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5187 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2328 109),Z5785,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3509,(R (R Z6940 u16 16) u80 80),(R u72 Z287 72)⟩,⟨(R Z1118 u24 24),Z4487,(R Z7809 u104 104),(R Z1118 u24 24)⟩,⟨(R Z1763 u102 102),(R (R Z5311 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2525 49),(R Z6100 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z509,Z3719,(R (R Z7302 u16 16) u80 80),Z509⟩,⟨Z1304,Z4921,Z1304,Z1304⟩,⟨(R (R u38 Z1945 38) u46 46),Z5453,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u113 Z2720 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z611,Z3886,(R (R (R Z7464 u16 16) u80 80) u104 104),Z611⟩,⟨Z1410,Z5072,Z1410,Z1410⟩,⟨Z2215,Z5603,Z2215,Z2215⟩,⟨(R u62 Z2952 62),Z6552,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,Z6811,(R u65 Z125 65)⟩,⟨Z988,Z4266,Z7718,Z988⟩,⟨(R u29 Z1566 29),Z5216,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5870 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3572,(R Z7010 u104 104),(R u103 Z342 103)⟩,⟨Z1166,(R (R Z4542 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1822,Z5351,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z536,Z3762,Z7395,Z536⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨(R u38 Z2041 38),Z5499,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2783 u102 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z692 u16 16),Z4095,(R (R Z7481 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1441,Z5097,Z1441,Z1441⟩,⟨Z2241,(R (R Z5651 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3012,(R Z6608 u104 104),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3050 u124 124),Z6690,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4146,Z7532,(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),Z5131,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2281,Z5704,Z2281,Z2281⟩⟩,⟨⟨(R u72 Z178 72),Z3422,Z6851,(R u72 Z178 72)⟩,⟨(R u88 Z1021 88),Z4353,Z7748,(R u88 Z1021 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5247,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5992,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z471,Z3632,(R (R Z7173 u16 16) u80 80),Z471⟩,⟨(R u88 Z1231 88),(R (R Z4663 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6254,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z3829,(R (R (R Z7422 u16 16) u64 64) u80 80),Z561⟩,⟨Z1362,Z5006,Z1362,Z1362⟩,⟨Z2164,Z5535,Z2164,Z2164⟩,⟨Z2835,(R Z6420 u104 104),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3237 u61 61),(R Z6756 u104 104),(R u1 Z44 1)⟩,⟨Z901,(R (R Z4180 u60 60) u124 124),Z7583,Z901⟩,⟨(R u93 Z1497 93),Z5156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3467,(R Z6877 u64 64),Z247⟩,⟨(R u29 Z1057 29),Z4431,Z7777,(R u29 Z1057 29)⟩,⟨(R u38 Z1723 38),Z5276,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2513 113),Z6036,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z497,Z3674,Z7248,Z497⟩,⟨(R u88 Z1249 88),Z4720,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5430,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2673,(R (R Z6296 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z588 u16 16),Z3874,(R (R Z7450 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨Z2188,Z5580,Z2188,Z2188⟩,⟨(R u88 Z2881 88),Z6516,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3312 u124 124) u126 126),(R (R Z6791 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z941,Z4232,Z7630,Z941⟩,⟨(R u93 Z1529 93),Z5196,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z5843,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨Z314,Z3530,(R (R (R Z6945 u16 16) u64 64) u80 80),Z314⟩,⟨(R u88 Z1122 88),(R (R Z4502 u60 60) u124 124),Z7824,(R u88 Z1122 88)⟩,⟨Z1789,(R (R Z5324 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z513,Z3729,(R (R (R Z7306 u16 16) u64 64) u80 80),Z513⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨(R (R u38 Z1950 38) u46 46),Z5460,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2738,(R (R Z6328 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨Z615,Z4052,(R (R Z7469 u16 16) u80 80),Z615⟩,⟨Z1414,Z5076,Z1414,Z1414⟩,⟨Z2222,(R (R Z5614 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u62 Z2965 62),Z6561,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3333,(R Z6817 u64 64),(R u65 Z129 65)⟩,⟨Z993,Z4294,(R Z7726 u64 64),Z993⟩,⟨(R u93 Z1580 93),Z5221,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5956,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3581,(R Z7030 u64 64),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1171 u24 24),Z4551,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1826,Z5358,Z1826,Z1826⟩,⟨(R u49 Z2577 49),(R Z6204 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z542,Z3767,(R (R Z7402 u16 16) u80 80),Z542⟩,⟨Z1344,Z4968,Z1344,Z1344⟩,⟨(R (R Z2055 u8 8) u39 39),Z5505,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2787,Z6360,Z2787,Z2787⟩⟩,⟨⟨Z715,(R (R Z4111 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z715⟩,⟨Z1450,Z5104,Z1450,Z1450⟩,⟨Z2246,Z5659,Z2246,Z2246⟩,⟨(R Z3020 u60 60),Z6630,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38259 ok38259)
