import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 1297089473536073758) (lf 1135001674298916908) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8412670170696942895236) (lf 738675560435449868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 747687703466000420) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188989884648439812) (lf 864780749122306076) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 9298023790048298139676) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 90170356006948) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 1044953867785797712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87420906365067) (lf 107214598553654) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 963882481718313036) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438565960) (lf 138004682096720) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3219847)) (node (node (lf 118208171548823) (lf 11275468926) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 9298077853035035983936) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 9003056020057410568204) (lf 1843423) (lf 1843423)) (lf 3359031))) (node (node (node (lf 1204363) (lf 11275624592) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 1135007171857055798) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047159881) (lf 1098963530625744908) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023324234301610) (lf 1098969576328527910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187435657) (lf 1008895937332641822) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 900812295054622750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 1130533259983028262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1112522164304265398)) (node (node (lf 79724123619464) (lf 918844280247222307) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 1130538761970434152) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 119307280507017) (lf 100065222836278) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 9298122893429356281928) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 9002749779680795328532) (lf 876647) (lf 876647)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 138551552508028) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 1008922874964869204) (lf 96218610196615) (lf 96218610196615)) (node (lf 118760746287240) (lf 1062934734143586324) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 1107993268392067120) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 123158389915744) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 1134993975972691998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 138004547862576) (lf 134704470204565) (lf 134704470204565)) (lf 7852597305)) (node (node (lf 10182981059645553156100) (lf 86871620321310) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655861) (lf 7379562419573154644020) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 738665111048454152) (lf 2056403) (lf 2056403)) (lf 3408159)) (node (node (lf 1302683) (lf 1135023663994601556) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 698136016694919176) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1098960780235505686) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 73735) (lf 109961363914787) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 864783497901375516) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 90170355646496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 1044936275599687736) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293082253) (lf 900827139535339566) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 1008906383364194358) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 1130538758749208632) (lf 135804250415255) (lf 135804250415255)) (lf 1139548160517701820)) (node (node (lf 7822122132367603810436) (lf 900805697045331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864792845495894168) (lf 9298023804341949300790) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305037) (lf 1107960283043332104) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 1302559) (lf 900806797093830686) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 972862740790706184) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 135247849455648) (lf 15906676933) (lf 15906676933)) (lf 3195235)))) (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 95667713196078) (lf 1351843) (lf 1351843)) (node (lf 179226167279622) (lf 828747552983023628) (lf 179226167279622) (lf 179226167279622)) (node (lf 1908841) (lf 828752496758816804) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 918841536836894748) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124849165) (lf 7896107269240841109532) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513262256791060552) (lf 1098968479434702884) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041812513849524) (lf 1062977062656868432) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96216999387271) (lf 918841539252813888) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 1008922876038611028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1130531064315183192) (lf 123709622509769) (lf 123709622509769)) (lf 3318163)) (node (node (lf 100615985488007) (lf 864785696119324716) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 9298113881832055013440) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 78068547059726) (lf 1826975) (lf 1826975)) (lf 3178809))) (node (node (node (lf 1597587) (lf 95668451541038) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1008911879848591424) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1044920335231418382) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 9076680881059448520742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7379382255801213173892) (lf 95668787241006) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060967) (lf 819742002056183838) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530437) (lf 1130538757541249062) (lf 119311307530437) (lf 119311307530437)) (lf 7986913385)) (node (node (lf 1204243) (lf 1008916280780783688) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 810743598894448686) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 1108015261108060268) (lf 778267) (lf 778267)) (lf 3490067)) (node (node (lf 119309428007061) (lf 1008911879311720512) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 1135017065716875336) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 828743700665794580) (lf 1990885) (lf 1990885)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 107212853936156) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 1135024764043100246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1130537656821645332) (lf 1663051) (lf 1663051)) (node (lf 1648386740300070958) (lf 134148203872304) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 42334217805837) (lf 13087604862) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 1008900885806055468) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9002984002601856041108) (lf 135248185573424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 729145)) (node (node (lf 99516339626131) (lf 98966248226868) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 864790092957876276) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 828737103596027912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178785)) (node (node (lf 18143888187405) (lf 117657408880726) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 85221278220296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 90165322481696) (lf 7047258149) (lf 7047258149)) (lf 3490133))) (node (node (node (lf 2617434119) (lf 116561320018004) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468516) (lf 1134999475544096796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472097464516) (lf 138001863180320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056519836713138) (lf 972885277557784644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6346382602072256233604) (lf 864790095440904244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 954868685393788992) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568621101206) (lf 1044942876092203076) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1040509)) (node (node (lf 7822230220957885309060) (lf 819742003264143390) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 9298059833138968330294) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 666609716033650700) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 86441664369572064459407374) (lf 86871620173854) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565911115726917) (lf 1062934733338279944) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15369543845) (lf 1044942872669356064) (lf 15369543845) (lf 15369543845)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 954862087250280500) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 85221547048972) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 972867685371740196) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187370119) (lf 89620667678748) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 882796796832153638) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1108015258624950352) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745239183) (lf 963877535526600768) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 138549740421244) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307448473) (lf 1130538760896692312) (lf 119311307448473) (lf 119311307448473)) (lf 3547567)) (node (node (lf 7896026205551489900690) (lf 864786795630952494) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107765) (lf 963875881829974080) (lf 8389107765) (lf 8389107765)) (node (lf 6510223393) (lf 738668409583337486) (lf 6510223393) (lf 6510223393)) (lf 3309881))) (node (node (node (lf 1409359877) (lf 100066498052150) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 954873082366558280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 137998641790996) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726061) (lf 9076897053841562697766) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454317793767399556) (lf 107215269986368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 96218744414351) (lf 9298023791147809767454) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510599237829) (lf 138001863180336) (lf 121510599237829) (lf 121510599237829)) (lf 974905)) (node (node (lf 12013707411) (lf 112163273293900) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 8559919828922833928200) (lf 1810635) (lf 1810635)) (lf 3277079)) (node (node (lf 972878684850667668) (lf 954873081829687368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 1008922873220038740) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1098959680724140052) (lf 1892547) (lf 1892547)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 13087604888) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 138548666679420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 1130504671606538262) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 1108016358136594480) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 900827139401121836) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 900818892795478068) (lf 3691421747) (lf 3691421747)) (node (lf 5973401683) (lf 101165472284728) (lf 5973401683) (lf 5973401683)) (lf 2072827)) (node (node (lf 117108525703317) (lf 116558434271316) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107875993) (lf 9298059832039456702516) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 8560172030501967134728) (lf 8389402717) (lf 8389402717)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 774704908015599644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543137) (lf 85221278351368) (lf 4362543137) (lf 4362543137)) (node (lf 7852564549) (lf 91264834125856) (lf 7852564549) (lf 7852564549)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 123158389784672) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 9297933718055750565916) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 138004279394336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 1107993268392165444) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046286980775231620) (lf 1135006073083625524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 105564391587904) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 1130537660042870852) (lf 5973401685) (lf 5973401685)) (lf 1040449)) (node (node (lf 10256632915856606773254) (lf 86871083302942) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 1008906380545622070) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 8560036924712169029644) (lf 16980353181) (lf 16980353181)) (lf 3178801)) (node (node (lf 999886538786652302) (lf 112161461567564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565911115702276) (lf 1098963530357309448) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047274535) (lf 134148203872288) (lf 7047274535) (lf 7047274535)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608674) (lf 864791194214334518) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4899512329) (lf 1062934733606715404) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 1098968476817162276) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499205) (lf 864780749256523806) (lf 110510650499205) (lf 110510650499205)) (node (lf 846771849111306380) (lf 1134992876461064220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1130522264866586662) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805995245751) (lf 9076870070726705397868) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6420178585566483398790) (lf 1135012670153392192) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 977398781112287384) (lf 1130534363923857512) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260681)) (node (node (lf 84122774184073) (lf 1135006071808557108) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 8265060189303468556360) (lf 12953559221) (lf 12953559221)) (node (lf 15101313244) (lf 675621313334919188) (lf 15101313244) (lf 15101313244)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 112163273441356) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1008918476918358092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 85222083919892) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484269) (lf 107757508788272) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 116561320149076) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 900806795349000222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 138003205521456) (lf 119311307415701) (lf 119311307415701)) (lf 958569)) (node (node (lf 46731190509573) (lf 123158389571680) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 8265096203806836424750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 675614716265152520) (lf 1827019) (lf 1827019)) (lf 3473693)) (node (node (lf 237595) (lf 109960827486280) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 1135030259856408672) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 9076861015148939018260) (lf 1925283) (lf 1925283)) (lf 3440973))) (node (node (node (lf 1105927) (lf 98966986489908) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 711654511487467548) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 1130531059885998102) (lf 59928820162629) (lf 59928820162629)) (node (lf 1949932) (lf 8560172056890246201400) (lf 1949932) (lf 1949932))) (node (node (lf 112710479093899) (lf 1135001675037114412) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 98967321821236) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1062950677531951160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852565098911132447113276)) (node (node (lf 99516339626117) (lf 10201727102) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288604825) (lf 1135006070600597556) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369933) (lf 972852292208951304) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 990878240020267148) (lf 1134992878205894684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567420) (lf 882790748243132424) (lf 12953567420) (lf 12953567420)) (node (lf 16443580645) (lf 107756703318048) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 13087473790) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 15973564558) (lf 135248185573408) (lf 15973564558) (lf 15973564558)) (node (lf 68727329169461) (lf 9003056050843736145988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448981879698046982) (lf 918841538581725238) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 1008916278968844360) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 127553751547984) (lf 53332287332425) (lf 53332287332425)) (lf 794689)) (node (node (lf 100615582834835) (lf 109962438246472) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 8265042170506912530496) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 882782498147827724) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 53328528793629) (lf 11275534462) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 698139315498287116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1108013059601661984) (lf 7986798631) (lf 7986798631)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 1297089473536073756) (lf 94568201568300) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8412670172895966150788) (lf 747682759690207244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 9002758795676143108132) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989884648439812) (lf 878307490923020316) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 864776898818342940) (lf 26941055082509) (lf 26941055082509)) (node (lf 184723389907016) (lf 137999715794980) (lf 184723389907016) (lf 184723389907016)) (node (lf 139104664330421) (lf 1062968266563715152) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387275) (lf 900825489529700416) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 1008918477992099916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 138005084799056) (lf 123709622509781) (lf 123709622509781)) (lf 3227907)) (node (node (lf 100615582834823) (lf 783720902826508332) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056363) (lf 918839885556187200) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 9003074034455920082956) (lf 15101321375) (lf 15101321375)) (lf 3408183))) (node (node (node (lf 1335435) (lf 13087604880) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 100065759707190) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973286921) (lf 1130537656284774412) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 1107976775717486630) (lf 1941613) (lf 1941613))) (node (node (lf 110512261177481) (lf 89620801896478) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 1008898686111711262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 1071947981182058534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805122822326)) (node (node (lf 9731948684) (lf 918844288233209928) (lf 9731948684) (lf 9731948684)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 1130534364192292972) (lf 1007709) (lf 1007709)) (lf 3244301)) (node (node (lf 119309428007063) (lf 900825488254632000) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 963880279876485192) (lf 12685058205) (lf 12685058205)) (node (lf 13060808272824844976162) (lf 747678907372978196) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 10939924606) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 1135023664531472468) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556839309448) (lf 1130533258775068692) (lf 127556839309448) (lf 127556839309448)) (node (lf 1648386740300103782) (lf 118753162035248) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 24740957888523) (lf 138549740724348) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416622125) (lf 810742502201393196) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 134150821412912) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852466233)) (node (node (lf 86321931657363) (lf 11275534480) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 7822284277342989189172) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 882780298319101960) (lf 1728667) (lf 1728667)) (lf 3440927)) (node (node (lf 1269907) (lf 116557897252948) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 698139315229851656) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 882787995705966614) (lf 7315726437) (lf 7315726437)) (lf 3375445))) (node (node (node (lf 1543626759) (lf 109962102767688) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 918826693429919772) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 137999849668640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 1098979471933440056) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479126669) (lf 1135002774548742190) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 100066833449014) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917878962176150) (lf 107762542051396) (lf 999917878962176150) (lf 999917878962176150)) (lf 9335178535360133824700)) (node (node (lf 7822230220957885309074) (lf 918820095554846748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864792845361676440) (lf 864791192469504054) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980386013) (lf 8560262102494514708488) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 18144022421519) (lf 963857191877132318) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728707) (lf 1130522262853320712) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 882806686598234144) (lf 15906676901) (lf 15906676901)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 819754098428919860) (lf 1368227) (lf 1368227)) (node (lf 179227241021446) (lf 1130504670935449612) (lf 179227241021446) (lf 179227241021446)) (node (lf 1621353597059760200) (lf 882795692287361060) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 92918464454791) (lf 1008895937198424092) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403915789) (lf 8265042150715703230492) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 91269867372582) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 1099005860212703312) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731956871) (lf 954868685058244672) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 117659019493462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 1062968269717995608) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)) (node (node (lf 118209782210711) (lf 900814493138354220) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 954868682575216704) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 828740400520101902) (lf 1843297) (lf 1843297)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 107214061830190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1135012669415194688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1062934733740933134) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944442740780) (lf 972868784883367974) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7379454313395251101828) (lf 98967322124340) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 7379562407478526738462) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771155) (lf 101165472088112) (lf 134704738771155) (lf 134704738771155)) (lf 7986913337)) (node (node (lf 1543675923) (lf 1135017070347386952) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 7896026214343152943150) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1130538762238869612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195157)) (node (node (lf 119309428007049) (lf 1135012668878323776) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 8265096220299510841420) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 882786896194338836) (lf 1876163) (lf 1876163)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 89620802109470) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 117657945751638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181279307) (lf 1130538756333289492) (lf 7181279307) (lf 7181279307)) (node (lf 1958123) (lf 1099005860212703280) (lf 1958123) (lf 1958123))) (node (node (lf 9887652997285959254020) (lf 810742501865848876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062790702) (lf 94569275310124) (lf 167130062790702) (lf 167130062790702)) (node (lf 9003002017000365523092) (lf 138005219033136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7047159865)) (node (node (lf 117108525670547) (lf 100065759854646) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974297) (lf 7527172400960118521908) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 9076626821371245559816) (lf 1810525) (lf 1810525)) (lf 3211553)) (node (node (lf 51129505521685) (lf 123154967019616) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581121) (lf 738675560167014408) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1098968476816801824) (lf 7852630117) (lf 7852630117)) (lf 3539285))) (node (node (node (lf 188423) (lf 117658684162134) (lf 188423) (lf 188423)) (node (lf 1044928033423917192) (lf 92369446748188) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990904631520952460) (lf 10402529312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 1044942872669454404) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 900827139937992756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 963875884648546368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 1130531062973005892) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523849825)) (node (node (lf 1237015) (lf 864777999537930270) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 900819989488533558) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1107962482066194444) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 105014031999119) (lf 94569275523116) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953868503918762827780) (lf 1130533257969762312) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892455) (lf 1107993268392067104) (lf 1892455) (lf 1892455)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 1008905282778824756) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416069) (lf 972862741059141644) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 1044925280483409956) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261111943) (lf 107212853723164) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 8265060165114212745244) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 1108019656671526992) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671480971) (lf 1008911880586788928) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930791) (lf 7527082324569524437036) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622395033) (lf 1062977065811017832) (lf 123709622395033) (lf 123709622395033)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 900818891184865332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 9298167925027583557696) (lf 4094009373) (lf 4094009373)) (node (lf 106389051217826615441096736) (lf 9002749776382260445198) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 105564056191040) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1008916277895102536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 828747553519894548) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484325) (lf 882806686598234160) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 109964250382408) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 864777998329970718) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 10402529328) (lf 134705007239381) (lf 134705007239381)) (lf 7986815065)) (node (node (lf 7748434236364146507923) (lf 1135023665269669972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 864786794422992942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 7231790284410349322248) (lf 2056413) (lf 2056413)) (lf 3375389)) (node (node (lf 972878684850667656) (lf 963880281084444744) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 1135023662786642004) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1107966880113098772) (lf 1892515) (lf 1892515)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 94568939978796) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 7379409283991684235292) (lf 101716168335525) (lf 101716168335525)) (node (lf 1925323) (lf 1130511268676403222) (lf 1925323) (lf 1925323)) (node (lf 1958063) (lf 1108019656671526960) (lf 1958063) (lf 1958063))) (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 918833291304992820) (lf 12282405043) (lf 12282405043)) (node (lf 7986683991) (lf 138001057972280) (lf 7986683991) (lf 7986683991)) (lf 2056435)) (node (node (lf 99516071190661) (lf 117657945899094) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703145) (lf 900818889976905780) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321693) (lf 8707745983091911983112) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 85837127663780156267462668) (lf 810733705034629148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362477601) (lf 137997836484616) (lf 4362477601) (lf 4362477601)) (node (lf 7852564517) (lf 972868784883023904) (lf 7852564517) (lf 7852564517)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 138549405089916) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 774704906270769180) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 129752774836256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566517) (lf 8560262135479863541828) (lf 8389566517) (lf 8389566517))) (node (node (lf 7527046286980976582788) (lf 98966986276916) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322573461) (lf 918844286421270600) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 1107993270875504708) (lf 53332287348809) (lf 53332287348809)) (lf 8523620417)) (node (node (lf 10256777031044682629126) (lf 94569275457580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 1135007170112225334) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 9002758782482003574796) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 999903581552459926) (lf 117659019706454) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 1130537656016338952) (lf 117111747322053) (lf 117111747322053)) (node (lf 909415) (lf 135247849717792) (lf 909415) (lf 909415)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 900819991233364022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 1130533258238197772) (lf 5973352521) (lf 5973352521)) (node (lf 7449976939) (lf 1107975676206120996) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 878307491057238046) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 783718704742776862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 1044926383417786406) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259798) (lf 9076897092324469669996) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 79724190736521) (lf 1135014321366990912) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 864785694911365164) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 1099005862830047336) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)) (node (node (lf 101715094462613) (lf 98965711208500) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 8265096218100487585864) (lf 12953559213) (lf 12953559213)) (node (lf 15101313240) (lf 972858889278324756) (lf 15101313240) (lf 15101313240)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 116557896908835) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1135019266484961356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 137998642053140) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 972885277557686320) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 117659019796566) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 8265060166213724373022) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 127553751547952) (lf 134704738771093) (lf 134704738771093)) (lf 958553)) (node (node (lf 46732801187861) (lf 138549404876924) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1008901982499110958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 882780298318970888) (lf 2056415) (lf 2056415)) (lf 3490077)) (node (node (lf 253979) (lf 954875280852942924) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 10402881584) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 82468741054486) (lf 1990851) (lf 1990851)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 100066498117686) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 774711505353801756) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 1062934734277804054) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949928) (lf 9002893914660080746552) (lf 1949928) (lf 1949928))) (node (node (lf 86321394720901) (lf 94568939765804) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 900819992307105846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 1130533261190987832) (lf 119311441748119) (lf 119311441748119)) (lf 1139548161054703836)) (node (node (lf 117108525670533) (lf 92369446895644) (lf 117108525670533) (lf 117108525670533)) (node (lf 864792845495992488) (lf 7379562420672666271798) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241755165) (lf 1044909887320621064) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 990895282651873428) (lf 85772108546076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953567416) (lf 1130511267736879112) (lf 12953567416) (lf 12953567416)) (node (lf 15638241477) (lf 118753161773088) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 1122313) (lf 734173611149213724) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7379562406379015110684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 138005219033120) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664576213) (lf 9076843027138708570180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1215988393071165446) (lf 963877534855512118) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025301) (lf 1135017068535447624) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 138004279394384) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 118207768879251) (lf 112161461502028) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 9298059838636526469184) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1044912086343876620) (lf 6376054815) (lf 6376054815)) (lf 3473717)) (node (node (lf 53330676293663) (lf 900814493675225132) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843815) (lf 1108015258624950304) (lf 843815) (lf 843815)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 303139) (lf 900815593186852910) (lf 303139) (lf 303139)) (node (lf 6912925769) (lf 85221546786828) (lf 6912925769) (lf 6912925769)) (node (lf 16040911015) (lf 90165322580004) (lf 16040911015) (lf 16040911015))) (node (node (lf 145140366778374) (lf 900809546141335580) (lf 145140366778374) (lf 145140366778374)) (node (lf 59926672416805) (lf 7527172387765978988572) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580940) (lf 1044925283906158628) (lf 184724396580940) (lf 184724396580940)) (node (lf 1135041812513980628) (lf 1071975465952673872) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956875) (lf 900827140743299136) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 1135019267558703180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 138005219033168) (lf 119311441764553) (lf 119311441764553)) (lf 3260675)) (node (node (lf 118207768879239) (lf 810742500590780460) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 7896161332227578953792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 9076861010750892507148) (lf 1827031) (lf 1827031)) (lf 3424567))) (node (node (node (lf 1597579) (lf 94568939913260) (lf 1597579) (lf 1597579)) (node (lf 125905424130181) (lf 900825488791502912) (lf 125905424130181) (lf 125905424130181)) (node (lf 7047028745) (lf 1130538755796418572) (lf 7047028745) (lf 7047028745)) (node (lf 68726792233005) (lf 8560172046994641551398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261243017) (lf 94569275613228) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 92369580965918) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 1130537658029604902) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1112522164304265398)) (node (node (lf 9731948680) (lf 963880284506996808) (lf 9731948680) (lf 9731948680)) (node (lf 101717107859607) (lf 9298077842039919706156) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 1099008061853302892) (lf 761883) (lf 761883)) (lf 3162383)) (node (node (lf 101715094446217) (lf 918839886764146752) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091061) (lf 9298167929425630068808) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 13087408254) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 116558434123860) (lf 127004935774343) (lf 127004935774343)) (node (lf 127557845983368) (lf 1130534358286712852) (lf 127557845983368) (lf 127557845983368)) (node (lf 1648378493627318318) (lf 127550328799280) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 42333143932939) (lf 138551552704636) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 900814494748966956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8117540287063797563540) (lf 138005084799024) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 860249)) (node (node (lf 99516071190675) (lf 94568201715756) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 8265006135112823734324) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 74772159791112) (lf 2056395) (lf 2056395)) (lf 3490079)) (node (node (lf 1269899) (lf 1008923973939626070) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130484879457419272) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 9076861016248450646038) (lf 7852597349) (lf 7852597349)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 112163273506892) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 954855490448949276) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 10402267168) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1107986671322398776) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552868493) (lf 95668451393582) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 900825489865244736) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 138001863278660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800687)) (node (node (lf 7822230218758660702340) (lf 85771571675164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 8707908112678497615880) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 86441664369572614550798358) (lf 1008893188150919198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1044920334828765192) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1107986671322202144) (lf 16443547845) (lf 16443547845)) (lf 3178857)))) (node (node (node (node (lf 9518673074317735018500) (lf 3441021) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1400995) (lf 900818891721736244) (lf 1400995) (lf 1400995)) (node (lf 1468229559387750406) (lf 882790748511567884) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 15638257865) (lf 7969876235535350530084) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499207) (lf 1134996726765027356) (lf 110510650499207) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 9298059818845317169180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 137999849750566) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 1108013059601662032) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96217938927759) (lf 954870336271843392) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 1135030262674980960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 1130533263338471512) (lf 119311441666201) (lf 119311441666201)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 918828891647868972) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 8265105220901695832128) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 882783596853854222) (lf 53332287299617) (lf 53332287299617)) (lf 3227961))) (node (node (node (lf 1089541) (lf 98965710602275) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 105563317846080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 738675560972320788) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484331) (lf 1062940778772955174) (lf 16980484331) (lf 16980484331))) (node (node (lf 7379454317793297612932) (lf 100066833752118) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 7527136360068471586846) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 138001057775664) (lf 119311307530389) (lf 119311307530389)) (lf 974953)) (node (node (lf 82814444134824463330082835) (lf 109964250038344) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 8264961095818015064110) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 1108016360619688046) (lf 1827037) (lf 1827037)) (lf 3277077)) (node (node (lf 828746454143238280) (lf 105562780975168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8265105227498765598796) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9002893894868871446548) (lf 1876131) (lf 1876131)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 107212988153886) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1135030261601239136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996939) (lf 85222217875478) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 1099008059235991600) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474035109892) (lf 878307491996762156) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 167130062790700) (lf 1008901985317683246) (lf 167130062790700) (lf 167130062790700)) (node (lf 9003002018649834291348) (lf 882806692436803640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1024123)) (node (node (lf 86321931657349) (lf 105563317993536) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719529) (lf 7822320306140008218676) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 882780299124572168) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 85835946946058649289785356) (lf 138548129808508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35737953509409) (lf 747682759421771784) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693637) (lf 1107975676205760544) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 319495) (lf 117660831645782) (lf 319495) (lf 319495)) (node (lf 1044936279962468488) (lf 7527046286976412385308) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062962225558880396) (lf 16844980256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679253) (lf 1062957271447371844) (lf 7852679253) (lf 7852679253))) (node (node (lf 7527046280383705464964) (lf 954862087988478004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 1008911880922333248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1062957274601717828) (lf 1777753) (lf 1777753)) (lf 8523849793)) (node (node (lf 30238650327047) (lf 900806796556959774) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548459) (lf 8265060179407863906358) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 738667310071709708) (lf 16980353229) (lf 16980353229)) (lf 3506477)) (node (node (lf 122606218043535) (lf 100066833662006) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940561512800755716) (lf 1071941932593037320) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449944167) (lf 127550328799264) (lf 7449944167) (lf 7449944167)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1135006072345428020) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1044920335097200652) (lf 5973286981) (lf 5973286981)) (node (lf 15638012073) (lf 1062939679261327396) (lf 15638012073) (lf 15638012073))) (node (node (lf 84122371432581) (lf 92369916772382) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 963856090620674076) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 91269867634726) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 9076861052532334362712) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671480967) (lf 1008913531800387648) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638600) (lf 1130533264412213352) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 918833289694380084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 1008911878103760960) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1107963581577953294) (lf 123709958095064) (lf 123709958095064)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 107215269789760) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1135017067461705800) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 882790749048438804) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 101160438923312) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 112163273637964) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 8265042151815214858270) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510599237781) (lf 16844980272) (lf 121510599237781) (lf 121510599237781)) (lf 7986815033)) (node (node (lf 1220629) (lf 1135030262339436640) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8265042160611307880494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 666607517010395144) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 972878684850651272) (lf 1008916277358231624) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341879) (lf 1008923972731666518) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 9003056024455457079316) (lf 1990891) (lf 1990891)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 107213927677996) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 7526983236581629083676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 137998776270870) (lf 1663115) (lf 1663115)) (node (lf 16040960233) (lf 882806687403638840) (lf 16040960233) (lf 16040960233))) (node (node (lf 112709673787531) (lf 918841537910636588) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 954862088324022324) (lf 12148170899) (lf 12148170899)) (node (lf 5973401623) (lf 1130522266074546232) (lf 5973401623) (lf 5973401623)) (lf 2056427)) (node (node (lf 117108257235077) (lf 123155504037984) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 9298122882434240004148) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 9002893888271801679880) (lf 6241820749) (lf 6241820749)) (lf 3260709)) (node (node (lf 103914386137229) (lf 900805697582202908) (lf 103914386137229) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 828747552714588168) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 1071947978161569824) (lf 6778560549) (lf 6778560549)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 138551552573564) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 783712105525526556) (lf 11611234443) (lf 11611234443)) (node (lf 15973728458) (lf 135247849324571) (lf 15973728458) (lf 15973728458)) (node (lf 7852564565) (lf 8781623064364780814404) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 954873083440300104) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 1130538759554515012) (lf 6510288983) (lf 6510288983)) (lf 1024097)) (node (node (lf 10256777044238822162438) (lf 95668787085358) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 7822320312737077985344) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 828739301008605196) (lf 8523620447) (lf 8523620447)) (lf 3309873)) (node (node (lf 999903581552459918) (lf 123156577845344) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 1107970729612066824) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1071975465952673824) (lf 7449927719) (lf 7449927719)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 10201727011) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 963870386016665654) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047094345) (lf 1071941932861472780) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 9003056033251550101540) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 900827138461597726) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 810740302507048990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 1130531060959739942) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 9076897093423981297774) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724123619464) (lf 105564056043584) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7527172396562072010796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627771322520) (lf 1130537662458789992) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326217)) (node (node (lf 119307280507029) (lf 900819990696493110) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559197) (lf 9298113886230101524552) (lf 12953559197) (lf 12953559197)) (node (lf 15101296856) (lf 1107966880112705556) (lf 15101296856) (lf 15101296856)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 116561319952468) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 112160387612748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 1044920335634071572) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 1044942872669356080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 117660831776854) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 963857190132301854) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510330671253) (lf 138004279394352) (lf 121510330671253) (lf 121510330671253)) (lf 958521)) (node (node (lf 10182981046450943836164) (lf 138551552360572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 74772159660040) (lf 1826971) (lf 1826971)) (lf 3522845)) (node (node (lf 221203) (lf 1135019265948090444) (lf 221203) (lf 221203)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1107967979624333334) (lf 1990819) (lf 1990819)) (lf 3178833))) (node (node (node (lf 1543577607) (lf 105564056256576) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 783718704608559132) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 1130537656955863062) (lf 59928820162573) (lf 59928820162573)) (node (lf 1933544) (lf 9076680890955053170744) (lf 1933544) (lf 1933544))) (node (node (lf 95117487743109) (lf 107213927465004) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 918834390816620598) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1130534360702631992) (lf 135804653084887) (lf 135804653084887)) (lf 1139548161054703804)) (node (node (lf 117110136348821) (lf 774704907478728732) (lf 117110136348821) (lf 117110136348821)) (node (lf 864792845495992472) (lf 7896071254737473241142) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369885) (lf 1062924286098538504) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 990895282651873420) (lf 92369581178910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953551032) (lf 85221278613512) (lf 12953551032) (lf 12953551032)) (node (lf 15638241445) (lf 130849266073632) (lf 15638241445) (lf 15638241445)) (lf 3473761))) (node (node (node (lf 145136138895364) (lf 92369916755996) (lf 145136138895364) (lf 145136138895364)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 15973728398) (lf 90170355744804) (lf 15973728398) (lf 15973728398)) (node (lf 139104664576181) (lf 9076861041537218084932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1215997189164187654) (lf 1008906383028650038) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 109962438099016) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 129752774836304) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 87421443301511) (lf 117659019640918) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 900825487046672448) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1062926485121794060) (lf 8523603999) (lf 8523603999)) (lf 3506485)) (node (node (lf 53330676293661) (lf 918828892184739884) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 698140415009931276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1108016358136594464) (lf 16040927463) (lf 16040927463)) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 319523) (lf 1008901984243941422) (lf 319523) (lf 319523)) (node (lf 5839069191) (lf 76974068727820) (lf 5839069191) (lf 5839069191)) (node (lf 16577781927) (lf 1098968476816900132) (lf 16577781927) (lf 16577781927))) (node (node (lf 145140366778372) (lf 900827138327379996) (lf 145140366778372) (lf 145140366778372)) (node (lf 59926672416781) (lf 7822320292945868685340) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580936) (lf 1062939682415673380) (lf 184724396580936) (lf 184724396580936)) (node (lf 1135041812513980596) (lf 1108004263508508752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87420906365063) (lf 918839888039215168) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 112161461354572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 1044953871208480856) (lf 119311441764505) (lf 119311441764505)) (lf 3293443)) (node (node (lf 118209782161559) (lf 819749699845537836) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 9002677718788222386190) (lf 14967038111) (lf 14967038111)) (lf 3506487))) (node (node (node (lf 1335443) (lf 107213927612460) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 963875883574804544) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 85221681266702) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429788191944845590604) (lf 9002893904764476096550) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 6198790635083801870468) (lf 107213927809068) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 1107976778201088038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974965)) (node (node (lf 9731932296) (lf 1008916278633300040) (lf 9731932296) (lf 9731932296)) (node (lf 135802102669479) (lf 1008900882987483180) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 1130537662727225452) (lf 778323) (lf 778323)) (lf 3244303)) (node (node (lf 119307280490633) (lf 963875883037933632) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 1008916276150272072) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1098959680723877908) (lf 1925349) (lf 1925349)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 89620667891740) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 1008923974476496982) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296242312) (lf 1098963531162615828) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1648386740300103726) (lf 129749620490288) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 42333143932933) (lf 11275624574) (lf 42333143932933) (lf 42333143932933)) (node (lf 167129056133164) (lf 918828893258481708) (lf 167129056133164) (lf 167129056133164)) (node (lf 9003002018649834406036) (lf 135250333057072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 860217)) (node (node (lf 117108257235091) (lf 95667713343534) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405158271937331252) (lf 9298023803242437673012) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131)) (lf 3522847)) (node (node (lf 1286173) (lf 1135024763506229334) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 698140414741495816) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 9076897045045469675542) (lf 7047258181) (lf 7047258181)) (lf 3424597))) (node (node (node (lf 122887) (lf 116559172534356) (lf 122887) (lf 122887)) (node (lf 828755251310133384) (lf 1008898685977493532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886822541) (lf 107762541953056) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 9076861034940148318264) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552966797) (lf 819754099167117364) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 918839888374759488) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108004270019068054) (lf 1130522266879852612) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 115457101795695841518534718)) (node (node (lf 7822230220957683957892) (lf 92369581113374) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 8265042165009354391606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 9076861008551869251592) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 86441664369572614550798350) (lf 1134993977717522462) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1130531058946473992) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 107757508788256) (lf 16443547813) (lf 16443547813)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 918833290231250996) (lf 1466531) (lf 1466531)) (node (lf 179227241136134) (lf 1130511268005314572) (lf 179227241136134) (lf 179227241136134)) (node (lf 15638257833) (lf 9002893903664964468772) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325703) (lf 1135014318951071772) (lf 92919001325703) (lf 92919001325703)) (node (lf 90673421238059478307651596) (lf 900805695837372444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1130504672680280102) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1071986461069115472) (lf 2023543) (lf 2023543))) (node (node (lf 10671497359) (lf 963875884313002048) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 123156577632352) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 1130537661385048152) (lf 123709622493337) (lf 123709622493337)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 1008900884195442732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 9298122889031309770816) (lf 4094074909) (lf 4094074909)) (node (lf 6510288929) (lf 1107963581577822222) (lf 6510288929) (lf 6510288929)) (lf 3277113))) (node (node (node (lf 872488965) (lf 98966986424372) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 918844285347528776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 85222083657748) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 9076861025044543668262) (lf 15906726093) (lf 15906726093))) (node (node (lf 7379454317793767399558) (lf 105564391891008) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 91277957943850287122169870) (lf 8265006123018195828766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 107762541953072) (lf 117112149942421) (lf 117112149942421)) (lf 974937)) (node (node (lf 10134659219) (lf 963882483530252364) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 819750798149206062) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (lf 3162391)) (node (node (lf 972861642219094152) (lf 918844284810657864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 1008918475173527628) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1044916484390387732) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 11275624600) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 123155503890528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679563) (lf 137998776008726) (lf 1679563) (lf 1679563)) (node (lf 1958119) (lf 1108015258624950320) (lf 1958119) (lf 1958119))) (node (node (lf 9887797121270128132100) (lf 900814494413422636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 864790095776448564) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 99516339658901) (lf 109961364504648) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719513) (lf 8265042163909842763828) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 7969876220142187741192) (lf 6510321741) (lf 6510321741)) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 92369446961180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543153) (lf 1130494775062216712) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 91262686642208) (lf 7315693605) (lf 7315693605)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 123156242301024) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 8264916049926136627228) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472097464460) (lf 127553751547936) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329415253) (lf 1098986069003206724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7527046286980976582794) (lf 1008905283517022260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025196665124454420) (lf 1135012670488936512) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 1130533261996294212) (lf 48934106603593) (lf 48934106603593)) (lf 1040481)) (node (node (lf 47832447049751) (lf 1008893187614048286) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 8265105215404137693238) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 9002749775282748817420) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 855771350710796430) (lf 109962438312008) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910847266820) (lf 1130534357481406472) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 860263) (lf 129749620490272) (lf 860263) (lf 860263)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 98966248079412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028805) (lf 1130531059214909452) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 1071946878650286116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92918464454789) (lf 107213659291678) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 1008892086894460956) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 137999850012710) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975031351) (lf 9076861061328427384936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745353871) (lf 1135012667535654947) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 7527091331768779194412) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905638552) (lf 1071984265065775208) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 954862086713409588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 1135012667670364224) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 9076861011850404134926) (lf 123709958095064) (lf 123709958095064)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 109964250185800) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199943) (lf 109961364357192) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 1130511268542185492) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484301) (lf 1098979471933243440) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 116559508168788) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9298059819944828796958) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 118757658394672) (lf 134704738771141) (lf 134704738771141)) (lf 7986683961)) (node (node (lf 46731190509587) (lf 123156242088032) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 8265060175009817395246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 7231799291609604079624) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 1269787) (lf 1135017066924834888) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1135024762298269782) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 9076843000750429503508) (lf 1925315) (lf 1925315)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 95668451606574) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1044920335768289302) (lf 1679437) (lf 1679437)) (node (lf 15973843176) (lf 7969876246530466807864) (lf 15973843176) (lf 15973843176))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 1008905283852566580) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 1130531062167699512) (lf 7986667543) (lf 7986667543)) (lf 8389566573)) (node (node (lf 117110136316053) (lf 138548666826876) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973658265) (lf 1008905281033994292) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820701) (lf 9076680864566774104072) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 846763051944411276) (lf 1008892088639291420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 1130504670667014152) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 1107976775717404704) (lf 15906709733) (lf 15906709733)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 10939990142) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 14899822734) (lf 135250333057056) (lf 14899822734) (lf 14899822734)) (node (lf 7852433461) (lf 9076770969544670511172) (lf 7852433461) (lf 7852433461))) (node (node (lf 25840603750411) (lf 900827140072210486) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 963880282695057480) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 138003205521488) (lf 5973401673) (lf 5973401673)) (lf 1024065)) (node (node (lf 87421443301523) (lf 105564391735360) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 7896107289032050409536) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1098955282677366796) (lf 6510338079) (lf 6510338079)) (lf 3375413)) (node (node (lf 35736342749213) (lf 138549740634236) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 1130538755527983112) (lf 125907571875973) (lf 125907571875973)) (node (lf 974951) (lf 1108004263508508704) (lf 974951) (lf 974951)) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 10939990160) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 1008906382290452534) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416009) (lf 1130534357749841932) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 9076861023945032040484) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001391241) (lf 918841536971112478) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877763674252) (lf 864783498035593246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 1062940781927301158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928128694)) (node (node (lf 79724123619464) (lf 107215269642304) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 8265042159511796252716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1108013062084804712) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 101715094462601) (lf 918834389206007862) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 954873080621727816) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 738671708118220820) (lf 843877) (lf 843877)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 117657408552995) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 963886878691082324) (lf 100617059377319) (lf 100617059377319)) (node (lf 127557845983428) (lf 1130531059751780372) (lf 127557845983428) (lf 127557845983428)) (node (lf 9298226494919463764140) (lf 1098986069003108400) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 123156577935456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1008893186406088734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 129752774836272) (lf 134705007206549) (lf 134705007206549)) (lf 7852597337)) (node (node (lf 10182981059645083369476) (lf 85772108693532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 819754096684089396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1107960283042938888) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 1286299) (lf 112159850741836) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 738672807629848598) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 107215269855296) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 819747501627588636) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 1130538756467507222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 972878680488017976) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787525) (lf 864786796906020910) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 963870387090407478) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 1130537659237564472) (lf 122610110881943) (lf 122610110881943)) (lf 1139548161054572732)) (node (node (lf 6641530511650192507012) (lf 783712106733486108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 833265998702641304) (lf 8265006136212335362102) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305045) (lf 1098953083654373384) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 819742003801014302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 137997836746760) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 134148203610144) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 1188989884648439812) (lf 107213659275292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 8265006121918684200988) (lf 26941055131685) (lf 26941055131685)) (node (lf 130856783528078) (lf 882795697320525860) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664461525) (lf 9076870048736472842308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1215997190170861574) (lf 1135007172595253302) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460757) (lf 954875282463555660) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 138004547862608) (lf 6510288969) (lf 6510288969)) (lf 3195139)) (node (node (lf 100615985504407) (lf 123156577779808) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1098955282677628940) (lf 15101321431) (lf 15101321431)) (lf 3522869)) (node (node (lf 1297071879269629980) (lf 1008900884732313644) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 8412634141899923931268) (lf 85221546655756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1108019656671526944) (lf 16577798375) (lf 16577798375)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p24652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c3ce87d90f6e1d8c7ea830f1fba38043c88e09064e0c9470d8f911b7d1e4670980611f9e020438d87d91faa0c3c3c8871d0f3a1edc38a88070f4a3f4c6df8f911c363f647024fe59f9e3ca27f1c3cd068d3f867eb83469f93014c7e44fd98d7a0f3c70c83470bb2197c16e868b092a12dc7ec4fd380c23f3c040871b0fb21d8c7ea830f1fba38043ba8fd31c3617dc7944fdd840e17ec11d4fd580c23f3c040871b0fb21dd438e879d0f6e3f547ee4fdf8c023be27eecf3b1c013f6e24a84b91fb30fbc7054fd7879a37227eac6010416093c128825b054a38147e88e089fa718041058ef9065e382412882a51c0a3f461e782ca9f9f00b401a80311b3e382c25c83df0bb63f2621b84009e6b081c18a8f3501093d360308e110d9238247e48e010416180412d824f064e3d327e6c2a704713f2e10385fb0476103418784cf0d413f260308fc49f8f38440308f4d9c363d347de4fc5810a3f0e38e8fc18f3a1edc79d4fbf89aa10227dec5f709a6103279fcf3f100a1f943054fbb801e007c2f284b708013ee63ed87ae9f6f1ae470c4fb58f3a1eda7d9c6ad1c353ec63ec87629f5f06ac0d28e111b3e13540958f9489bf14e423444db89be136c2a44fad9e321f927d5c0791c0217ec03a8d910006000400382a71f0e08e40f087650f3a1edc20684cf09a606447d4c3291c353e9e20880849f4b0aa411c4fa38b6a1a127d0c5d1092e0fba274c2e9027d139e273853709d13e7e283848f09c93e7632f85e50b7d03ee00580fa9f3712641f74f939f223e4c0ba4f998bca12dc78e4eaf87be3aba7cbc033005e35b27cac40d02e63e4e7bd87b29f2317dc26b840c9f1f1f6438d4339834201c40564337866e0dcc19c4f8d8086046c7af4f8b8bb2185a7c4c063016a0032783c2051e0d3e1e10382a7047203e47c2c75f1f0720043934f81840e08e479980829eff081c095831504763df60ba87611ef71fe4398430d84ca10f40584309861a0dac1844f798abe3dde2bf8594832b16042cc4191832a006c0c84eb7889e11da346c12f02bd1a2634685a90d11036601080d91d6d3dd62b185988ed71ffc3b54f738ce619dc5c44f718bd208ca257c4af0a91044e089802a9edf02dc7ad80ec9edb0f141e382509ed70f0c1984f69825e063a3f6c79d0fd93d9e37e87e48437081401c828b04353d9609781649ec702dc08c4f618b0a15227afc0b701d91a8e32f868a8d3f1a7c2d786a29eaf0f041ec414b82963d5a7aec60704a13d6e2b08f0a8b3b14b429884748b371674296859a8f370d9c3d0879a8f0b200c3c24f598d2a1a445114f578ad63a8208bc3c7022d07760df81dc9eab02dc0754f53838a06fc0754f51928224fc0fc89549e9f102c7a6cf2501093ca60308f289e973a9c1ac815e9e930c5c11d4991854e26427a3c3bf07ad3d1608581249e8701840198f289e831c4c37ec6fd1e7f1eb42054f3d803a16fa79dc5fb08153ce610586050b7d1c263b187090f6a103a79bc207063601f479ac23b1e673ab43894f318b0211da797c2590c0a01cc12649c1815a02c40378122933327044cc8671132d2706339867713813cb604087518ea23cae40387148ee720043b94f23900a1dc278dcf1b1e460202794c40b1e4f0204792c7ad1e4720143894f218ce2312278fc06f08ed1f1e40187c69e3b0f7c21c804908013c6e103875b0f5a08ec34a840c9e3320143d64f178012033a78ac20504353c4e03880a89e23078c4b34f0f80ee11da784c6d31e113c362e3842907d93c2e2c085949e1319842a44f0785ca172401e821c9e0b1d6c40287889d631a0c36f40f3825e0582077c0ef002203ca290c3c51d61118e33f867b0b7d07ce0e081f288c3118429084629e071364780c70d0e851b862b686e082d31b4436f86e10cbe177c2df416382c6004c0b443dd8412011c2f382f904be08c21edc3dd06d20f6a058c0b1001e02ba77fc05307f93bf638a8701801a1c0437f4efb8bb60fea77cc20b064a096c1274ef78b92086a77ac12f03251e3e3fc878e9de70f7c104805500553bc62b385489ddf201c39547f5900a1fd2776c5e900aa0ffa775c7d90f513ba640387508eb3197c350470b8e161d6205fc1c5017d3b9e227846a9dcb082c1284ee38cce16fa770c12f03191cee2b2873a9dbf0e9c0ed415b82b6052c0154155828e055401541db8ad6076a08bc5890382045c0fa4edd873a0f62391c8010e453b6e1cf83d89db306fc769472d8ff21cb23f8c8010fe11dfe32f86848e231c443bf4ed78ac60e9476ac6d10dc11f6e40387a48f9f1cd43ed476990161da23e6c7df0f9d1c3638687cc8f0f1f3c3ef87869d9706fc7654ed3873a0772768c7a90fb21d5a073c56f01cd3b3e3bc88030e6d3b2e2b88eca9d9b1e9440387e69d970eac0ee4ec98c061a72763c3551d493b16106820f07093b0e3cf873590161cd2760c21f07420a6275fc3e107c6152275ec2d105d93aee278848d094509ce169827307420e1275cc3a3029e3a8275bc1dd03b20e8c0b24eb585a20c7a759c35103653ac60e0817f03e53abe2f284009d5b20143ad476f8ffe1dba755c12f00553aa60e081f48e7f205439f474590361f7c3a24813902a204a753c3531d4b0e641eb4ea387420a6a073c1bf01ce1cee1d381dc8e1f1c3c39d41db837e05440ed4ea1837e076a74fc45308e9) (q (ReplayFast.packedGroup 6 0x367c6e4812b007e126409e81f90a0104a67088dbf09aa01ac70987911a82099470081410416180412781a5061e0c9c6cf8e1b02563e4a07cce130f2235040f580af0876382c21e8e1104ca028407c81291fbe38042fd806d1ada00ec7f9835f06c20e640fa82fb1dea38642068fb91f4107d66e48d6d1902367c0eb81c9139d04a670987911a8207ac057843b1c1603e46b6803b0132028421e8e1104ca32046df806b09aa05042fd840d0f5e1ecc40387f90f4a1cac3988fa11c3237240fa8d9f05f60d7c1b1830f02ea04a40b2815f097e3b4a0fac03b025612640e4813c828338446df84d51c261e446a082651c02082c300824f064e139c4f940f983d602bc050843b1c1610f470882651902046c7028dc91b22019c1918e010bf60a9c77c8dbf1f860ca41af836105ba03e46cf812f1dc2064c2c383c103e903e6033803f09323e8470c8fbd081a1ebc3d687b1100e2014400872b0fa61c9c09f81410a02002c0fc80f89f7b133c2698e1b1f6b17fc3ac43298bf6081c1878329047a386c3b28fb51f793f0e6c880671f853be603384d503c610347ca87b1001628c6400872701f10c8e6c88dc91c22320410586011df2093c6df8327064613540f184e703de278a057c265190228c405580af0092011402181ab1c16367c6b68e111b9212640e489b120522582518c2651fe236fc0cf80ad009201140218a309fe309947f88e010bf601b480b8d6d203a02b402480451463382c6cf8d6d1902372481081c91c22275424c81d90ad628c2810cd9f1ada32046e481c913aa07642b585650a3940760d581a5012a38446cf8dc909aa04ac01b81c9081a1ebc403872b027a125424d84991c32382c2ec901987be100280bc043023602b46e48d9103c63eba7f8c20b0c02093c7c583271fe1400e32a8e14933b3ec420642c99fba021c18790031c3507ae70482c90b8207ac80c899c9d4f03f47c187b0933b382430b85ff1fd507ae7049019133a36fc12e8e01204207aa164ce09202e0b246df8ea7203940a62b581d8a03b406480e8979012a27ba813c6ab1c313a9e704825d1c0240640f5ce051ada382464081eb129e06646cf8dc903920f344b089a3073a075a0f5ce051c12025c04f90271b2237241e68a251d4e0dcc1b481eb077a286c770834106062832753ce091c0a37241e68a2507ae3a9c1ce89d50d1a07246cf50278bf601b410382a7016a08e47c3875d0eca0784403879d0dfe1edc20684cf1ed2063c6cf8129006e0032164ce0902d601ac4ce82c91c0217ec18a901f087a384426a9007a00e103280fcdc91c1238141e68adb203e2b92811cf6b07860dec15c42c9933a405c6b68e0920324054705803b0c02082c12682a50c2e175c70a845f07da1ea43ec87751c0a0a1c7eb82c8933b01ac0b58e0904ba380470282070bf60c5411d87650f3a1edc20684d51c2210f4811899d1b92407c1e689a2a0473814704809f1436372480f83cd14493d263d2880700da3d2280dc6ab1c35405e0218e09202e406c6df902320324072812c23905963c8e791875aa03b0ce480e8e111c361b0c2ff8f8b1c31408e7049019204338147048dc9079a408404f83db134540867048e051b920f34700894f144a046c6c882a7140a0efc1eb836d0571406e70085fb00da382480483151c363f742ff87650eb61e7440287b70e92103426784d51c2210f480d86170b521a6a80dcdc9087a3804704831502d638141e6901b1346267480fc3bd06620dac1eb501b813e046c28d8d910b16078c10050178086082c12e8601049e405c6df832f1c36407421e901aa03b0ce480dc6b71c21405e300825d0416093c12683c3202e406621e8fd2a02f37240b58c8112f2046c6c881ef03c62a8280ac60104ba3fee21d8ffaa02700fc24c812b07de05d43d188050e5d404618a823aa00b0f7c02790049fcb12e425d8fe51c15403e17d84bb0d1540367de8fb1010f081c04346298c3618a2805c2fb02c5139624984e4a0130c6c7c890079fba3ec67d887b4a00b119c1ff500389c2064a800c49d1c313c6e2f9840a8f23384c78d87909fcb174470c4fcb9e4a02127e3c06108153e9e0308fbc9f2f198c1c24f1b8b3e3c6c2ff8fe51f8d3c6e78d90011f8d3d062cf8f289e373c6c8008e111f96382c1ef80610b823d04040802d1f2e119c7d383fe9e83167c7a04fcb80c200d42e880811f963862800c59f1fc93fa6187869c9e37167c0308fe90c0217fc7008e1b1f8e3f3c78d4fe980c238542e68e0b0b9638642e0859f20023844042871d0f3a1edc7de8e1b1f97197c2cf871d0e361e743ec87b70ec610347e584cf09aa3fa4700500180c20f7c7e78437096e02042008efb0e3a013c3ce87b7081a133c28a8fff8ac211bc29c85989ff301747fc40058bee00123f0c8070fc2168a7fec20b049d3fee2ed86169ff300d47d08ff79e5601fa7facfd31c113fce19486ae800b018426a840d0f5a1ecc40287f90e261cc40024ff19c321a9c70d4fc38f4a201c7a4c7af1e7517e67e1807e800b01fc0028174810f17e47a44085810a00040434fef864e093a77ac4cf09aa36fc0cd8ef49f930f7c7e44fed8bf63ca27f5c6b11c353fa6350832f1b7d3f9e34e865f1fb31aec70c46af8d5e386a7eac7350e813cae79587a49fa71b247084f4d83c637223c8ce1300c23d347e780810e3a) (ReplayFast.packedGroup 6 0xa1c8018e168483384c2ff80af1c0201b47048dbf139e1d74403872b0bf6367c7bf803f0256133c2808989048114066df812b1c12125409f82e9064e3862274ce011c12381403680050822384c03d841904ce382c2ed86170bfa17fc70b8e1b0552021c128c75b100a1dc40ffcfd7059502be00284111c26082c30080f71c2202bc030806b00ce35046df8d9104ba06841268111016103de0028e13084610546a090151c1502be7048e0504a2384c3008e09000a10446df81ff1b7e03dc7098601041638240028411015e350412e90150c2e09341278f8b1c16175c1e18e191c2a140405680450086367c1848d6d04960ba422f8a1109d2283a280ce191b7e36447028e091902069c6e481ef1b3e0c240f183cd05d20f6c55340af9b223814709860104163824002841100f610647e78e0b00fa0f7c2ed8715100e1bfc390872b015e100477d8fc9009e115c6cf8d6d024204ac05a8f89019e033441d828702763854416862f1f3a0c2207bce051c1203dc128c2510a02386a333c4b91f9114063588e08865b20543c9836684a3384c300820b065e093c12e8d411f9e01f4300820b065e094415283198e361f643ba8fd081ef384c3008e09000a10446df80f703ff386c0ff8d4104ba3e2c81341ff8632135c0028e1308323f3c70585db03fe3f246cf812b02ea01f439887f90e3107fe25b902681ef3814709860104163824002841101ee097480a8617049a093c7c58e0b0bae0ac41968e191c2a07fc02280431b3e0c246b6829d04960ba422f828716262c54274c56708e507fe70985d71c2a38642d58e051c1200142088c81015602b408d8103034e35b414e802b1b3e0c24143813304960ba42488b1481ef36fc7098601041638240028d4108323f3c70585db00fa1c5438d8713100e1f64402872b0eea1cbc0578fc901ee0c3c12882a51fa103de6df8d9f025600142088175099e06b428c40af892a12e425b8d9f1c3204ac2744005815e384c07b800500e638040378d911c0a0a9c2fd80711b7e01646e481ff1df238420ffce051b2237246df81e3054e17ec0ff8c81087a27843c88a0483ff3d347d740059c2602bc07b8d41000a38042fd81ff0a02381403a8d9100b2163c3ad88050e2602047e78fab1c21163e1038fcc8a0300146df8e010bf6350402c85011c2213547e5840c8a0335047e780051c0201642fc43278cbe1a6a0ffc0051c0217ec6a080f700b207fc0d18183033638446cf803100fe1c743ce87b7081a3ef47ec41ff800a38042fd8d4101ee01646df81ff1c22135420687ad100a1f4c6e481af0d5e38442c785010d76125470c85d905f61a8a125c5db0bb24004705400581ee016400e807900ee36fc6a08d910cce384412d86011b920494002830f04960a9477c85f71fce386a002cdbf1b2237240f18c81000a386c193824b12d21e461e381ee8e9b05c403f46679f9e01fc0b884cf09ae386c193869e81ef03dc7048fd30cce01cc0378071087a38047048dbf062a364450d8e05054e408c502466780e601c4048808f1c0238246df8315203d03ee26a899c81ef350407d8ff500b203dc03c8e0103ff3f3c2fc40f79f9e382402c8dbf154238047048dbf1f9e0164007801b00ee36446e481e300fe1c5438b80f7100e20043d2874d0cce05840e383d103fd199e7f28fda84833864174849d027d03de30080590e2a1c7438988070f3a20143d286ff0f6e1cbc7c88e1b01ee10dc7058171099e3b4c24a83ef03d7167c20541718e3a1e743db840881ef367c09580771b22180402c886103d600347c5865f048609043508a05099e03dc0b940fb80b203ec03c8e011f8a350207dc791036601647048d411b7e28c470080771b221804333801d1f9e01fc38988050e4a1cbc6e481e31dea01dc6c88059061e03ec0b84ef584960a9407f4ed39b3e262470c8a0d8ba212741f749898bb2197c34586850d420b4c1d283028ccf36fc6a08e0900b2003c00d801914620214700871d00ee090c3ce87b71f22386c3338fbf1c21199e6a080850e2e20043a68715100e1e947028d910c2238247e784370a1a144470586a10cbe199c70c85d107de0fb424e84571b3e372409281e3079a07fc0e380eb02ce35b418280c907320e844c447919a8238243c88a0c9543020c79989ce941b36fc02c8a311c0218045068e110c2e176c2ec8e0b1ff23862506c0591b7e28c470086011f9e01fc38e879d0f6e3e4470d86170b522832518c5fb1e6928366e48dbf190201dc6c881e30d3613740f88aa08f231e440d9499d8bf626744e7479180b238246df8d411f9e020c38d87d90ec6273c70080771b221c743ce87b71f22386c6408dc90f22049426e81e303e225b24e7c3151fb91e46121869e899b069c02280a8864701b41918fdc8993066405644bf899214bc266432980da4032191cfc10ec907d61cd829883d7367c7048e1906120ba4506414180da3f72094c5830b3103e651887b0815f384c3c88d4103d60994057843d0876384470580f90252067c0538013008a367c24c89510282254c24784c50ad2157c4ab86f512a9050626784d31f52064a094ce111c261e446a082651b7e01ac26a8129040e17ec20687af100e1e9437f872b0282029c01680450086367c6b6812b0932003409e80c507d5050626a806b081a1eb440287d30f5e201c39581a51f5e))) (q (ReplayFast.packedGroup 6 0x188636a86208dbf1b4436f46dd8da21b7236dc6d10db50b6e10782da8457082411541f1838207c20f7c1c103dd1b8e36886e287ff0f7c1ff43fb87be0fea37fc0791fbd11f61ef8eec849700ac2d8824c800b001437f806d1c0211f4125473182ee00aa151c10100550a7614e836d05451c9e298847a836304d40d8447d88fa38243938fb28e5f14b415ac53108ed0ace2f0900484e70f0c139424f84b201cc1058f2f0c0a0acc15a824e8e570b740b2472780e6096425647258f3a1d92190c30f099e064a127c24f06420e1237fc0050d8a092c0028e110dfe105c7058f991f6d1c6e227846e8dff38440028fb704963e6470580050b8e17bc305866700091b9602484390671199e2f78f668ccb082c7b681ee8c8b113c23a40d98ade0362256c20b095918be40587c4897b3b0c1ea44af897a12ba11dc207047518ae10385f120210cbe03c820b065e3d7230cc5ef0815172e018808289d3135420644dd840e3e9226bc5f10b1d12c62e385ed0c1512b63038fee88fb1b1c002424b9a82018400284250bde092c20544658e3a1fb4305440f8fda1c72125c005084a3f2a120c0351fee0fba11ec1a5049507fe256854882eb01a47bf40af8ace131a002c0af00b2384c1208d4100e201cc0378dbf1c02364410385fb000a17f42ff8e171c360ab426b831b02e9001670282411a8207fc709800504ca104430b85a9015e01bc6c880731c0201c46df8059047a3fa418d8e1a847b0a9c2fd8207047a1d7c40087270c5d10060f180fe83ff38140ff8e0887e3186c32241ff815e09046a0805900e236fc0398e01139e1d6c402877100de07fa120c0af00b2001470984231c223f3c12085eb0c0217f47008e17040e13a47024241800a106470584231c2202bc70985db0822063c6cf8fcf00b2185c120825b1c0a38042fd84011c360fc46df80751b2212c42c74401815e016400284231c2210647058e130822176c30b82411c0a096c700801f001e100425483ff0ace3eec70c85fb040e115c7e78c831902103c7ee8239061e0aa470b86551c2a172c36b847d1ada11942a484dd0d3d11f6143807d0c561c5423cc8070fdd103e7e784b0848302bc00284191c1610442118e111f76386435e8e0882eb1c2411e40f788f214e423e40af800a104470980af04823844211841501ee35047058e0104ca01247fd806d0bf602b42ff819f034a386c6df8d9f09a604ac18d81750e621fe43d9840e8a0303f41b0c8050e490d7640087f6848300142088e13190238141ae826503560c3412880ad1b3e004c02480431c1635b412085eb0c0217f42ff8e011c2e386c10382a90a0201b46df8dc9024607241b0823d0eca1e743fe86e50c910d86187835f06c206341cc810d03ae1a4c53a4501840e01ac095831b09ae3df411e4241800a104470986171f1617042eb8e191c2a0a1c22f82410f521f643f986d70c550d767028e131a8201847e7835d0bd618042fe8e011c2e081c274c2a9047212c63ad88050e2601f21f8c06102560fc21aece051a820d740d18e13000a104420c8e0b0bb6185c12d8e010bf6081c1ef8fcf00c2320c6408dc900fa1c6c3ec87630eea163c11c8d910552385c32a8e1507a60b341438d6d009e0ffc200856708ca12a425881ed0a91136e79182c689633f741878191089e136a1f8c31b09ae3df47ee435d80c2001420c8e0b1c2610442ed861704b638042fd8dbf07e2063c6cf812b040e3f3c03e87150e3a1c6c403879d0fb21fbc37f872b0f6e1d8c3ba800d1fba08e4059830f06360aa470d8e170caa3854258804f1ada0a1c16683cb06ba0b7409f84950d5e1462258ce1507be320c64083ff0802115c2b384a9096e386436d86d70b9621cc313802b0c323b8c09943f19c26096c70082070bb60f7c7e7800508220d446e4807d1e6e1c6c70d87d90ec61dd411c82a91c2e195470a83d3059a0a1c6b6804f0802141c34f40af815e3fd2164c207204909460d3824b808a02b20c7c5db0ccd02be0578e010bf601b41038e091c0a063c12842418bb6382c2e0824b007e0fc20c7ce130962175c70a85db1c1616b42d580af09d2350412081a11c02382470280050822063c0978045099a0b24015811b0eba02cc6b6880700760a1c22f8721019d063e70984b10bb238642ed85a50b52090405784e91a8238047048e05000a104480d81a100da138428c851b0d42162c2af830f09963f74248875b031e20140f087491b920f3410044b1815e38047048e050bf601b410384b104a336441538251047112c605784e91a8209040d08e011c12381400284111c2612c409784cd05921d6c40287710a010b2603682c8896302bc2748d410482068470480050822384c25886651fd51abe267840e8ccb06842ff84e10a32146c2af869b0cbe199426544b19b3e382464080491f323c740548e19061212c408d82e903b237246b681c913a518be7a680fe848302bc700806d1c1236fc4e787650f3a1edc2fd82411c36135c2074241815e38040368e091c0a36fc4e7875b100a1dc412081ff9b220a9c0ff4241800a104470980af1c0201b47048e051b7e273c3ad88050f121dc418a84e91a8214042668d9f0482382c7cc8e1905d23f82120cdbf1c1202bc2748d41000a10447098e011c0a01b44e7875b100a1dc428084cd0481140608d8dc91ada0f3416582cd0552) (q (ReplayFast.packedGroup 6 0x365c74882b51bf500360068d850086371474a806f0eaa02ac05384110f8238bc03484d50bf610343db87250f52399c0d28db902561f140f08f63054a08e23e0c06f0eaa187c74c800d1b0a010c0558411016e371474a8d2b1a5201ac26a85f3081a1ebc3ed87c11d2e10ec38186011cfa387c12685d500820fb4158845701da3d541d3829a8f83182432b47559b8a3a543e087551c5e096412e8ef68eab029420882350eaa387c2fd8a1d1c0209943f28e970f93172430547c19d2a37143648e6704ca3a5c2738421027b13544d940f989aa106c20640cb84ba38ba006cdc51d2a00346cb80cb01f204f43aac25f04c63bda09ec0f900de03047278e1f053a00e4141898b1dea39f402480a90f82399c13281a51d2e37ec6dc87a5039213f409587550e5a04f23e0c0490f8225a43618e9a8f830cf470f8db902560b944c2821706121d542f2872d2032125409f44f78baa3c5476883ee81f301bc0608e4f015601240238e7d1c3e0a741418ef51315032e74a8dc501961354273897c819702942088dc51c9e032c71780f91cce097c1328e1f1d2e00e414185c90be21e94279cee902e71f9c30540f9867a0c5419b894a819703043e08e4e801b03046e28e951c9e02d4065841109e6078400680f902e6029427b8e2f0f83095470f829d0506251227bce4f0bf61f020b9c04502e6029a07cc0631c9e01cc71784d50bf60a9c07c840c82e703d47278091034a37ec53a81ef1cce0f3471783c707822642006c1e1016a37146dc812b006e003405284f6801b018c40e800d1ef613540b944f79b72393c07a80c1012237ec53a81ef039238bc1b483c7054e075c4af44f38196371427980a509ed1c0e30085dd04e73ff4126823104e608ba27bcf111bf513ce6e28e9509ce13544a9449b8bd208c2065ce950196139c4a784f712a506c61328e668197393c07a8dc51d2a032c6dc81a51bf6399c1e681e303620f6c4b541b183de07c44ce83c10b0e268c4d484f3134d032e72780b51b8a018c0958037036237ec0e4849b1c3e081414180cb0e461c0a24dcdc502563a541ee8e9b0936139c09e84d5107e1f2277fc5e9045d3bee038819f014d3be63638e96943b13b40b584e709aa38bc7338337062a287277bc72b1d2d0ad62c681e302d613b415a4ef5884e3a42776c72d0ea93b8e024843b01553b4e19e8337062a2b7a758ce9107ca3614236845b12f5205602085c90c161f9c3ed8ee907da3c5422b827d1f191cae3658e6688e701041f7821d092a1caa236c46d0a6211ca3ecc5fb00da0aa43f742b7856e181477242a3825e0a8c7b4461f856e1f6225ac815100507fe25a81fe89d301ac2744293869e0f5a05cc2930c3e02e23dec03b08b607ae24187bf0f7a1f6c78c81ea9c37019c3c482ab1d4d386616983029c2f181c1264e15857e0dec13c802b026614fe29b853f08f5384e2c887de9c2314f42a384769c1b3ee43c4427b8982100a05cc0b904f510060318400939f200c22d89ce92df17ec6e440fd854e019405a845b01fa0d843de8482856b20ec15a896e9c17116478649cf939e120a704c5630db518ae034862a9c0b1f94700cf190ec937263b28dbf9e321f944024d9f8c3a1eca401c03b1005364676683e89adb28cc4ce89e09a830da419d4c838092176c1ff49dd83c620ec4ee4c8193ba26744fa4aa78bfe185a550c3cd07b62b9253ac1ef078a0f1c1244a31873a3a8250dc65301ed28462c687e2941f097403980aa940b17fc19349d385b204ca4e7c7950f4d26762c181f09313178438d496989823aba430c5fd1ff520ee2c481f0905b116c1f641eb83d60fb240acecd1009202e40285c7007e1f9c3ed83ee89af019426b48078be208e2402c5c70c151f7e2f787df081503fe03282a704723e1407f480388b63c3217fc2ff09851fbe3f78764900314dc29f84768fff034401547fd8b063aa23fcc56503b11fde302865304991fce03387650bf60a9c3f7c7b70e4a08e23f6c58d15f11f8e3b287df8f621e5424347d98c0a09323ebc41b082638323eac55f03291f4e2c08eb68f931cb400642b59e16160415a47c580d63e523e0c0651f0d1eee02f8f808b87170c30546658382199207dc06d01f51ed602f858e8f670f7c7ce47ad80da40223d4c06d139d1e961028ef68f431b4475841cf8372073a0f3c1bb03cd1b6636686d88433081410c4217840a085a10ec205043907460dc81d083a706e40e941cd837207320f4c1bb03d107960dd81e48473081c11c46e78d9e1b9a3a3c7a10e8d1cf63d0873c8f271f7c3c9412d8fbe04b23cec7df0f911c763ce871c8e0f1f6438347998fb21ed23cbc7ff0f751de640187788e0b202c382452b902a14aa3c0c8150f011e5640087c08e43201c39046fb900a1bea2d1c7e30b4514ae3ea852a8f271f5c29543678f320d9a394c79706cd1c163ca8366825b1ca4096400d8e0a0032381c70300191bee37d800c8e0f1c1c0064791837e40a23c4c0671e35140e2818f78861b06ac186477588463e9a3b8c2091ee1086e2e7821a8ecb01b479d46e18da21b823adc3df1dfd1d261ef8efa8e7706fc39d4133838604ca334c6d30cd109ee106827a849b082c12641d7837e075a0ecc1bf03b1077e0df81de846708241194231841208c2116c209045908be104822e8493082c12443fd87be0ff2201c3df0805) (ReplayFast.packedGroup 6 0x38bc2e485f112a63ba43f382e99d2202c620e860a80d300347278ef9087a3a4426680691b0a0ba413180b11c3e0a746e282831296262c02484131cf90ba6034870909ed02c60b58e4f00d236142668ef9067a098c12e8e1f053a38bc19b8283062a261a034c4cd0162003477c843d067a010c5078e2f12fa098c4a58dc5066e0c540348e7d1f32176c0c78f1d1d3636e4184850f05d2282a4a5c1a11e2501a677c804312fa098c70f85d5099a003421e8a0f1c5e257c19e816b062a01a419b875d1dd220746dc81a7129525f626680b1001a3be421e80ab067201bc6e28dfb1b2e267478844cd8162003477c843d067a393c266870909ee010c08d83391b2e26746fd83db1b8a0f340f18a9e8e1302c477c833d001a176c80a8f1d0dca38bc19b850f1b8a0c544f644f79b0a3a440068ef9087a39f4236845b08262bca266ce911df2393c131825d013e387c71784cd1b2e046c6c2829d0506080c77c800d0bb6063c4d38f1c899b257c7278065054e37ec1e682c88163003477c843d12be393c2668d97016213dc12e809f1c5e146c032858f099e1c2227bc4f71bf5199622d8af289ef02c477c800d087a13346cb895f067a393c6958d290246010c19c8dc513ba078c04481a701fe36e471783210c02199470f8f8b05ca0c2454e40b19df2003421e84cd1b2e13dc05881a1107637ec7888dc489ef3be4006843d099a365c727895f04ba38bc03282a70b1e1d7c3b18f830f3225f4357851a899b003477c843d12be393c03784f70086046c0558a0f015213346fd82631c5e06846dc83cd1c3e3714172831500d23c141a344f780de3a440068ef9087a0cf47278d8509ee13346dc899104c6387c14e828305ca26144c5898f061212047cc846d1319264677c8ee31d6239f227bcd8500de003477c843d1c9e37ec27b82511b7226440e48e1f053a0a0c1728a5b15860e8c0eb44f79b0a3a440068ef9087a393c131809f1c3e0a7428e8283007212544d3818f1cfa104c27b49a79bf636146dc8791039227424c8cdfb1b0a36e40e48ef9067a00346958d29008e0c842ee87df046208bc7178dc5066e0e8418a81d714bd25f600681a1080337ec2008dc482e705cc1f6496b9c0238ba3c5c429096a361402188050fca3c640068073081601ac0338dc51b2e068408d878a92bf3be4748895f0bf638ba4afc00d087a17ac19e8d2b1a5201cc80a825d064239f41288f8b1c3e36e418482e508262b424a9c03905063c5240ec03f0fdb0b9410e47df887a011c131833880d301a418a823a8f8300342e385c51cfa3e6474d478b902a029c12a8e1e8e97179c11841b185a60f0c19a40cb82f604ca006c0cb1d2a06c40068e908d1b01c40cf80ac801b34a4695800d1c3e0c847178e95142237ea190c263008e01cc38142018bba08ba065ce97001a387c74a86bf1d361b2c1ee8e66801b003474a8e4f0402032c08d8e911b0a00e4141841b064210ec74b85c90f4a159e2f784f286433a5400680cb1d22046c108829d1c9e3614141841b158a027c19040cb9d22365c1008e95019616346fd40cb80ce1a342b380cb1d2d159e74a84310fbd032e0248e951c9e176c64190190ace3c2c20d87f301962be2395c48f1ec11a36208843b0fbe3a5a190ce91083627ea100ce7d1d2a3bd46fd8e9506420034100809f01423a4434687ec864308040d283208d1b39f474a8db909322bd42af84c50a6e1652100c2011d210c867488e951cce39f40068e4f084e0804050809f154237ea100ce7d1d2a109c1008dc5001a080c08d8d971bf6078c2c68c81014635b2101ce7d0422393c6c2829d08da0a0c22d89fc840339f40068e951c9e01c4190872b1b0a046c6cb8dfb1d22109c2c687c11cce0f3440e874b0f16080c10081c703c220fc6dc81990d1920fe02085d51f360b943d5870b04391a363468ee105ba0c3c1a3481d808217543ed8ee91f360fbc10e8db9092a0b7440e8f648f83067c73e8e951d22109c03887c11c5e1bfc12c843f01591f063f98e4e84070f34101472b9c9e01042ea82831e2a1d5c775872b07da116c748472b9dea3a52190c211001a393c0218097012a361414e828313d5003674a8e4f0f82387c006802d009201140218e7d1b72361420a8499050613da006ce95001a06c620d8e90801b3a5400687c10e563a5c70f8e4f036217542e98e7d1d3610ec41f8969141e36e4717803d0642251410b43219bf63a5413e82831b0a3a443f9858d1b2e3dbc4da41b18e563a5c70f807112a6257c1908e7d025e01046dc8f9b0f561c2c10e881d05ca06c405349538e563a5c70f82dd12a6067c3648e6692a701c405380a904ba10ec7178e7d008208744a2ce010e9d0c8603889530eba1ebc4af8e7d008225143d5870b043a2074053825d1c5e01b42fd81410642103240ec199033e20724afc43b107e264a4a9c0710fb63ba44a28e7d087620fc054821d033200f46dc494580820fbc24a84991b7206640b2483f80e210ec77180a904ca066440ece6705ca36e2395ce1f107e2074395483f9c9e00b40248045008639f46dc8d8509320a0c216481d8b9210842f78efb04b238bc3e2ce050c1505ce3ed81728f83003474a80470f823a5c3658e6704be3bea3e0ce9504c637ec748858d0b3625fa216c42d09ed1d5603282a70be20b2215ac295045500360068e951b8a)))) (q (q (ReplayFast.packedGroup 6 0x27c3be870f03a6030409340d78e763a8402580d7028600aa786c6e916f93c1604f81269df704d409d8a7b074e3bde0eb80e113453a9637a8b7a9c3f0e446e28a248f0b0ecc2bd87849b8b268c0448f448f0b05bc34a81e9063e1d0e3c2874296b71594750492987222d6c49489a296b724a40fb81fb12c226d45a9c3a70aca39f437b89b6951f0e9c5474a7594ea2a2a494c39112522d4c1d083a9074e387c5ad8a7b16f637145a04b5b874e0ea47524b53872224a454789e116a6152c2af856316b63a960fb8a8c973f194c15d4b5b96b629ec5ba8b7b06962d0433c8b9e96a70e444948a8f13c22d4c5ad834b1d4a2d02248c49102653a965478a7b1cfa2dec6e2c6730aba2e7e2cd838f09da142c28781ab16ee2dd4093813b091a030425181d3173b1cf43e54b53951e07dc73e8a8d8dee2a32547c565153d24a64948a2503f628ca545cdc514f607ec54549299b8a24a45bc8a8b14eb3aac76586f7174924a60fd8b5b06a22b92375c90503f624a21c8cef7173a1bac1cd8ea517522a3c5d38a750aba0f6c19e834f06aa2dac5a982d107b20dd41c88e95173d2a3e1cd81f9151e03840eb814f029a0e6c1ed83d906b20dd414f82991df3178c1184ea59d4a2e9c0fc8eb1151d3bde5ce89b89deb0e6c1ec4eed873635b25cecb9d0dd60e6c1ec83db06ea0d541ac8eed0dde26d431c829f05361b7406e874a9ddb1ba43778ba49d6303847654eab951603844da4b9d973a1baa6cbce9115192e767528b9c97431ba44db4b9d87360a4c1ed83550b36142c28781a30d3e1a245a84b698aba365a5a8c6e916a12d963498b6496a32da45a88ba1173a1a4c0b786771b8d3a961cd8e909d37158c7854e998a163c2a74bc157060d3a562af850f1e152d3603b802a93ab19c43398b4c8dd7253c1cd86eb13aa28d4748c5631cfb18e476a49d58dd228da375c39b146e28cc0fc89d5153e15c43758a349ccf1cbc0ca4aa184be2a82727c63b01ca0a7a53aca8f01c229d2717c5650329387e1cd83a713c3275451281f713c137ee2c185209b8b07e40fb8b789b730e7c6b64d9785a20e461c8867902760bb43be87790e1e20340e986d90182188c14f4d8586ea0a6a3c9c793103535b61df83d8895712ac2a442e385c60a426b3c38d0aaa0324695c13b03a53206287855f0b2d2b0e1ac83da9543011c0564a9f81c207721a4c3bd06923a9254ec051045529d62b28ed894bf15940ee4293877a0a4a50ec05f084617ec0418f25081928462ea8952941706647b449ed8bba011c11749eb80b601f24eec81d0ea31d4404249d180ea3aaa4e0c075025e3bca403cf2d12a51dbe7c78084856f01dc15b4729884a17bc7a142af80663cb43c5423b8be2017c403823b05a20ec4157876f0e5126ce2f887c8934f133c18790068c3f01dc30f499d865a1ddc1764991865a1d9c147498f85ba261e0d48162930b3804389497d8bf6108c794496b809a08ba4b4c2e5042d13762f484dc8f0f0c7c3c384d892bf174c175807d0cc71d4410e450180a21402239c5d508e50b6e33182da905b01442f3830104611f0602783fc8f1717244a9472d8bd20154201400d9d2200346b3841f010a1c5c3ca84870b2237ea38fc5ef1e9d1c262f78425006617242324703806a020a2dac5b50b4e1a2a37dc02f0c93016c04044dd80aa4062232c4650101080e101821c8007000c32b40698baa0fb478a845704fa3d7a001c0691d32393c00187d91c5d000e26e8e7d1d3217cc0068d67000634ac69480770c8e3d0c70f464780aa100227bc05312d1137674c85f3001a359c01a8f288803095c38143618bea1372001ce4f1d3200346b38d970556000c73386471d5a0d8427b8e2f0dfe1002323c0031cce191c0068d6700b61c4c03480808c8f00346b3802d006600c470f8db90a0309842ee831985ee08c2001c00d1ace393c74c8319000600d40188e7d1b72063c74a85010e2602142198e908a0300346b382ab00b6140227bc5f50f690bd617382f48633393c74c82ab001a359c02d831909ed168632385a10c9113de006807d1acd13362ea83ec85eb174c10e42e98baa20b215ac5f3053b00bc794420585a60cd2101ceed027d07ae396876083c7176c21b861681ff180430b40fd80f21c0a034c00d1ace107c748406385ea0ad2006c063008600340348e67035603f42f785fb1d2e38bc21e826500e602b207ec063008600340348e670356393c07e8e97087a0c34132811b015a0ce46cb8dfb00e637140f180ff1c5d03f672787c101fa01cc0378e2f1b2e135c75687e505d103f60318043001a01a473381ab1c9e03f405680a904b2046c7178e911b2e10743f940fd8f82003420884391d2239f4058878b12d61f92031c06300d2399c12c8e2f1c9e099474b85f104be387c6c2803905061e9477487e70f820ba2031ce91001a01a473381ab00c6012421c89c080c7393c6c2829d1b8a39f401d845b03d6080c6cb80b500c608140398e2f082603f2102c29d1b8a361400680691cce06ac727823d015a36e4023812b1c3e081414186fb0e3e033a101c00d00d2399c0d5806f015a011c1018e1e83d7104403581ea853b361400684cd0dca39f414e8411087a3a444e78e96853b361400684cd0dca39f47278339008e387c14e82831d22116c2368ac6899b01a47338e4f04be099412c8e1f1d2e) (q (ReplayFast.packedGroup 6 0x70c0e288d311aa00aa5cccb9908ba11646064b999822117c6714b6786de0e0414f84650386071464f8b9900562d9c67685fb183208246438283114a00e42d68b9b07fe10444128f2901462fa25cdc5470a6a11ba5b3c36f07020a7c1048c8718320a0c2a3853507ca11c45b388d297330dbc1c0829f08ca30642a3853507be11c46768b9b1732321a5cdcc9f0bf60f7c676803b0b5608bc5cd8d1304c62fa420c8f289737327c03685fb07be33b420b85c717361e642054b9b8bf61fac0588cfc88cb151c0e18535038a082c01583df0b5611c42328c1919da00ec5cd8c87045e095412b8be91b2f344c2178ba58bde3ca25cdc3df19da2e6614188d516cf116c67e4b5180c20202232c5350a8e0f7c23884650a6a151c1ef8471050a23545a88c0d08b230425a8c3df16a111962d583df08ca0a1c46a8b5188be11746714465981a30042e6822f04aa095c5de8c15006a10bc03085ef08c92d3e1428c008f4315a41d287a0966b0be41164b1f8192074257cc23f06a209b2112c61504d6082401582250b7d2a2e106820b057128d6765804b0ab128ce1808dc493c309e415f49b987be0f8423449b58c6618b42df49278cfa1a042df418b878a161c0c581f2901f16bc2d2868a8f230f140bf81ee83e3161c0c081f08dd7161c0c081f283130f140c481ee872315d42bb8ab2858339ac20c8d5a829f042c07b40d793720e4406b814f146638bc4f04151811604920a7c1fb1449035e4dc839101ae28d43758a8b0f2207ec4da82c1163e053c4078ecb02a21a22407cb1f029e2d3c33589270182034406d8dc50dee2e942b883ab0ab204d40a1802b15f2022437b8ba5068a0e2c1778b6705a20bb43bd876b151e3af45448b348ab315c45a8414f8cd60e2c1d1814f1b2e3a8406080e30a5a14c42b88b99174a18942ac880f0ed63af45298b3485831e4454586eb03f62c7c1c589b51df603040718b9917362ea45d286250ab2203c3b58ebd166a0b04296853114a50b060fd89b50182034406d8b9b17522e940718b991dee3a84160814f169d3bde0fd89b50182038c5cc8b9b17522e94312838b0ab2203c3b58ebd166a0da41b68f0a9d7b0e2c1618ef685830e2c2ac880f0ed620343bc8625124e3a8409a8143058200ac57c821101120bbc5b3833f1d792ea62b883ab0dbd2e6e0fd8f0d174a15c41d58ba903b62d3c33b8b9a9e1b07ec3388b9b03b60e8c3398b4e9df726d47828af895cb15c45724dc58bce08ca4d1c57117511e464d1890315161bac77d8b7b0ae23b2c5a880d101b6050c6e2802a85df0d44121826685830a441b282ee857b0b041ba82bc82a305443c84d978746365a785c1110ca60afa77dc6f516f128d64dc8391146a07dc0ca8563136d3bde138828e9dc318dc2344a35937238bc5a08a3492db1a444b64eb98aca3ae25d4c14f16a12e860718eca96a30eac7504a8d8de22ea253dc0e303b128d65468a7a93730e4451a8ac31d4a26e41cf839907b60d3c5d0859b0a1e142c0d18b50937328d439d89b89dbf142c2cd49b9872228d47528ac313720a4c1ed8ba18b360cf40d5850b024a03d45688adb15ee0b443c249b9937228d475281950ac62e825a8c6890d3e2d444dc4eab869e0f6a752cac315f21bbc57e4e918cf20bb271ac39f1da91d162be83bb0d2e1d12124c0770491387e064828e9b2f053c0eb4ab78bc608ba55ac3931ace19e439e88110ab128de19280791dc128d651b8ab5156e158c3748a34956f065455a474582de1b9c3a281e8956b28cc3778a3687232ad41c88ab69aeb0d4c1ed4b758bce178c3714b53873e2ae631b86e0956b2ae455a8b418ac6065255cc6ef1571156631285590db12b961d58ed49557113c2344a9f8756076a547c6231da92a260848124950f0d441334a538ca6044423d496d891a13c426c478788aa1e1a06bc0d7150e25b437b8ab692db2a1c06b83a91d222ad40fe8a531d6225b2318c6350c6216fa543c0d715722a1c3778ab4950f035c555839b150e3a4455b4a8781ae0e4253bc34d07ad29d62b889d5873639f239dc35507b50e463748ab881af0e4406b89d516f21cec75249d59c5e2a2c4c989b79e1a2dea4c9c3a91d211f2e06e87ca9253087c18147cb81a600aa3c3c105017d1c4629c846e81af07dc06b83911516264c1d48a8c874f178480c40d781ae0e9c5478b528ddb1c443e543a781ce0e9c0fd81f71d5628cc5cc81d71dbe1d6c1e883d31c6635d422d8e3481af0e4406b81f703f629d41c886ed13c22a3c4a746ed81ae07dc49486ed05a21e1c53b83a113271bdc6cb4787874e2a3c2b28ea1029e264a376c0d703ee24a419e86ed151e166c1d984ed0a16143c5448a870af605bc34a848d0f0d1bb606b81f712c20e9c2b28ea103521bb474d89b68ddb1bb44dc470f8ac61b7a06bc391144a035c5728a9f15161cec3878edf13aa2dea572c3a107522d043398b7a953f0e4406b8a2515ca2a7c335850f16ea19c436f8b7a95cb0e4406b8f0b153f157c2b18b750ce22dea06bc391144a035c5a0835715c91c3e1d08a8b029e3bda06bce1f07222894494830f05ba0d6c06b8b751dbe3a5454540d7872224144818a251e1a2dec1d4873b0ac61c3c06b855714f51cee1d48a8b0ae22a7c4d1470f8722289449482d11e1a2dec1d48efb120a240c19e856301ae29ec1c789a305da) (ReplayFast.packedGroup 6 0x15c0248047008a32bc63e8c2f196611ac401845b0f561c2c7838cab035627c404e8a2e80af234c65d81b7050208ec0168cb717a2018404086c700ae32aa140c5c70b9232bc02a8c7c80af1c5477487db005a1ab46638281051232bc02b8051185e2834661865f05f21a2a02bc02d037e31f402b898f04390a26016805500a631f4617821d05ba0bac3518cc285033ba43ed802d092a0fbc657805518fa25a410e423b836e00b400a8017196e234c65d8c05024207140e085c10bc2178c2ef8caf18fa330c11d8bd100ae10bc140849502aa0fbc3d5871d0e160bd4655808100be0174238428199762f442178c7d037e0a043ab821d05ea0b744c38caa85033bac1748cb28477330c63e8caf06de14d41be8543008a30bc265830b093a0bac56a8097132d06de65b88d319762eec60281c3036e071465984890056082410585ad18fa322c01c85c90be2257420e860b0fce1f943f58ee91d5a3e3c78a821d05120a044b48f1d17a20ad437d823a92d312e425b8c2f05d6330a4aeccb3180a32bc444c4290969122665988d3197630142a381bf0a6a07041ef8caf08d6116c444889f10061e9c3ca845b085231940fc848891a704843a8c5470a7a1c6632a84748e1322840fb891288e3313451b8c8a87ef17ec116c41f1e5108962ed843701fd04861128121197e30141168caf07ee015463e828b00922f44016821b0ea61d5c3918f8f08e232ec659845d086a033c004808088e301540298437180a32fc63e828b185e0dbc1c0829f0a8e14d41be846f19661d2422e84b719860c2c1758b1287ef01245e88cb707ee10cc65943f780922f4402a8c7d0ea2086a116c121180a32fc11285cd08be0fdc1458c7d008e2f443848051185e011c5e8802d07da1e9c3d587230e3a01fc004822d01990fde29a854707ca11c40908c05197e117c112836f07020a7c1fb804700a22f4438c8b1304462b1a38ccc2f07ca27f43848b1c87ef14d42a383e508e204846028cbf08be0894016836f07020a7c1fb8bd118fa117c2e6821b0eae3bac1f68709885632ca1fbc1bf14da0114617822d83923192090c12106de0e0414f822507ee33b41168be9008e234c29a854708e2306467e845b1e4508b6090836f07020a7c11283f719da3064016895d190e01446cb8ced0e1233b44ae8c870bba31045a887150e261c643ed8f190f1e28346928765193e095c300822d166a3ff416e8cd9061e0f3c1a3495d94221d5c775870905d233f2384c42b19f90fde60c802d00aa012402988d3190e2fa462083f71e22306438a87131dd23c6478a82170f1625a42cf85c10ba60b746898cd91a4a25743848d0a92bb0dbc25b83fb0dc21a22384c06108461dd4562840d13f634a41a884cf1f690fde0248be900aa321c01683f707ea1c2438a87131dd23c6478a82170f16174c16e8d131a4a10dc68587750d16197c694470988222d42090c36f07020a7c11288d502421c2414385470a6a25742378bdd131b11744c6495d8e120a1c0df8049008a2c5461a8c670392257404b8a5a962b14d42a3804908e20a1c7924709805a151c29a8bbd0092011c0228471181a234c6008709182a17f458a8b99162e10f478d8f8a962f2fe460685350a86304c262849916412c565fc8c01181a0dbc29a837d0a86308418584cb16291c263d287571dd6382c608412182420894384841f18211c26016806101021c543ed8ee9162e30042e78708962f00b40e181c51de63c4a384c8d31e2a3002090c5470a6a11bc090828700f608941b78381053e1c244c6c12713191c26030845d173233e402a870900090486112802d0242173c4a987571f1e3c32090c287044a0dbc1c0829f0a8e070c29a81c502423cbc7858ef300a21774111826108e2311c5cc836f0a6a3b5458b49fd837e29b429a854302762c844fe851109892c5e0df8a6d162614d42a18b25162e04ec59089fd098a143c37a8b22962f2c4c1bb837d18661a1c1a0865f06662c5a623c5350a8e11c41b781bf0a861b8c2658b99162629b45928b210cf204ec6234f0b850e0dbc1c0829f0a8e14d4785846f000a185420f8b1c9e5f0a1c1b78381053e151c29a8f2f08de001422e8ac69e5f0a1c1b78381053e151c0e18535038a3bcc2388b99158d0486143807b11aa0dbc1c0829f1e5e187c09089729e5f089412b8f110e2e1e54002845d083e120a58ac49d05d62c52792c45f1e472b1c78dc09713193c4e60685cd17320fb2788c02d1e1b018403e4f0b88ba001277dc60104993bde1638f2304712d9e21a8ce2969f02042078804844b089446ac5470a7a11d2469c8d3169e3062469c283050e321a112c36f07020a7c2a38535044a32fc60288d508de31f414588d308ba32ca46acc05197e0dbc1c0829f0a8e070c29a81c504123bcc232802b08e232bc22f85cd007620e446a892307da028c3d58bd10e3a2d4246ac417083232ec1318bd0844b089470844658386071446a422596ce0dbc1c0829f08ca151c29a846f03860714112828711a62e6422e83df1de6325401580050bf601b42d6821b07fe1d3c20886fc844b070c0e281c11dee300414288d317320f7c01585bd0b5a16cc2dc88a507fe194c11280a302313bde60881c3038a07041048ef3005630345cc8413116a248c32986150232028c2214b9b8146185422148d5845e08242d5802a91a7))) (q (q (ReplayFast.packedGroup 6 0x14d42a381c31de611a47a9853d0382046c63980d70886122423a4121836e30ac0608121193e01dc02b41218bf204843d9c41f17d117e60908be900be00bc2fc4121836e30ac06081208e3315f40f3412180de0482332c1f91559136e0df81c115da299c0fb8aa2896b1bc45874471881e26a4232c6f11395103e37786f913590b161b78377058a25fc1ec86f912ed0b1629e85350b310ad620785c28437107c15a40fb80ae0e041b78bd1036e2f0403b8075179a2f1c07d82c5053e119410d826117aa1ea4238875e84372f441b78381058a0a7c5f48bbd1796086c3a984718ee62ef45f482870a8e0dbc29a82cd17ba11bc76a845d0dee2c92232cbd106de0e04162829f17d22ef4143812712e50b163a880fa84730aa426d836081f7015c0db8bc100ee2f342fd8075178e2ef45e8801d17ca03ec1548bed17ba10743d684b517ea2f6430182390c3a1ecc5f885c50f8908e65ee8bd1177a151c1c0836f0a6a0a7c5f4846f050e263207dcbc100ee2f445f280fb04da042c5e080fb00ee2f3402c85fb04721d7c3b9846517d21d74774878b1796178c00781bf058a09f4119835705ee2f0c5e481c9127d0b165e08077179a01642fd8ef681f701dc5e680590bf608e43af877308ca2fa400781bf038203ec16286650212259c238895a8ccb06fc0e08a9b14ba11c60fb8bc888cb0a1c16340fb84fa03ea0dbc0f51c2103ee1418ab71795030e21180fa813b135450e4097808217543328a1080af048446a809d00ae195467c40578186025c10581b7013a338c0e181c508e2015c023802b082e208c45980a110a1015e04e8c1100ae025c46a84710c0a093415280c3000a1e2c3a9877308c911c60618097041606dc04e8ce30b8e304402b8255000a254c77487e7082e059e2f78804813b030c04b820b036e015c04e816704ba09542388ce9190a116c01d82830baa3c5420986659da20fb2238c41d139e11c463f44f38f1617242794167812e1fdc46a409d812e235404e861f1c2102760618097041606dc60681c104ba096412a8c15181230042148167013a265a0b3c0410b8e10a40e181bf0bde02c43f387db1dd20fbc10e8f07092a0b740b38bf88013116c004428198520a9c64d41b7838607141ef80490055025e2a3853d08ee20ac1b7838105020a643df80c300ae04842a385350e3223544c3882908d6025c20e8099882633a204bc1bf038206dc04c80d7112e025c3328c66912f26bc4b080c91315026604e809912b625ec0648972836f070c0e281b7005520a60e181c5009200ac44b81b7914e07140e08829014206da453c1c101ae233c1418c60912f0dbc1be8411083a106c1d38c851a0e12dc25c82831a3630f418582eb11951c662a3853d1806300444b87191829225e20e88559c0a26ca415c7bf00ae04841ef882b181a300c20985fb0fb2307432a8dc9182920ae70883810242151c29a83df08d61efc0618377173e0f7c2a3853d038a070408c84750caa20ac6488ce918ce01b420e8e129057116c209882a8503151c29e84770f7e07140e18ef30a8e14d423582090186011c0158057024207041408c0d1806104c42a8bff01ae0284051885090ab17ec03681c50382046415287ee850307140e18209008e00ac77985e30a8e14f40e088550502046443fc65308e90a0602381bf18ce0a0412f823105ee30d40e4887e8503319c1b7837707ae33341e688b1013e0a0242ac45b082620e4415c923014622d23dfc7bf018604840e181bf06ee07140e08c6b10aa08242f18ef3008e00ac671882b046221fc44b81f710a23b1c458482b838220aa42acc110186015c1c081c306de071414c800505062484453809f10a6215401548a78386071445288a7005524860df8045012e30e40e48a5a88cb0b1c165827d05060f3c0028cd1008e097c232482b84c6028c67c841701ad1efe0e281c111aa1efc414c65302311efe64a8c110186015c1c081c306de0ddc0e282b9184e0a9c41588290056011c14c80050506260a244c2570c3d0026209803b09061ef43df80090e42033a061c057024212243a88547038606fc29a81c5182a2f9467c802f083e018451789fd050632141048ef308d6110c6748a851242248c061802b00a230f45198715010128ce3ed8701026e0faa4fecc1517ca33e45178061083e00bc2a381c3037e14d40e289fd190a0824779846b088633a45428b1d124600ac0288227187a2d2c09d807f1e560faa4fec061083e00bc4fe4a2f80c2107c01781c3038a116c6748ef3190a27f67a0880693f7035c633499781ae2ffa4c7c11112f1261e32a812092d3070c0df805105ee06a40af495d8be63ca2469c033005e300242fc0511465200e06b8c6e89131224401841d17b9200e21284888e171a8c2178b668d472f742148bd88b8312dc35c8bf08913122435185c08df70c9413746a3805e2e922e0c1c3038a17042f780611de6303401a8b4e8b831ca4600448989122f645de89cf17b9159e06b8bc8816b02d470d4489977a015c0e181c51de62f2c238c5c90ace1e2a206c40d0c0a180c653440d9a5a181c65142f580c21032144c61d1e710a060df81c10477212442681f710bd06de427826b0146207a02bc05711a61b1465d405791a632ec0db805704762f4421a8cb28477012465784291965015e4698cbb036e32dc60285470a6a) (ReplayFast.packedGroup 6 0x13c40b784d891973bf4041473d8e7a2042458c3b707722afa262c5410a661312144c695091a15ec14448a78ab20bec5d4437b82fa20ea178c37b05e20a6a31ec3a10d0218f436e46218c6218842df48978d222dba43fc2d30661204640886d881d703ac14c48519b9e36241568ddc9057183c2df48298b0a11d2185c685061508762ff869c83df05fc0f7821c8fef16240f987f71d5107be19a8607049a01dc0f748238d1e1b9a40ec0731ff9200e3788bb88c7715ac31d47fd86f60c2a3fbc17702251f8675f81688f7f088c18447bd82a60c0a3d9c04f09891dc60d181f28e2314b4388473182fa1cc208ac1770921044e08a81128eb314340d94635844e054c18442a19d7a08a63b5873882b30e8431a8229054105260a48159005517ce30a85f28e4b127440546bb948e05bc4f2466985ae19a2310c4530c411a862d485a50d411a8e1f084748cdf013c201463b82ba077a16dc56b05b517ce11f80a504d9165637b8b948b1f19bc3f0458d8c96193c2df45678c9a19442df453d807a257a216c4130f790bbe2118b5085d3010421640b18bde02c207ec25701f9036602f8f348023004406c42bf889e0afa048c5d30121023e04782ee837b00e4174406580ca163a096c1bd02590dbe1c9836e83830e5c0e044cd8082133226dc5e7166912f601f8a0c895b066c51b447f80e2282a031c04d00c511ce0358f9087e30f043fe42f38be60aac1f841db873a076a09ec5e3027903ee17980fa8133179404c443180aa3bfa213c26313d90e0621d8c8286fb01543b8437787821baa1b7c55b163d0c362ad84bd163d03b60ee8a3501d90b6e75081dd016e056a162c23f1ed50afe4c4846a85133c0c0f242818b1209ee0878ea8843b05fc1e28330838b0aec15f80b7169907062ae81d0827b013414b82328263177c14440fb82620b6a07cc7db1dd211ca04cc05304f50246175821c805b07dc5bf40038f7e02440168bdd01f22f0404c8be101f6000c5f28431088a019c2f782b3081636fc5ec40f9805a024409e809917c201d45e38077179a17ec29e854309c601645e88bdd08361f6407c87ad17da1edc5fa87250c06050418787590d762fc209ec099005a02445f080fb0a7a14d40e08bdd179216542c6813d17b2109c06b8447038a02440168bc906de0ddc1ec84da838b07045f08bd9084e185406b41b786b2099a09ec1c3037e07140e083df009e3bcc015820b117e222c450826703ee244c1ac886e81230244708809380de0df2048c003061a024431d8056812304f40498091128504f604c83810a7a0ddc2a181b700ae01cc03780710572138c162847f050232ec6268cb7095a04f2140c1b700ae0ddc039838100de0ae423f82c5050212b44bc808f129d12b620e84ac88ff25d40478946858b06dc02b80030caa11fa0dbc30d0c76000a04cc02d000607041628099036e03ec15986a30acd06de0db87b30a8e14f443f47b38382151c29e81c508ee0df408c40998f7e00b45f282c50006151c29e8f1f0382015c15980991005170603687b2858b00b416287bf17ca03ec00184430bc2013c23385c108050b163fb8057011a024c16247f78006151c29e80430c76046c23b44ad895a32ca3a8c0410baa3c5223fc5470a7a01bc23f463b837e071407480eb8c7603aa016c0030ea200b23f7c25707ed1f1600f8f3c8f7f151c29e87bf08e917e679685f88f7f195400147b38bf61fba385c5d513b917e62ea881c881b252409d893e805b01ec00185f9005a1044159870b005a17e40018411056633a42158cf8805b00b42fc840d00f607042218802881b000c0e181bf038a0f7c2f0804f08ce0acc20180f104fa0a5c64280330f7e326c105802b00b201dc03c80811852315c38a87131dd23c6478a87891f22174c68b8d1f081a1eca3dfc03300f6017c04087151dd23c542e98d1b096e1112016c5f900f6000c0e08ba5005a00d401980310f8a119c3df47c5837e0714078829718fe30b42f082b3080612e422247bf888627ea2fcc0571c2201d403b805900f607042fc802f0062234c60a8bfd18062fe421285ef1e6a30244b48bff088a035a2fcc0571c2201dc3df85f91fda326a3dfc5ef084a3ca23dac5fb0f691ece6cf8d1a8bf3107c67c44ad992a0a9c61343f7809a0fda08fc04b023d026604c8cf88913066405343f78bc60a5c117437d8236015a186c00f0086015a101c1c1037e3d420dbc06f1c21000e0018cfc8243174c17582028007151c29e800308ed03be7968f14800706dc643812118320e041b7829b01de046c5f4803318e60c340e181c50382107c06b837d00c2020464f8713041601dc78c802b009e012c6768443188217544ee8cd90dfe096c62d861f095a3e44001437d824230641c081b706de0a6c1be80ef8a8e06fc29a81c501de03a4027846886fb06dc64381211832046c5f4803307ed0c360df8535038a005c4dc80f0836f048460c8547038614d40e2804d036e327c186837d1de633b42348f531c22046c5f480351fd90df62a3853d08ee01bc5f4830d010a06dc64f8985061b1ecc244841102423064026836f06fa1074209841b1a2633b468582630bba0804641818f1f7608c4072830d060d12260e181c50bf106de0e181c5036e12245f480730bf33bcc2098cec8913107c0dbc5470a7a3c3c2a3853d08ee048460c81c5009a)) (q (ReplayFast.packedGroup 6 0x1bf6208804707060dc41bf85e907fe3e641838e4f04651a96210841d19ed12c6194825f04aa098c66b8c9d197a01b42fd84b10ec20c3c18b8d210d4a180c68c83610ec61e64357869e8d4b1b4c61386fd0d491d8665e8cd706e20de4368876107ae31c41e68b610dd22d8a3c7c5e70d091d8664e85fb00da0de41bf83330ec2180c68c8cbd19ae31c41e686b48ec31b4c613869b0dfb33ac27084151a111ad615482c88963098c12a8c9d04be335c1bc837f066231643d483150ec21e3c65e8cd70da60dc41bc86d107ae31c41e68fe316c20b743398a331a390ca62588263065209547008c9c896317bc25886fd065112c612a825f065212c402382090c560dc41bc83d70d6a0f343d68a25014625323d6c379014a035c48287f68d6b01b4631462b80da323a2e0c06d192d12c67568c8d195a18ac62786b519961b2c65c84e117fe1a7a194c25f04c61b443d18329197a32b43608cc50bce1ad466586cb19723e64658877f0b8e12541f784bb007e30c2194c7e504be0954131837906fe12c466b8c9d0b821a3c19487ad062e0ccc6848c590342335c1b8837907ae31c41e68a188b83098c12a825f0fca12c461485c1193930a61318d2104aa327436982a91a320c8c1878ec8984f1b54369820907be17a42df46b38b861aa63608d26896312c435486c7199e171c0588cd28d531b54369820907be17a42df86030d521b2c3598ce08d53309c66a8ce11f321aa466f4c278d82309c35a8d10984f3e6435a8d2e896312c43638cdc896317bc258860b0b8a309c3ec8c92984f1f646478ca50d963e6464c4c218b8e17146784c1d873e1b7a60cc2851e293056039804704aa02aa609c41308b21734205800107d9047e022811e982315840ca4c0d813e0492604c1f301ad30162c183c103e5300e2278ef098030a14077474b85f21d2a264c071008a13225ffc30f02812ff678b807c81c7038c2364bf9805e02025fac4151ca92fc60028e6317db0bac6d4422184420f523e7c7cf0b252fa61cf86dc97cb0b4c1a58e968caf183c32b4be18dde25925eec0771df52cd61dd81e8919f15ec46745f386a217ca177c03305dd00460df801095170ecc59a4a0b86a2282a3dfc3570f7d04560a38114812300f4048498995163852034c04100d107164c481c497b305ac76942a380ea0a8a186c39306192f562d58616909b043c0924849909a07e44244bd183f621725e6c39303a115d62ba8577154922061b4833490f721ec44040198032003c078424b8416092a065c14501952f2e2c284e28cdf119c33746218a9e153457f42778b7e09dc31044938412124a5e4c5710dc52ef62888444906f14ec2a284748c7736bc0e48d7a87470e8c31d46359072120441b430389fe2bf2178c2a91779089e1d082270c6a0bc41814b7d87c616ec2d8869d09d5124e106829a84931bbc5be40cb8926032a102c2491c2e08125e3c47d07f61d6c2f28308978715c476580b701d92f062ef8fa30c7d2ef62fa82c89523176c80c49418aa6153c2a68a90927f25040fc893e85e30e841784bbb874a249c3714a7d841229f25d2c3ff002a16fa4e7c9cf01e12dde27f8b76973f037c01542d58b5a16e431f40cb85aa032a259c191026512ae25984aa910322640fc888090f707ec0fe887a94fb082c1334a559d0210946ac466594aa199453e4a5583f607f452a4b998bc20fea337c5e10cdd2e166ed8df50fb2374a51fc4f5147d2d9e27a84fb17092d3e2ee8aa6854f0aac1538dd4936313ec27f89b08b5f16bc2d28684969b14bc0994a3f89f628fa5a5c10f03e12cf60878790966b15ec0b781e8964b16ec2d5868a964315a423186de963f19dc55b427b8b120f0413d4b1d85a22b523f0c1bf0fc11aee35d8a1e8fc315c43f04a338bce1a1a2fcc0350bf11f1651987c50b7d2c5e0a681d68f8b1f1401281188e870ecc3a14b15871e155c6954a57837206ec52b4a0b82f2282a2bcc3b50af12c4e1688ab686f70e24176411382260dec0154ad584e20e343824ac7873a3d5a562c559146a0592415c61310552ade1c7873d039d28ce011801d0231277631c89dd0db926164c28a33168926161a2834116bd1c9e2968726912f1a4c44b45798af22612110cec3039d026e110809b04dd1cf609d873c955b0f0477a47bb884617ec3dd4a9b8c2a1972542c677161129de3788b3094db2d1452ec6f116ad296e1de8a76946f04ec33b82ec94670d0c59e4a2f8cbe203c34e4a0d85c20a32505c2d9058927f62ee823093f7061c2c28f9e93db04ec74841cf871e155c09d81ce8937015424d474382de15ec18f874303c91cf676782ec8037004c00d80a6872f15741cb873d0381277614f829b0e9701343a549cf809a012c18149b98d261a545da49b39faa0dba3dec61504dd088e11187bc935f15f41dd81e4932f0e9434185690dc51c661dd8718931b18342214987930e011c181498b8bba17641844989841a082c15d472b88a61caa4c3c30312ee08ba4c2c6970dcd260e2b686370e35200e1d28ab88b2b200c374859492f7124c2a4496b92ee25ac18149778606179c183480390062e4a4bac8d3149925ce2b686370dc508a6114828e8f7f054c3df496987823b1a4b3ca7f12c31bc454b495f8de22afa4adcb1912931bc45934947966224863788b3a91ab116426648d38dd2293a467c695091a) (ReplayFast.packedGroup 6 0xde42e58cfb087a1f7c6048c6c8b97334c67f837106f21b442f786b30fd21dcc1eb8c6d01c30f345778ae70c4a0b3200dc16302ca038400d445f8076117a2e1c07d105a340c2f1831907071af4669430780fa086c416830708b2116c1c185c3092e195441b44978bba008403e86d50da608246938cc1092e16fc30085fd19421f646914497916622e421e84971a19170e03e85dd105a008436a86d30da208242e083f71a4e2fac2e88061006a020438a87db07de257469185fd0b7e19c446245c180422efc60d80350caa257460f438388b6116403e882d0706170403e882d07ee336c3548d148b83302c611846b8d82305a1c1c07d105a0084368831905ee178c54e8d27183611ac21f844303520e0c07081628b43337c03e88b50daa1b4c1bc837f041217742df86010bfe0ccc6528d2f062e2b72183c07d04561b442c7421b845601f461d85c1060e086c57f807d0da22c141918f20860f30ec2e0822b004201f42998541092a132c26285a1060e30fa2e0c07d08b2116c62183f717f516865798b070a0a2c04502869118950c1e2f7830711122fea183c5c7004201f41fb8c4308b236442e1421b845630ec2d086d30da21a1461d802100fa1b5436983710da20dfc1048c49060e11ac1188017008e01342df8bc508862fec10d85fd1889168603e83710a661b441bf85410bc6179c4bb8c431892132c22c8aff160a19e4569458f960e1ba4582449b80c2172a243c3ef0002186223ccf49097911ae57d8af50cf22b421c1c04705ee069400d8164840b179c102431980a20c62102c07d0da61b44416820485eb2bf43748afa840b1314342402180421044102847d05ea107c20c8ce485eb2f7c2098bda840b081429d822b184e17f4322422b80fa1514299846b07ee11a2102c20500420bd2102c021083a10945ef4021804201bc3084021808e104403e80ad00420f7c2d585b1046210441b8837f0bee1d8423c8f8b19d6104c67d4021882201f402380ad06e20dfc01084870b1e126a010c07d0822011c05585a1004202b41b8837f041217dc12881ab040a1f2c4b5822a840b01f40238411015a15141c180ab0b4217dc0d5825106721d8436a86d306e20de41bf8209017e040c2fa820510fe261c4bb827d0b7e1704209837106f20f5c2998ea1181e31a46498cb1186e333c62981c9079a0c5453c45c199f632d464b85c10bfa08e468045a180fa011c208837f0a82082401585a1090f104403e804701560e0c1b884870bef17dc20a841319ed17de672841b19cd17d603e838306e208ac11885e3053d168619c82510265163e7cc8478890f10c4727847c88f309440d583068577188c32e421d999e33ac3608cf082eb11e42c7862680fb01f40ba821d04ae2f9c12986c717ad01f610e8257090e0aec10e8257090e094c66b80610b42309c3038d210bea1ec43db87950e3a01f40188c3f0bee1adc68445f7897233ec3968457090517d62d08c270bd63f1a2d0c21d04ae121c0308ceb006a01f403087131e32168469085f70815168603082c9099e1022243c4250bde01847a742c98da6181c34d421d843a0b2424383230d723292243c175090e0b242d086b917e51686191821c89631e6430c44878592109424343238da61b4419144878592017c38f432385f228ca164c4b1043a09840ba8be7193a017c65e86d319f618441648d1906463fb41878035005e00c47648ceb182e30fc69080b70636270462c42c98bea0aa41b082c90ebe1e541ae84870de61682308c5450a7611da258c21d04c205d417acbe70577107c67d426d8fb2346210ec21d02ea09b210ec60f0412177415d8611043a05d436a86d3184e16fc17a841909610cc634988f6865321e4374887485eb1b4c64985fb0d6233d434d869d099e1384187832902823ec417a42bb8c56184410e817517ce0aec61386a485772f3c2fd806d17a60e0c1bc837f0bfe17f41998bf705762fbc043831705521d8c19887990d5d1a965e786d30d622fdc352832909c21a6a352c5fb00da1b4c34d89a70d39199e36986d10d0918ae36386118d4a333c613817517ae199c66b85ff0c2217f46568ce109ba18ac3b187990eea335425b86a719bd199e3528ccf02ea2f5c647805f084a199c61385eb0da2182c2e28cdf0b5e12dc3628cd48d4b323c3528cd70b8e05d45eb84190bf6017c79f46a582ea2f5c20c8c8f0412177465686ad0bfa1a92356c6d50da612c42df46a58fb23372258c6d10c2a24ac374892c88bf117c1f6442f885e1c0a10ec17504da183c10e433196561a44597421d84120dfc1bc833102ea09b42ee821d0daa1b4c61385bf04da14ec2a084eb06fe0de4198861509621a943568bf7083233d2356c4e3062e0c6c62846a5979e106464944e392021a4447d44b18a761504275837f06f20cc447b8925125a1a5c6708ca9062a317a194c32917c610646734329882a108c5ed421d8da608720bac25504be0ca425886a50d5a05d41bf8379066214ec2a084e30d3d05d620886fd09ba1bf425c8f990bde0dfc1bc8331083a1a7c2678cd30d823294624817518b918ae6478cdd0c560d8237ec5ef06fe0de4198841718a6324c66786d30da21b0434e869f19e21694267868502ea12ec61b46ad84be12c436386ad19c11a96258832904be1a9420880470ec213744a584b90df91d8620e841719c9))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c6c28ef48b1f1be4377891e86470c8c2b74339821a0ce22b7c6ef09771bd449e44ab910623341b7890887c72ea425d85588707028409241ff87c20f7c1f181ff09560e0a2a2c7cf039d0b061608417084a35322a0c7970fb914ee208851d010d14ce31b8ae489ab13d443640ed975219ac572863916a615c41d585ab0b7600942ac824101da04d476d83db158e0eb41de833d114e403c04384d511a2238449688f711d622741c682710d9e0b440dd899c89ab0b2417a835e84e7006c13944d384c6185a262c557098719dc75d44898ae20eac5728ab90911128e1d486390db9125e1d48e7c864715b419144898c7203b2243c1cf173a128a23ec56913a90de61bc887088e718e457241df8756077a22fc56f14f50e0e2b484ca86f30e0c1bc443185a20d0434a874287072b0c4604379922a1bc449c42f587be0bd2191c3e107be3b82043c087064610541bc4323810e0f7c20d8323070609943648bf487a3099430b43c7878e0f441e98e32878f378c1e78dd886f30f7c210841b1cd5021e19183df08620f1c132845f08fa0f3c1ef83c70862021c191826508fa0de423985b10b76247c34d86e90dde246c48a85631eed11ce218832307be0f1c13283da887f0a0c1cb437987be1ac473b40878826021c741832308620f7c1e3825d1c5617ec036826508fa117c32a8379079e1ad2043c32308620f7c1e3825d082638ac036826508fa098c21f845f0b6216ec239874f1d5a0504043830f0d3a3a1a23ece570826397a239c2850ea111ae48483e71219117e72184131c7510c620885b10b56185c218443f87be1f5c002443187be0f1e1e38e69082e3a021e3c41d082639ca1c1c41106ff16c45ea43799d0a104c73a432386460f7c1bc8d4f082635621bcc41f07be10647344339878e3aa2199c5810d450c8e21183df082a106c6a6430785a60e8449442f581421102164c3df17350b1e1f08589021e11da136c5cf180108f6039823c8107017404140ef80c200cc07740838066020a120c39d1ad908be3418be4812f116c04b422b8b9a117a102c4d509a636f20b3c5cf1831055e23e80e5086103862e480b081b317ec20f80d880e3158c60e401b906e01c400d407d8a7614cc2cc40718bd20f7c36982090b1900860388488803708ac010807d0036059c61b882d02ae33ac2f78c21040a303c1fb8cef0c161f943f48f190ee632c4070831905ee169454e827d058e0a943b286191926016412640e198d232c41b883790da2333c1eb80e0843b019c30c42058182055c03e801b02ce30dc41680510bea0bdc10e4167803601f41b88533026a059c67783f7181e077c368822f0dd20814534422f94d608160e48c6882cf0aec0abc02100fa08242ee8240803708ac010807d0daa1b4c104820502ce177400d845915e622d40ab401b82ce177410285cd003600fc09a802100fa08241178667092a13141f787a30f563c6438e8b5117be011c21e8339154e31542398d04845f04d436a86d30a6615042658d030b96127445c815682cf081400d803f026a08ac010807d0a66150411785e7099609b42f781670e4a340a0b3ce0b1d9a059a136ccfb1a3a116424e8afe845f08142e6801b007e008436986d1045e17bc305880b0fce125424e87db1c1609b2117c2050b9a006c01f822b004201f4369820919f6116457988b507da110c3d380470fe208bc13e86290b1a3462102c01b004201f436986d10412081467f85e3048233ec2f7880b092a1274136c6851a05090636a86d30da20bd430685bf0437231437488c8840b086c102801b026a086c262802100fa0904304843f15ea126424e8d0e8483006c09a821b098a08ac010807d060e168424e8af51172110421f8323092d086e00d822b004201f410d826d05920c1c2d085d1093a2bd445c83231a2a125c120432380fa1b54369820907ee178c0ab8c16860f01f422d8aff093a349c41b86551a390b262f788890036086c13685ef00421c942d0426d8da61b443c7421b803604d411580210a661504265821b041214ec36985450daa01f401085e704da141445985bf0c9e11d2136c3230bce01f436a85450da614ec1bc837f04da1a3c16488bd16161a4c56f83331e7211d2164c68f0daa1b4c1bc837f0d221a544648ae306663ce441b426d8bce008403e86d50da20c1c1fb863f04fa09b40048c2484db1b4c50282c90d3632f464e860304d90c1e68a8a050019086e24a85ef1015006e115807d0da20e0c00d845b0b1d055e30685be80370e0c03e821b105a1504299801b098608ac368815708b2163a0abc07d105a055c2438495004211ac18c85e31a2a0c1c058446b80fa20b42d081570b820fdc2358c0a8b83336c3608d148b4301f469383f71845121e2e385d11a39055e24a807d105a014428089fd02ae121c2d085c104820fdc2e88d268b43008403e843d13dd0906010807d0b820fdc5f580610481121e03e86d108b22c1436b85a0870701f410d882d1a06121c1c18cfa890f086c00d84950bde01f44168d030ba2008430583078fce1f943ed8f19090d006e03e821b105a008436883071a06006c2fb84430b8517de03e882d1a060e0e28083828b971b442e1caf50ce22bea00dc307043632d4028807d0b860bdc0d28a9d003617d22e1c22b00fa20b46818cd30b861b0c67b45c38b8601f441680210a76) (q (ReplayFast.packedGroup 6 0x83413f82830c22046c15c861d05c2211c439885b10ae06e40e586cd07621e6c408461d9b6a36943aa8d868c2336046bf841d10c518364108359103d10fe1ce83990b5a16f4104860d10fa22ac46188a50d0e19cc21f460d873a0f6c306839906b2184221fcddf087e372a308c5ad0b7a1a1c10488530b76377c6e58283072e21ca306c88d0c131ba444841b7841608240db4607802a007401181bf01d2015a301c8ef0ce624d22fbc87b0e12222a2fac8590276211a075c39b002a0834104802301d6124a2f3c09f14f917362e68419083e36aa2e6cd33082634d22e5c2a90dcd170e0df86d107563b122dfc9190de224ea2ddc8590ce621ca2dbc6f1118d16c633988c28b5723c433b89328b4319c44764597867e2c4a2c7c5851d6d16360b783410d2a0ecc75a428989e20a222b7c10f1075159e27e83e70aaa129a29dc5d90efd0fc61ce856514be3a8460284bb07e1146e2b1859689c70e9436f44878aae04ec24344d5885608ea25dc0b70096005a0eecea906d207720b4c6031daa18740b441318262187433d863e85fb05e40c180d4852b013414a82fd1b8912ae027866f080617943714463883e021200bc01713a1109e00b8ba484ef005c13b4401802e2eea1fec0171641052600b81488227005c08943e3802e1cc21f0c0170b190b6e00b82da838b005c0e24131802e04c21efc0170c610f5e00b856682ab005c0aa43d1802e26d21bfc017124d056e00b815a86f3005c3e54371802e2622151c01705450ce600b846282d3005c0b44333802e16fa015c01700550cc621588d4865309845a7432380a2100217ac6f111c90b261f1859a858f01241fe42a7802e29f4415425180e60974128424b8c02097440e423b837a3cac5fc421b8bde1f22077c41f01dd047e2d2869a81ab005c06a8b9e81b7005c06d87fe81a3005c08f802b01a2057a0ffc6ef0df22e0a016c665157600b454941b1869606c2086c10d0f2103b63e387b8810f144c2cd4017802e086c04340c58b0e0ce2043c58f06f1007e07a801e804b00946ca40299d3a38c41548e52804b388c1568e50803f0a9c428401784360de42b78017018a18e432c4017802e086c1bc8b530add005e10d8379018a16dc2d885ab07c2007c00b863508ea167407b82c70b0a03d412582c90c7e0e7c07686df004a021c4688923125a035c44e888713661c62012cf8b1586146a00bc01f0b6216ac125861707be0bd40ff8e6d0496007c2d885bb002e09941a68d5d0d3a106449683310019005e1ef82f503fe39b411d800500821754125801f002e0094014825d1aba391c20c8061100e35f4078839d1bde0f5c1e080d680530bd40ff83df1cda08ec00285d5018a3a3c716806d0646391c1b0875d1dd2254c0148d7c8647099c11dc0c505ea07fc74783df1cda092c00f85ab002e08cc1308257084e391c1cc8e2d1aba0aa420c8f4711c107fe1ed821b06f216dc2d5863f0652007c191808705ea000c11d83590a76146c2c281fe8653007c1bf824a86471bbc49642f58c460b26062865880533e3407b401f803e03b4014401f802e009407882c9003e092c21e81268593031407b83e108ea16242db85b10b5616ec3e2821b06f236e42b7424b818a196a00fc02907be110406285b70b6216ac1f085bb08ea03dc2c48f8d003e36e43e24029818a16dc2d5863f0cb1007e06283e108ea162407b88290b3a0f7c220841104360de4014801f002e009408880a30142092c76c884905ea2e1211dc6d1043615bc1bc421b8666031616483791c5e0b241bc8c110476031416483790b361904014801f002e009410d83230a5a0ca40788ef5155a0ef4498889f0b8623e407a8745095624ba194c2c906f20f6c2cd81270356219210dc0c51071031e1b883d8818b135425d82c906f208ec2d8801f004a0c8c2af83d11dda3bd41e083bd1dca170c08c80c50236031c32e829704d6086a063c3d104760b241bc83db0976166c2d885ab0caa168413086170a260ca2062c01f004a0b241bc8eed1dea0f042d885c302320ef4772837507b60e6c2cd85ab0052005c1ef8299053e049c12f83dd063219540d580ad031a104428485cb018a35a46bc8d7f093a21a2062c0c7018a138c6e881c91b45138e103876500da1ebc38084e3039204ac6dd44e38b6216ec34e8d9909c636ca2e5c2c90b96116c3f183df1c4a1ae471345cb8b9635c435c8d728b970b243f144e38636138a1e8c2c906f21354191855f097608ec2db85ab002e0094078863f07a216ac2dd86851082209c41e80c90c4a19c46c143d185920de42cd85b10b56049c1ed865d087a0f4226ac4bb11261ba444744ab8a1606345be4323859206541bc423b89aa20d426a82c906f2166c2d885bb07be0b1c48f84ab0476142c287851312221a6c19186e90d22246c6798cf50b02158c75f44ab89aa0b1c44d891f09560b241bc87330e7e1c6407a85c289570b241bc84ab13261ba448d45c387c23cc226ac6f10dee24f425dc2c916820de2235c3c11db50c8e235890485eb13b417a84d485931bbc164858f0ade2fa471a8569164a1cec43c42c98b1e211419189310976120449682c9119112ee19185c3112624c42e580c9097623722e5c323002e00942e580f1097718e425d45cb8caa21141ef8d791af6105c4968443014221e22e1c0ed097517061cc8f568b43) (ReplayFast.packedGroup 6 0x3bc14283811a7e097402480aa870313b403d843312f2253c12d81b4850b36746f0803d050903be6f0803d01de0a16208843b1a7e01844ae826d0a9a37f2077c0ef1bee37841428d3f04ba04445ee4285807a01ec2198127010a0acc38a800d1dd2059a077cde1086e405469f8127056600342e7828501dd08660058de0824335ac159800c807310ac6f9400b8072002c69f8069883e37ca005c039001601966f584131be5002e01c841100d217ec02483810bb6406422b8495043237cc20d8df71f32063c6ff8d9d007a02443a787531d5a1c8c0328d8f023635ac14180cf0016048210cc0690bb600e42088049203212546f9841b1bee252c7cc818f1b7a37fc6ce803d0256048201cc219007234fa10cc0331fd901a66fc88551bf210746f94039807221546fc40398fe6363c03780391ad6010c700811b0e9e1e8c0348deb08760acc771800d04ca173c0b382851bca00f410c8d9d05ce13dc6ff40398fb237f44a2803902ce153632a800c899b139c1028af682b700cc6c780b7041601dc0ad866f1bd610ac4ae43e9886a25720bac6c11bc9001e22c861b0bda10a42e3854d1826382c26683e90f5e001c01f8dcd02ea36744168dfe8a9b186c3d187a70fea1fc432186e90c4d151e3658df68a871b2c6f2423b847617e46b584bb1b3914d61d58bc88a6717642eb86da8a530d3c34f4323897219ba071c63701c5084e1d982128037006c19144c58276131225fc01b0c8d03f600d80fc804301140104251887a0942117c3a5045d08f612c823c843b107410e44698afa2cd2190c01b064110fe36887e0846b08d45ec422782a6089a13bc3e104ed088e1ab8222884f109c2a9854d087e18842998a64887f10fc21385530df214cc5a98a60887f154c2a78a6313e2076c37c8ae6884f15443778b1087e735b447286e911c50e1e1d4838687ab0da414042e990ba0ba442343b1915e21f40fb889485130a2442e437b8c462b9219fc33f05a20dea1c3c639092503ae075800286371bc444843178d8e37e2185c6f111450ba60fb884a85c31bc437b893a85ab1a4c42d4289908e07f4437428785060ba213fc2c307a9084e0b7828883bf1bbc48e418d8bea219a0b6c57103bd000e00183db06a60d5442740718dd20a1c03888fe800705b400188c682db05b4001c6e9000505b642181b710ed008e2d985ad0b7a1a743438e530416388400e802706360c5c6e08e3706b20632001c0030782008c44a8ac31095046636788130f020cb418e85290b95008e011802590ee231c0db88428047008c109881e8047084c00183bd106216f400183bd0b661a740dd857d042609fc1df801d00460f0408c86cf075a0f2c105882f104a1a4c1a082d115aa205c3c186e7063e0c74320816d05e2009213fc003077e2b0c454421380060efc109827f036e22a213fc3bf10ad084e36781bb00060ef41d6827f05aa084c17083ad10b21b3c0dd82d115aa214a16ac2d511fd084e0db827f00060ef410982e196820a1a0dbc09f036d084e00183ad11561b3c0dd82d11682084a16ac8d9163a23c2109cad504250a1e37788fc84ff09fc47886ef168223ba13fc27f050e2d04439428780060ef414387830b1a2b0c2cd850b11750a1e2d685bd11fe01c474a868a84ff09fc377828685771a2c5d44287958622fa13fc6ef10dd084e37788d683931bbc30141618dde24ea074c67311e61a4c47340c78dce02be320865881471ba449b40578d2623fa001c0c7002a083400e820f0046028c1cf85c3070a000c02b86230dc203c2051c0a304260f6c05782bb04ca213a057c21307b602bc1ce8399050e0b5405186230b6616b42de81ab06b21a1c074819f097e3fec32e40e98b5a16f434386230b660054104802304fe03a405086170cb902be1ed82130146188c2d68015041a00742de820f00460e142a18535037e151c02b860701e211a40b082870d0e07240d580a1015e40620e4c5ad0b7a1a1c2dd81c882c316b400a801d004e16f4107820906a60d5405683f302c20c2a16ac8d90dd2236a143c015004e06940af427f84fe0a2c1438e0684ff35bc1428d768427084c10ac8c30dd2231a109c1b7039721cc3748876839308246618c89050a214a0cfc5ab0ce61682051c0031d8a028c21f839d07320e1c0cf81b7115606dc43e85b107b60d3c0db833d11862084456855d05a21b64404880d0f021de44f688b704f622540fc858d117e140c45d419f873a211c1cc819f004e0f6c19e8387003a213c1a6885910e616ec42d855d0db20b44404880d0f021de44f688670a06064c4358c050b1a212a0cfc19f10dd028e2d985ad07b6183405182650c2e10f4050859b117e067e37a88728147000c7628399073a0e1c1ed860d0146072419e85b90b6616b42de8687109e02840d2819f03563aac43e88c3115a157416886730db2202440687810ef227b445b84bf084e02bc29b848f03e622ec2c6889483930e6447881c90356166c37a88ee83930e6442c40a380063b141cc839d087e0f6c30683cb002a009c04f80a3069a3d2c42c85ad0b7a1a1c42981cb0b76082c1048e1d1c0e368470187551b26001408d81c90c21072e2dd8213042a16b42de868700063b141c3820b0396369c7268e211c960b542f884571c9209fc71f82b31aee072620e81c9110909fe2148172839716b42de86870416))) (q (q (ReplayFast.packedGroup 6 0x135411d8d6b1b1e012c019808108821c540ce80f8801700046f5800b1df601cc69f84190061002e0008deb001614046e685d500821bfc6de80111a7e094411e81a51bee104403584090f5e1f6c1f78fa1092a37fc17d83630482058a008c0011bd637cc2158010806737cc07a80011bd610ac03d803c801700046f5800b1a7e00cc01b8df3085600f60928978806f00cc0058d3f17ba37cc0008deb0856263a019c00b082200c669f801180c200046f580350e99002e1058073008a3bec152800b099204bc01084110056040c0598d8f00ce0042005c0731df60a94300881d078631dc1908dcd008a082c0008deb1b7a0cd416c802b0166002c2088df300d600446c780b71bc2005e04b8d6a80233a9c204400b84a237dc0008deb082a139c57b4001802e34fc0088df9000240546eb40019bc200040088df9031e37dc00b8d3f087600c4264820509ce36f40058dcd0a0208d46f24031802237e400b8d3f005f098c02c4011805e373400b8d3f002237cc21c8df7082217bc00080310fca3c64274821d1b7a363c10c8dd7041612ec6f084f31ad500c601780b11b9900be00880171a7e00040178dff0982026442f8301105a039c0528162805f004400b8d3f087200f200bc001006e37e40188dcd0a02379463b8053006636f407e8dd700be081c097818f1bee082409a8c7518f631e421180551b1e01d425d80171ad602cc05e802f010a232c3dd8a1d0e2a1c4c26784d10e423ab40a0830f06260c440cb812d03da12bc3968457019a033c1c9827106cd01560188dcd006e37e463b800100a600cc6de80fd1bae063c6fb84231bc21ed43b787628067000401b8df9031e37dc0188dcd0a02379403d816b0366139c10280c31bae095c4f94031800200dc6fc818f1bee108c018845705de1c5c3ca8090806300c400080371bf2063c6fb8053013237fc0198de50bb60ffc20886ff1b7a08140308171010500ce2e9803305de0b9c331403780aa00dc6eb4055802201dc22b80550e2e1e542088091890637ca03bc001013237fc35f8df709721cb402cc2191b9901560088411010900de03b85ef0022104400085e9006e379402a829d1ad501562a385ef0022104400083231be6003415a8462806f094c18c4011800213dc6ff86c1000213dc6ff80111b9a137425c803c8023379410c8dd7006e096469f80331bc201540008c7718f600446de805d055e09b409040118416014c09784ad033601e419281930056161c0088455095d0046029875b002203ca02ac037006209640708d3e806f00dc69f80e10432375c105800109ee37fc029805500b212e43ad9019074e2bd42d285a70a3a1584338867715f610045684059800213dc01e8dfe80ab06a401ec6bf1bed00de000823d006308646eb40019bc201646fc8df3083a01646fc803101223e646ff85c50bde182c01e8dcd0bd200c40488f1d092a10e40008d8f00de01546ce87e70fca3bbc05a823101561b9416e811b1b7a35ac0958037027d02d6018803d016a3732048c0591bf200c46fb803d1b9a03641ee809081df1d946eb40d981b237e205ac2551c02375a048c6bf1bfd00c669f80911bae01646fc8d9d006210947f64091807a37340008d8f00b237e40488dfd0c3e094c04ec6c71bc9024602c8df91b3a37cc01883e8807b00046c780591bf2367401e800b1bae027469f80ef001a178405a87e71dd21e2c3d280911ad609f46ff84670cde04c46f983e91bf902d669f80b51bf103be69f800b1bae37e401e821102ce1d5c7748f8f0fce03843e480830bda36f46fe861f0df60ada070c4351be502d6212821a813b37e404e8ee90fce02c60708df2813b1e2c3d281671ad609f400684671f19000602c8df9000237342e48df3043a3eb405840778e523732000c0591bf2367404e8001006e00c46b58d3f00ee17a402a80f518ee095403983f704e600343028dfd05e603fc3fd8411096102762f4805501ea01646fc8c77013a34fc077825500e609cc30280671bfa03fc2088619016a1ec46b5835d07ee0bcc00640ff84aa30540ab812281df01646fc80779bae135c3b1879900ed027602c809d1bf103662a18df6813b27ac3898f1900ef08746f940599be601646c780671bc2176c6ce809d0bfa03bc06c80771bae002c2698dcc80ef176c03b40d99b3a01646c7806701de02742fe8d3f024a00c420f8fed1bae03fc0f1849b045a253c38a859f035a3ba406c41e384b6078a06ccc7701b103fe02c81251a7e0e046fb40ef98ee104421d84371a7e37dc0188fed1bae01fc38a87131dd23c6420584090b3e081406cc0790dfe12fc6f287ed1b99027602c80f680ef097407f40599b3a03bc03a806f00ee36f469f8dd7043237346f0803102560164007809d1bee10dc26e849501b2379413081e313fa17f416e8dfd027e07ac1b040d981b237ca077c0ef1b9a085c6fb843709ba12dc6ff820104c21af46f2420181de373402a82171bee31dc25f8201044a375c6f08dfd04fa01b411c42258bfa078a10bc0ef1b9a085c69f8c77097e375c6ce803112f9085e63b84bf1bae098c6f08df308361f644308dfc81df37cc6ce82191bae378401e85db01de37dc21b90151a7e089412d8de505ca0a1425b83fb2032115c0278d6b0506085c3a987570e463e3c5fe42859b3a34fc6ff80610a7903be6ce82191bae) (ReplayFast.packedGroup 6 0x1a7c34b800080af129428f84a680ab165437c85950dea1bbc5cb404b828600f2022c3ab1785000e00182fc8083000c0b4403f80060fc201ec00301b500ee00180d4806f000c13b403580060ff2019c003029100c6001843e805f000c089402b80060f8a014c00307c1009e00182da804b000c1ef402380060f5a00fc00302a9007600183d08037000c1bf401580060de2008c0030671003600183328017000c01540099f2e1b7a003c1d703b20da429681f28007003401b8007000600e40194007806e002c0088015000e002200ac0031c5e006a008c00d001600dc0088003059200ca008c0070416009c1048ac50022229c1334011804e001c56285591d960eac001820b002a00741078209114e09a4182861509ee02a4071811b15ca195415e801105ea082c00f8851079e362a008c20b1216241c48188df07ce007c6c6400d806e0026004800380060e1c1ed83590395002e01b80110016000c1cd84930c4600d406083870b6616f452d83db06a6003434e80010c1203a41cb400b802200cc01180090b6616f47ba857f123a002c487402396820b8200bc6950001004601b802f00220e1c001801700620e1c00188330bce0d4447a835711d20b4404f833d0ac6049474c80f5121e1e1401c8898802f0e1c001828900720ba2008c01101d60022008c02f006e082c104803d002222642fb801705d200ec133835711ea0cf4474812505a203d43c28edf121d00461ed803700060e6c1f98209041a0a6c0db803d005e082c1a68353004a004413586550b5a16f434385b30d3a082c01f82d5005100462d685bd06a61a1c0db8015004e057c1a680350416099408d8071007e008c30e818d0faa00440b08934807f067c3ea81c8807b00245568002805f0b84017831a807700dc1058209007500be0fb830b007200ba01dc017150e0ba201cc5831ee900de10a85b7115e0e1c0014035841a08240fa80028037006c01a88a0801300242df403597a221ba019c02f0063077c489402f8df21bc449b402181920a841b7401b97a2212a00bc3b1013e0ba2008c6f5014500261708008801b24ec2d985bd0d3a015c000400b8d361a4400040098dd22472003c5ad0b7a268c54f82ba800300246fc80011bd6001c2148df2800f001c000800b0012110a003c0091bf2001c6eb85f1000237246f54007801237e42f78007000237ac0048df90b8e182c0b987e508ae3c646f98459111200346b5821d1b1e20547c682971b99001e0048df9000237ac01d803f008235ac6ce8dcd04aa20b41fb8dff001a05d463b8c7b00c6093c6fe8df3001237e400080071bd5002e0048df90bde00046f5800b1a7e201403087eb1f1e10ba005c0110036002c6f281ab13dd00460048df90022375c6fb801704b2150a00bcde11bee005c0048df9099a1a342a1401b8022375c0048df904b2027200bc0091bf200046f58043008a011c6b58d9d1b9a12641434011800237ac004896f1bf1002e18b80098012375c02c8011002e002c69f80011bd61774023801b1bee10f40178d9d004206ac1ee80ad0c2e37fc03785fd097a363c7068dfc8043002c69f801b1bee1f7c6de843d0022005c00480211bad00be0058d3f003637dc3ef8dbd087a004400b80091bae1404010cde5066e0c5456d401b801634fc00880091bae00046f580210a020f7400d8d9c80431b246f2401b88f237fa00bc00b1a7e00240178dd680230004032400b80d200246eb805f000237ac01a8f2701de00260008deb0012097469f8039000237ac004825d1a7e00d412d8de51bc2095c6e680110e2a1c5c3ed8ee90ee6059c00686551bfa0f3c0048de104ae37340008deb142235ac0058d9d04ba34fc6f9801b05560b2a008c00b1b3a00046f5800904ba34fc01a8de104ae373410586490106363c6de84bb002e37ca005c0011bd6002412e8d3f04b6379412b8dcd1be610ac3854009801234fc0008deb0016367401f8df3085600dc6f980090022379469f800b1b3a00046f5842b0e16373463b8d8f024a016c4a181ad01fa01342168d6a8023002469f86ff1b7a01740008deb0856002c6ce803f00fe1c543ed84bd1bfe00446b5874b1b9a0cc40068655006500460008deb08b606f411583eb1b9a003424a82f909b618e43444009802235ac63b83211b9a37846f98283000200246f54011800237ac63b83211b9a17540398efb0c0220741e1830f0016367402180110c3e0ac408d81c5141e029c208843d02f237dc6de806b0041004602180731df6180440e83c3001637cc008865306e100861029012802300046f58c7706423734039800b1b3a1bfc6f28413004206840084021808600046f580ad087a004641f8df680171804105800118ee31ec00584cf002234fc1288073103a01146fb8efb078608140978199004211fc195802b05463aa413c85370a5a14e41c280bf03aa034417f80f2802337cc0008deb006a10ac0088dbd00ba00c46e6882d1bfe174403f87150fb60fb422c845b001a1fbc6b540319be600446de805d000237ac21580350062363c01bc61f006725746fe4031800237ac215803501021c5438987db1e320cc400686550f1237f200dc0011bd600d42ea8f1504fa10ac1f684570662003432a8dfd0096363c05b815b01e1004663b80790036373437f8de5025e00046f58df3085600d403d820b00c2)) (q (ReplayFast.packedGroup 6 0x1666ba89f8807f063c0198059024236e401f4059831e00cc01f8059140636e40944059831e00cc01f80591b72030c08b81b2818700fc1208db902320dbc399873f0e3203d42c0865308f6196c32c845302cd01660c7803312b200fc12080c2807f00fc5a08120807f00fc02c8b4103331ba44ab405992b200fe0cc803f033e016413d81b38dd2279a02cc0391eea277c2bf805913c5067e0cc803f1c5e2d0408c83bb0afa399c07a81e70e821cd41b781298dd2280208cc6e913b100fe1ed89f906a6046401f8a1713d2288c4ed80970252157c522403f807e27a208cc3db06a6067c4ed8b41023229420cfc565142e288c2cc84310afe292a0ccc19907b60d341de8edb0dd227da08cc1bb1406282450b8271076e04620ccc3bd1dba3b6c1a487d5032f280c5288a1713b62ad452241938bfe1a8430b418f8066063c0c4ca2d168206220c7cb41031b1bc437b8a5083131ba4515418597321d2432e4169874a1b7c76a86810cfa008c00e865b0c020af2019c97502ea00cc23589e5094618e40b48155142505a6251866b08fa29044ea854b0a5e29d44eb863905ba073c09d87330e6e1cfc3e38a4f0cba26bc40785d902d63aec01b8a470cbe05a2019c97502ea36e44ba803313ca05ee2358174806727fc4ba8175147205ec50987a1148225541a48a1f0426291c527857d004e275c1b780330e6505ee50383b7037605ec50f834105a2293c349857d01ee205c3a087830dce1c64156831c82f70e7c52d89f482eb28a43788a4e82e70e2c1d7827e81c30e84070417186ea2772073c6ef01cd05b634a8aa8811b042c046812482d3161427541618dde1be457840cf8dde1be458d404582c2103c0b08045077e3b6c06741678bae18fa021c1110b0a294c091812508aa010a0a1c1431505059637c8a8282c301140abc1111435030e1df80bb8222194c4f08123024a010e02180f0808b04c4095846b0256055c2c58161127e030c1018045091215c45728ba91d9602ec31986d10b0a3c242a480290a7d0586098812b02ae162c013815d8dde05720afc39f094618e414f829b0e96098432e415d93b607e44f4415b86de12043e7415782ae05663778a0882af1bbc0ab895880830edc02041578dde055c51e413d951e04f20abc131025611ac37789e9026204ac1cf86ef0b160edc0ab815914060dbc01389da82b329d40ac89da82af15dc0ab41598aee0e7c23e84a30c7205640aa8a1682b329140e781578e661cfc020c1e7008207920aac63d029b19f40a5c0290cb101a6399873f00d2079a09ec36f019208a208cc3950c4a1b341b780c90e661ce41cb832d0ed60b8a073c6f516b100c624080e6804f2ea42b885851dba00c40138a31077a0f6c51a851d05f605947b28a2f09c903de1dc86cf1639022e572863314ea01445d4862d00220e7476e83bd07b63b2c0a5835f007a183c122808b04d503661ba8eda80d303d439740318ae228c40138a350061004e0098068814f01340534059899e0162032c3b9023100d61d486390dc500ce1dd814c806316141d58ba915ca00cc40785b5003a3d9401880d8804f0eac2b881bf027a00d41d5814f004e03da019cae50c5a18cc2b88497175216140328053006505362c2873f1026079c0f280f502d603dc4008641104613aa020c0f502d61cbc0204149874a006c36f40418b0a03dc400804109d5050e1b78b1a806b193c01a41418dde2cca09fc3a50d021b72098c6f9017903563778ab2817f3aa41ba80bf03b901461198051009a05b2061c40f018611f406740c3881e035439d840f01aa0e6c14980c3019e29d437789c31336259404b89a081ab103c1cd8ef507b60dd406a8d75019e18e4098829e81ab103c77a83750736030c0678a750c72277454d80d480bb017429e413d8daa1caa098c63909461d2c751412f8dde1bd4588412d819a03aa095c6f50dde2942090ca3b0dd228f2089ced50dba15a440740ff85ce2fb207ec52d09bd03e65118a1716262912079c64f004903be14f85e3053103ae2868bca81d3162c02a40e78aa613e42a240e389f62e2a070c7fd02b103562c580d481b7070c4bd40d58a3a035206cc66109d503560b189b11b3610344a840d19ee62d1c3388b42817f14c405f40cd830a0342061c0c3019a03540fc8be081ab1bbc4b840d182f6002a066c0cd14ea033e37786f51399033637c86f508e626aa061caad081d02f63778a2c816b1bbc54140b38dde2562058c6ef13b502b63778a9481571bbc52540a980a208ca053cdc5027a14d2019c67d003600a44c680f71f1a01bc23a816d08aa00ca052c54f09f20f9c2c9854108c1028e3778b90813b1da41c483af04e2283456a409997221a4c5ae409785a20d0458f409195be1a4c5854085871e0742041c7070b4502062548c0280ff2d945d1407b873235b203cc44908dd01de5b7869f1372000203ac6f50dde2eda039c8a707b501c64e486e9138e2d044e486ef138901ae311830504220a42034c03d162d019e2f283fa80c303044c14007800e07c40a6814300c1001e0c086eb03e2001c1b98369020e3a845a6803c80cb123c2b580650d06265c0ae83a30566132a032c571091e1a0c0ae8505098d018e0bc81830079018608381010015017e083818880a70eac2b884ab02da014c04c84030bc214d202cc30f00b1016e33b848680b3) (ReplayFast.packedGroup 6 0x14b406d863715721c4407e86db06d60a5408d880f01de061202bc06502ea295c05386cf00ae15b431b8ab90db60dac1b485b50de22e1c5578a7f0afa01e45c6818715da027c1a8865d066a1a6415340798aae048c262848d01821f0c03c852a80af0194053817500ae1bc45c38b7f14fe19dc6b3813b0e6e1f1c576809f06a2159c5bc850d0c2a111c1be826e81df0d440cc826f086e145206dc1b70de22e1c0778b7e8077161406d803a814f22c41c68b95152e2afc5d882c303ee0d141104057814e015c5c380ef94fe016409440a7805a2a4c5d58047175901960ba85710756156476581350182029c1ed8ac31c6a35b4149833d0c462b5c566838d15c20b440c487770ef61dac0328b0e814f05d40e380a7029a2d12053c175174207040e189851d9603042ac8135075606fc368838d05a203bc0db89470d9e0ed41388ba915ca19ac07d80b905da0e143bb877d014e0f24196879d170e001c29284c3171903be077817483872d7c0108b6c838301440ba8ba11d961564025808f037b2bb40108b02836f2e540108bae80cb09c4147869300c905d60ba8b53004d027631b818c80c3018404e418d807606320d9ca7f00b2156c0e9419f8ada1c6a0ccc09f1d6501de58c8a7f00b206e44c8401780ee066434f801716e1066634f88970001065e555871b06fa023c01d41918f422e1a0c7c4c50dda05420c6c46d08de0fe4228800a813b1cd45e681cd0a4602720c4ca8505d901461d5857116ea01420a9c08f04ea03ca00dc02100ae18e425186590c9e192c00d8a5c823b054c04a811c82ab18e40aa84a28303233c7808a8a81f302843ac4057804e00841d4863900ae125c2b4818103121bc45b88bb101f22afc08b877d01821e7414f84c506ea1bac5da4189894619ac24b856903ee1bc45b885971761015e01080270302125c296852112be125c2b484a30c7207dc3788b0f0cd62ec454d813b039e2e9c39b84fd07ce1f1c02b4185864e093419d41819d622582010c157004101be0da817b0a1a035c5e3806e82f706b427081b480d70b3c1b283a500d61b7207cc0f916e102a604f8351047e2be40d682670c2602a2077c57107563a84765804b01122a22010c921004e008407786f116ae2c3c4d18a97075e2c9c1618b7106860c340fb8167157d05be10887bc81df03bc4a44167813e2132077c021004e03bc3788b7105a2009c1d782dd04e20b0c0b381f7157e03240e381b90712045c5d8856902de264431183d51da905be5b88b0f013e301c0b78019030207c42838101003e06ba0b7c9b90d3e3322077c6f107122a5c5b88571153e0eac7508ecb176204d406080ef014f09c4161877b0ed60dec1474021804e029c0b78021129104fe7828c0d020a273a010c6f116ae0b4c1a58021157e017c0bf8791078a07bc080809f01e606b2010c3a503ee04fc010416f92921bc41d782c302de07dc59e8abe82df0d1418640a7804e029c013814d92c2268c52e40a792c20b742b883ab1d423b2c053804b011e12d209fc623027e053436e4167930a0c320b1c57d02de15e43a2881901ea1c3434b848d09b213bc1c18b7882a70a042b7837502ee05f401580150f0d04762b7810f02ee05f400a811c82a30e3c51b414585a21e1407a812482670e3c58a86770e7904a65c68123962a2e7426241218112002a08bc0f91d9e2c5207cc13b01dd03ce0a28153001503be33b833e811b051400540599632032453f4047891a13c402d4027804e00cc02386e912b1011e5a08956806700e40138033008e09ec02c857f1eea166c28480d7024215fc2cc85650a06166c28481851eea1ba452183e7011a35d44fb408d948627643448163142a19dc09d8dac80b328f42bf85990aca3dd428183db067a291452889db01de0e6c77a8375077a288c5b48059142d011e01c827b01f2009c01c8b41008e045c3748a3a808f166c3ea8519011a06542978e2f07b60e6c77a837306ea0ef402381910d3e0054099816305f60bdc334829b01e6167208bc7d5032a38bc08b83490b3a399c32080f50366048c3748a4882471ba43a28a20822f1ba450a8a491402276408b8a4282331b3c348848d0f261b9a07cc03904f600e407c8026822f13145ce8d6681f328f40ca87d5148a14bc5a08a5113d2292c71783db0b361464338808d01de0e6c77a837306ea0ef402381910d3e288c00a816f0d2a04cc8058dc681df01640cb40398072062401340c3821e1cba037c3e71cb900e6013803300de00e40c6406f968238bc37b89e703ee2762013c97502f625544698175149a3b6c1ed837502be29344ff89e502ea293c2be8edb077a287c1ed833d075a36e450381bb0d26009c4fa8d75142603dc1688069902e1e0c37382a90639009e0ba89ff07b6009c509835313e9009e0ba8a4f1db60ef450f86931b72281c13889e50afa1b3c1ed833d075a06ec51c838d01ee0b4440b8783065a0c7c37387670d761904013865913ae188c70f403f82160542019c033031e00fc034895913260662034c3db067a3bd41de8aad1c5e264c06181b30736166c55683db1dea0dcc1ba83bd032a14bc02380c1132638bc19e80c30faa0eb42be806f1aea04644fb8069038101be08c86e9142a290c04b8a20808f0a64093812301de1e1c023806f1542097c18c800b0a1212ca061c7d513b62944522867101f2)))) (q (q (ReplayFast.packedGroup 6 0x1940308043008a01040fc802e8083162c035804102aa0152020c58b00aa07fc1d285770dde050c399873f008101ae022858b13460152032c6f9005a0352030c80301d1017e2478585014211041fa812d08aa01660828476808700fc02140578902029201fc1590e7600fa021c6ef165100fe37c8140807b1a4434a8b3e805b1be4016803307823b6c07340338dde2d22016c6f9005a00cc13d80398dde043c6068af0806f13d45bb40358d220262019c02d12d2103a017c58b00aa268c05a402d8df200b423580bc805b162c2e0805480571a545b94013821e1624140856f06d205dc0be803d002602fc0174021821e162475b401f801a015200dc36b1a81003e6ad842114a900360078639003e003c1d48033001a1cec561817107b1005e044850d088100360068155001d003600b800d15d9005e006801b160500560c18034801b00cc0078eb10c720ea408e802b0946125c089865d0b6a14bc54d8613001a197c782803f0182034c06e80150072145401b8021005a005a01bc179033100d60bc8014805b006c016402b8c7215a401b80350cfe00aa01cc585019a13aa01bc5690cf600d2015c0370052195a011c3db01b2057a010ca7f16be2e1c4c280791689007e072819e801f003c1d28ab9003e2c8c00780330e76008458c401f801e007c39d8026803f007c019810f00ad007e02f800f00462cc400f8b5f155e00cc4d18039001e1e845c38b95030200ac0b1403980862e32015c0f50c82004639380108047017c007819100be2abc5bf801f16be2e54349800f0066268c53f802b0afa1b3c1d983a500462e3406580390dce19040a78059020a03cc005809500c20d5c0de40618b0a12545bf817b036a01bc28686c716f22f1c576859d1d3e0f9c73d860f029101660198057981a06f201cca7f072609c41d981bb102e1c141678aed06ae04fa015c39304e215f41d9800f074a0dbc399873f10261c6437380f50c820aac393813c8047060407a8c0d15d9007e02f8aaf003e008c59883c30175008e5bf801f14fe0164019800f045e2e1c1a58393172a0eec36782d303760e94138802b171a061c011813503661ccc39c8737065a1dac3e3806b0cd6159c07c8b78805709c4007822f170e0d2c53f839300b22e541dd857d0d9e0b4c0dd83a50d2200ac09a8e19004608440b5896d0f9a1f4440d876d0e8e1b9c14682ab08d100ae53f855b072601640d987330e721cdc196876b0f8e01ac3358eba804706b404f8986803f003c4d18038802304440b4400f82ea003c0088ac3159100464ad800f82ea003c0088ac315ad0046536800f80ae15a40ba8a9f001e0f2c235839f07b62d4c76d8d6d1c6a0a4c561833d075a299c5878ae10c462a7c52b8acd0d260b44367838d04e203dc19688170f062a8c5818767063a15f4064828f046e0bc4373400f82ea003c008816715d900460ba800f00ae017c25a8637013e30347828101020e037c00f8011005604540d781ad06d60dcc3b88973096e03f2007c00f02ea015c54f8a5700c22abc5af83b300ca18dc5ca857d00ee008c59840778d2603dc40b80c680cb003c0308aaf02ea015c4c28065037a2d7c04f8a9f0ad205145c68507091e3c140928103014d01960ba8057153e01840078aaf14ae26145988b5f0ad2019431180698db619fc33d814a80cb09c454f8b7f05a20ecc1c681b70d9e15f434980f700d201da030c15702ea015c54f86f1152e018459d405f8de206da007c175167a003a008c5690139003e02f80570ad205d40078b310786019431b8983000602a40c68109048e0af415c864d0ca20db40088972804715a436d86590cfe19ec0114065801e017c598805700ca05d2053c01901e2007c3d9406587862a7c05d400f8de2017c02b856902ea2cec0db8637161e027c1a8823f14162be4133818d0c26003c119405f80ae22c402f8175153e0184032834515da2abc057857d068a2bb436781b9013e0cf401f8127181a03d405b80f1003e013c0da81ad0a2205ac5bc81e90b9a1d0416f8ad480cb015c02f806100ca05d454f80a715da02be31b85691e0a000c0cb80a985b2051c24840a7854a2bb41a8809f014e00fc6068f05020a03c400f804d036a06b41338511065e2de4732841f1a95029e347869113f62e32032c6f100c306e41c68b95157e06dc161834503ee05cc030879e80bf05d402b8a9f12cd015e0ba806500ae11ac1cf83db16a63b6c6b6829315860cf41d68ad714ae299c587805f166e2cb459c80c900f30b44099405f84e21b3c1c68ae105a20cb43bb81511611015e5368057130a01940ba838d00be01e45c38a7f16be19dc09d81b905a20bb40c78777171a1bac0628b95075a2cc43678271065901e6378817500ca015c4b08b711762045c0608f05161d017e1c68057130a019402f8b87172a2abc53f8b5f0cee04ec1da857d05a21a4c17681330eee01644098b7f0dce18dc057405f80ae01944b0895f03ee1bc45b880971761015e536817500ae017c086894680bf015c032817514ae017c2b68637014e2e1c5988b95155e29fc367857d00f22e340c380a915d9029e3788a97157e2ec459d81f7068a19dc0238ab7176a2c3c167818706a20b1202fc1b714ee1bc45c38b7f14fe19dc6b3813b0e6e1f1c2b38aed0be62de202bc06502ea0a9402b879102fe14841e2818b00be) (q (ReplayFast.packedGroup 6 0x143c3a4404795d2298409d8ace807b00f401c404580a6158c01140438086273437889aa80871ba437b89ac807b015c209841f1a8d003e222800f007100ee2218043007300ec02f8b41007100ee01c803d1d4a0f6c1a780470076011406b40479dbe3a92022c3c10b061dc42cd40398072005a01ecc11004d00ee34f800100fe1a4434a8b6a80230044011c023002f001c01d8007008e0f6c1ac8044800f0144003803d000e005a028c00708e1003e007841f00a100ae348802a80c316a408f402980522d52029c563000d012e374804a8077014c378803a80bf26dc37b8a8c80b716740ca40579caa10646a440398dd200e2028c051083a358a028c41b001f003c2118a548087010c20e82c080870b04209841f1aa100de2b184e2806b00d40288b90804b009453886e914e500965a08042803f00dc10f8025060e034c047808c8023007c1ed8007003e0d6400840558b5e3e2a008c0450dd20042006c089013e0932003c0070019009e003802680a7001c5c9404b800e293a023c007149901160038b0c8087001c537403f800e121201ec00712a900ee0038bb88073001c5d34033800e2e4c01d8033171e142c5154033800e2e4c01c8033156100ee003859b172500e65158007172600ec5c08087007100ee0038c11172500e60038b7b172616046408b89172e0eec2bd81bb07ce101c2028195000e1554278848d0d22245c5c985650b3a2a0432086e70232205c225844d0c5e128424f8139026e19b433a80828067160c0194037843e0e8476081531c3100961d083570136089c111860f05ae009200fc007003d00ce061859880631bc401780310dee2eda018c0070de200bc37b8bb90dee00c4378802f153200cc2c18dfb19022dcc03b8bb280672b040fb80471d2a2eca018c6f1005e1bdc5ac402f800e2d04006402d8afe142c28d40298d222d62009ce2f0026008e00386e91395004e717800708ca004c71780179586001c4bf401393562d0400389a88023001c58740098c020cda003c0110012001c56186ef13010046003840e801302cc003c00700222b0c004801716a6004a00bc00700222b0c09540118022001c00480170dde2b6200bc07b005d004600883db000d004e02280aa8023001c0088013008a2d4c09740138022001c16e8377025e2d4c0118edb075a005c21385750052004c016807900621bbc18140318dde00da00ec80f1f15005e003812f00220ddc16e802903f200b4009ceab03b62ea42ac8a2f033606a42734011801202ac003800900ea11ac00b8eab0a52004c00881f901220002009cecb0026156200bc00900c1004600480ac800f1be42c580550012028c003856d0da2260c227806b0075001e004858b00aa001c019802f0222194c0084007801200e40ff80a30b16015400e86ef000e2a0c00b8b4b0722017c12484ff00d1005e3778a830096038c04b805b16c6122c2938187006203ac1244007801200e405180070722002401c81ff0146162c02a8ae5153e005c7658623009609240608056803b002401c80a30b221bbc01e8b4b003900f6004803903fe028c2c5805517522b9454f80171d961564335862300960924060813507ce159c076846080730114513402186d6220200ec06f03f22a0a004c01d001236e40104009803a002439d805280130074010839f00123aac52d86ef13f1002600e802108d6002401c815d0dde285c37780430862288a01cc01d08d6133c561869f0072000401e803f0dde10c4571403f899e1a7c00086ef02d900e6004802903f200b63778a6a80531bbc552402182560074561812e803b04c437c802d01d2008440187a1001225042b984cf00962d9c05a848d003a0554067401d8f42012c40181ff072601cc064836f04921ce4050876b003a1bbc01c401d86de1cdc3e3866b0cfa1a0424f802907ca263400e8658807302841d286df0dba14b4298862314a600fc1388af105220d5c0b7402d801200b437981fd02c900b601082dd001202d40168064806f2c1c565807315f9008637c80bd004200dc05080990c2a2ef201bc0e90042002405a8573099e00dc124803900d315a424b80cf00e607fc31b806880e7154c0ad40518d221a545b14039801202d401c8064804303a400484cf00a215b431b86db0cd62d9c02580b5091a00cc243802100c901460748009099e2d9c025848d016a014406784a30cd604740328487006501960fc86ef00dd014600480b5009607fc06486ef02462d22025c6ef171500260428571099e162c004846b1dba01cc76c8a3107b60ef4009808b00ca145c51f8f590d3e16447434013809606947a240098df202f400981e1010a2b942b884971752177c1d58157037e2a7c4d18ecb0ab2014434580b9009600241e4808f02c102663778af080271be405e86f900260352042c58b00aa0f6c0958359025d01e60508383024e03d406081e71faa0212035c10b0b1d014e16e806a805f0b7401740098da6002200bc5591d96012c54f8053002d017e283805e80ef0b441a0818e80df2acc0fe8a5880cb02ac032804280d700b4035812b00de010c0fc8073016101be02181fb017901ae017802d026204ac3d08043069201963778a450426288a021c6ef13d100be017873b008501863778abc808702ac021873b005d010e017804516a604aa020c095024100be37c80a30df2) (ReplayFast.packedGroup 5 0x12405a8093012e0244008809d079a049c09280b701820f6c0ce818300c605e4005804d0006023c70c83a500e9000e0938183024a02dc0bc800b002a000c04e809107b60c3c053803301320b743df834717821e3402787730f2a0b34312803e802302ec0518085014202340d580b50126025c048801106a20f4c34f80b8802302140d580a301420234049800f012202d404b80bb00360d2c1e980110bae2a9c05c4011809e004402a80b10071006e05d80a3010a028404681a3035602d400e8097012200e400d804f01560f4c058401b86b6175c553861707a61804068801b015102ee0518085014202340d5809306b20d541a7803b003a00e405e85d7154e02ea05ec03b0cb217f430b86a101771a9c03d40b9806a01ea05ac08500a1016e32a805a813b01440328d4681331a240688038812301440328d42809f02d4048809d0e922a440278098816b02d46ae805f1ac902d603280691d1102ce02f8db280f301e403dc06500f5014e0298e4481631b5c019406b80d6014402f8e78815f38e402f8e3c80a7014c71c406b80d63a2a056ce8d00a639c2041c0ff0105004676b801081573824008406380c60042037c06f0021016602c8010806f00dc00840a98e1e004202dc05b0021029e5a08010814b3ae400840a38a1e0042049c50b0021021628980108103166c008407d802201f47ad808100221584773811b0fa5020600885610b021f4c08d809301020212050cc11002102763ea801081333ffc008407d80fa004203bcb5b0021012e0ca8010802f1e5401f4011802e0044025400f8cba049c01d800f0cde144415940499522012404c402d9df227f432e40098c2e2a9c00440238046265404e89a50e76009a011c023013a2692011c027004600b44dd850f137e1ba474d89bc805b00b4755899e805b00b44de86e9137d00b6011802d002601c403b8962813b1bc44df4099809e049a048c0910131026e04d8e3881330264736409b80ae351204cc0571ab9025e0328d3a812301440328d52811f2ba45758a6102462b3a01cc0391abe015c7374063833a018c3fc407593160c242d78616807300e40328d54807300e403a407380e63592046c7c1058e049a044c08900be01446f4408b9cc2014c72a40899bce014c6f640878c7637b2042cee7057e3c74093408385ca36c203fcae90ce22bba03dc0511aad01e673880571ac101d60288d5e80e7356c22e8d3080df142c018406b80be014c73740598b020162030c061154d00e6215803880d3109401c4065883e00e202fc41d0071015e20c803880a7105c01c4051882600e200fc351003d00de21b8050800f00dc0034051804e))) (q (q (ReplayFast.packedGroup 4 0x234007801d06960d5c353819300f1007601d803d003a1af402a8038803b00ec01e86bd0d62184c01c877f00f1006e0418bf0802300446e180571a7100460328010803336ac02b8d34802f00e403c86d7005500460288d368007000c045400b8122026a004c05300a202ba001c051001100060428093014602d40088003003201241ed801b034e027c125819300020f1c01a4001809239740058e41079a0002005c3db001617ac2fe85ff1cfe38a403686b51c81002e30b8f8b0bba002c4c580168037004404280930032028c0248003013a1ac434f807a8033000c00880a30126021400781a7013e025400c84dd011a3abc78e845f06121a84018845f07b6011c01a80b31b6d006600883db000602d40498085015e022400c869f006a017c73d40038006003c0d381a1009614bc29889d300b2010200cc3cd0013017c72c400380220f6c05a80a3012602140248003034e068404f80090bb2262c2ee800b002e01bc03b80610041005e0688dad1c1e396c00ac2e5159d002e022853280070214051804900220f6c05a8127024a025c048809d016e0f3400181ad001600541218337005e0124048809d079a049c1ed830f0a7600e406882dd014a007c1a380190f1a115c00b401581e6029c04c400b8012175c2ec8039015601fa001c0a3010a) (ReplayFast.packedGroup 3 0x1af40354009810a028c005808d000e06ac1ed8095013e069c00080930d1200b4004800500361a24030800f1cca1af4749400f8d12003c0148e630dee0342007c6ab1be239240078db080130f6c004400f879a0052004c68901120024001806b079a0342006c09f034206ac00080850146024c2d78055064e02240048003015a0f3401a81b1001a0cda005c07d000f028404280a3011a003c0038039014e01543448085014602341ab801c800f19ac0058007003d002e04280a3011a024c007800b00021af4353803d00f2068c0d4832900220064002805d05d634f46a683d3093a2d0c7558ac30325007e04980850146)) (q (ReplayFast.packedGroup 2 0x19c3ad87c1009e001402f806500e6008a002c0a3010a000c01d84dd014e00040098005000e3a2c0438d7b051626640708024800f000c04280690d72357a001c0a703560f6c0218001814e021404980070146002c04681ab07b6027c0008009001a000c030800f1cc61a9c732400f8d7a1ac474940038006) (ReplayFast.packedGroup 1 0xa1004e02040508003010a001402d804f006e024c00080a700e2028c00e80431d562b0c2948055002d00160018001010a028c01d83fb1732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24652 : (runProg 6 (evenMask 217) (s24652,get4 s24652 0) p24652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h35 h60 h64 h80 h88 h99 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s24652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z802 u8 8) u12 12),(R Z4964 u12 12),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R Z7493 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4146,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,Z5146,Z1101,Z1101⟩,⟨Z2041,(R Z6370 u104 104),Z2041,Z2041⟩,⟨Z2990,(R Z7797 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z328,(R Z4512 u127 127),Z328,Z328⟩,⟨Z1353,(R Z5384 u20 20),Z1353,Z1353⟩,⟨(R Z2264 u12 12),(R Z6616 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3320⟩,⟨⟨Z545,(R (R (R Z4798 u8 8) u20 20) u127 127),Z545,Z545⟩,⟨(R u93 Z1496 93),Z5723,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7024,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3986 u8 8) u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z5000 u12 12),Z921,Z921⟩,⟨(R u35 Z1826 35),Z6090,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2731,(R Z7575 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z185,Z4234,Z185,Z185⟩,⟨Z1146,(R Z5198 u20 20),Z1146,Z1146⟩,⟨Z2158,Z6432,Z2158,Z2158⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4553,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,Z5474,Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z6668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨Z600,(R (R Z4848 u8 8) u127 127),Z600,Z600⟩,⟨(R u93 Z1531 93),Z5777,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z7212,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,(R Z5037 u12 12),Z968,Z968⟩,⟨(R (R Z1866 u99 99) u104 104),Z6214,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2787,(R Z7650 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z247,(R Z4296 u20 20),Z247,Z247⟩,⟨(R Z1199 u88 88),(R Z5312 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,(R Z6476 u88 88),Z2182,Z2182⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z485 u12 12),(R (R Z4734 u8 8) u12 12),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u60 Z1417 60),Z5598,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),(R Z6798 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4887 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5958,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R Z7340 u88 88),Z2522,Z2522⟩,Z3691⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4081 u12 12),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1030,(R Z5077 u20 20),Z1030,Z1030⟩,⟨Z1947,(R Z6294 u80 80),Z1947,Z1947⟩,⟨(R u113 Z2927 113),(R Z7706 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z287,Z4384,Z287,Z287⟩,⟨Z1315,(R Z5358 u20 20),Z1315,Z1315⟩,⟨Z2225,Z6528,Z2225,Z2225⟩,(R Z3208 u128 128)⟩,⟨⟨Z507,(R Z4758 u8 8),Z507,Z507⟩,⟨(R Z1464 u124 124),Z5661,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2357 109),(R Z6861 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩,⟨⟨Z724,(R Z4927 u12 12),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6002,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7432 u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4978 u12 12) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z6058,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨Z2628,(R Z7514 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z172,Z4156,Z172,Z172⟩,⟨Z1112,Z5151,Z1112,Z1112⟩,⟨(R (R Z2056 u8 8) u56 56),Z6390,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2995 u124 124),(R Z7803 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z332,Z4520,Z332,Z332⟩,⟨Z1357,(R Z5398 u20 20),Z1357,Z1357⟩,⟨Z2273,Z6632,Z2273,Z2273⟩,Z3326⟩,⟨⟨Z555,(R Z4802 u8 8),Z555,Z555⟩,⟨(R u29 Z1501 29),Z5736,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7070 u80 80) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3994 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R Z5007 u12 12),Z927,Z927⟩,⟨Z1830,Z6146,Z1830,Z1830⟩,⟨(R Z2757 u56 56),Z7595,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z189,(R Z4258 u20 20),Z189,Z189⟩,⟨Z1155,(R Z5257 u127 127),Z1155,Z1155⟩,⟨Z2164,Z6444,Z2164,Z2164⟩,(R u60 Z3054 60)⟩,⟨⟨Z406,Z4572,Z406,Z406⟩,⟨Z1396,(R Z5520 u127 127),Z1396,Z1396⟩,⟨(R u45 Z2305 45),Z6682,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3408⟩,⟨⟨Z607,(R Z4854 u8 8),Z607,Z607⟩,⟨(R u93 Z1535 93),(R Z5788 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z7240 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R Z5045 u12 12),Z983,Z983⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z7664 u88 88) u104 104),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z267,(R (R Z4312 u20 20) u127 127),Z267,Z267⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5322 u20 20),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2186,(R Z6487 u88 88),Z2186,Z2186⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z491,(R (R Z4738 u8 8) u12 12),Z491,Z491⟩,⟨Z1440,(R Z5607 u127 127),Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R Z6831 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3469⟩,⟨⟨Z682,(R (R Z4893 u8 8) u127 127),Z682,Z682⟩,⟨(R Z1604 u127 127),(R Z5970 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z7403 u80 80) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4096 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),(R Z5086 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6312 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2942,(R Z7741 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z294,Z4426,Z294,Z294⟩,⟨Z1323,(R Z5366 u20 20),Z1323,Z1323⟩,⟨(R Z2240 u99 99),Z6546,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z511,(R Z4772 u8 8),Z511,Z511⟩,⟨(R u93 Z1484 93),Z5670,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z6909 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528⟩,⟨⟨Z750,(R (R Z4936 u12 12) u127 127),Z750,Z750⟩,⟨(R Z1733 u33 33),Z6010,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2558 113),(R Z7447 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z4984 u12 12),Z883,Z883⟩,⟨Z1818,(R Z6070 u104 104),Z1818,Z1818⟩,⟨Z2664,(R Z7539 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z176,(R Z4186 u127 127),Z176,Z176⟩,⟨Z1120,Z5158,Z1120,Z1120⟩,⟨(R u109 Z2116 109),Z6410,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3005 60),(R Z7810 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4532,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1362,(R (R Z5417 u20 20) u127 127),Z1362,Z1362⟩,⟨Z2283,Z6648,Z2283,Z2283⟩,Z3339⟩,⟨⟨Z561,(R Z4815 u8 8),Z561,Z561⟩,⟨(R u29 Z1507 29),(R Z5742 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2455 64),(R Z7087 u104 104),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,(R Z5014 u12 12),Z933,Z933⟩,⟨Z1835,(R Z6188 u88 88),Z1835,Z1835⟩,⟨(R u120 Z2764 120),Z7630,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z193,(R Z4272 u20 20),Z193,Z193⟩,⟨Z1186,Z5266,Z1186,Z1186⟩,⟨Z2173,(R Z6456 u88 88),Z2173,Z2173⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R u65 Z440 65),(R Z4620 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6725,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3427⟩,⟨⟨(R Z614 u80 80),(R Z4861 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5846 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z7269 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u12 12) u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,(R (R Z5056 u12 12) u127 127),Z988,Z988⟩,⟨(R u109 Z1906 109),Z6252,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),(R Z7683 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z275,Z4332,Z275,Z275⟩,⟨(R u29 Z1255 29),(R Z5342 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u35 Z2191 35),(R Z6502 u104 104),(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z498,(R (R Z4744 u8 8) u12 12),Z498,Z498⟩,⟨Z1447,Z5615,Z1447,Z1447⟩,⟨(R u45 Z2332 45),Z6842,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3489⟩,⟨⟨Z695,(R Z4906 u12 12),Z695,Z695⟩,⟨(R u64 Z1625 64),(R Z5982 u88 88),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2530 49),(R (R Z7415 u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z5100,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R Z7746 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z298,Z4462,Z298,Z298⟩,⟨Z1342,(R (R Z5372 u20 20) u127 127),Z1342,Z1342⟩,⟨(R u60 Z2245 60),Z6560,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R Z533 u12 12),(R (R Z4783 u8 8) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5701 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),Z6965,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3545⟩,⟨⟨(R Z772 u80 80),(R (R Z4943 u12 12) u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u33 33),Z6018,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2579 49),(R (R Z7465 u80 80) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z905 u20 20),(R Z4991 u12 12),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u35 Z1822 35),Z6082,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2681,(R Z7543 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z180,Z4210,Z180,Z180⟩,⟨(R Z1142 u88 88),(R Z5192 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,⟨Z3041,Z7844,Z3041,Z3041⟩⟩,⟨⟨Z347,Z4546,Z347,Z347⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R Z2292 u124 124),Z6660,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3355⟩,⟨⟨Z593,(R Z4836 u8 8),Z593,Z593⟩,⟨(R u93 Z1527 93),Z5756,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z7180 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4016 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R Z5024 u12 12),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1859,(R Z6202 u104 104),Z1859,Z1859⟩,⟨(R u120 Z2775 120),(R (R Z7644 u88 88) u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4288 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R Z5276 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,(R Z6468 u88 88),Z2177,Z2177⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z477,(R Z4708 u127 127),Z477,Z477⟩,⟨Z1411,Z5567,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z6771 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4867 u8 8) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5868 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z7285,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R Z4070 u12 12),Z88,Z88⟩,⟨Z1023,(R Z5072 u127 127),Z1023,Z1023⟩,⟨Z1936,Z6272,Z1936,Z1936⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7691,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z282,Z4362,Z282,Z282⟩,⟨(R u93 Z1292 93),(R (R Z5351 u20 20) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z6514,Z2212,Z2212⟩,Z3183⟩,⟨⟨Z502,(R (R (R Z4750 u8 8) u12 12) u127 127),Z502,Z502⟩,⟨Z1456,(R Z5652 u127 127),Z1456,Z1456⟩,⟨(R u45 Z2337 45),(R Z6856 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3496⟩,⟨⟨(R Z719 u80 80),(R Z4919 u12 12),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5990,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z7424 u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4120 u12 12) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z5127,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z6343 u80 80),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2965,Z7756,Z2965,Z2965⟩⟩,⟨⟨(R Z321 u8 8),Z4480,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,(R Z5377 u20 20),Z1348,Z1348⟩,⟨Z2253,(R Z6606 u104 104),Z2253,Z2253⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z541,(R (R Z4789 u8 8) u20 20),Z541,Z541⟩,⟨(R u93 Z1492 93),Z5712,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R Z6993 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3566⟩,⟨⟨Z781,(R (R (R Z4951 u12 12) u20 20) u127 127),Z781,Z781⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R Z7477 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z803 u8 8) u12 12),(R (R Z4965 u12 12) u127 127),(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨Z1763,Z6050,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z7498,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4148,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1107,(R Z5147 u127 127),Z1107,Z1107⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6372 u104 104),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2991,(R Z7798 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z329,Z4514,Z329,Z329⟩,⟨Z1354,(R Z5385 u20 20),Z1354,Z1354⟩,⟨Z2269,(R Z6620 u104 104),Z2269,Z2269⟩,Z3321⟩,⟨⟨Z546,(R Z4799 u8 8),Z546,Z546⟩,⟨(R u93 Z1497 93),(R Z5724 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z7028,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3988 u8 8) u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R (R Z5001 u12 12) u127 127),Z923,Z923⟩,⟨(R u35 Z1827 35),Z6092,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2734,(R Z7576 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z186,(R Z4250 u127 127),Z186,Z186⟩,⟨(R Z1147 u88 88),(R Z5203 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,Z6434,Z2159,Z2159⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4556,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z6676,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3375⟩,⟨⟨Z601,(R Z4849 u8 8),Z601,Z601⟩,⟨(R u93 Z1532 93),(R Z5778 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z7219 u104 104),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4046 u8 8) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5040 u12 12),Z970,Z970⟩,⟨(R (R Z1867 u99 99) u104 104),Z6216,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R Z7660 u88 88) u104 104),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z255,(R Z4306 u20 20),Z255,Z255⟩,⟨Z1203,(R Z5314 u20 20),Z1203,Z1203⟩,⟨Z2183,(R Z6482 u88 88),Z2183,Z2183⟩,(R u60 Z3068 60)⟩,⟨⟨Z486,(R (R (R Z4735 u8 8) u12 12) u20 20),Z486,Z486⟩,⟨(R u60 Z1420 60),Z5601,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),(R Z6819 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4888 u8 8) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z5962,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z7354 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4082 u12 12),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R Z5079 u20 20),Z1031,Z1031⟩,⟨Z1950,(R Z6300 u80 80),Z1950,Z1950⟩,⟨(R u113 Z2928 113),(R Z7709 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z288,Z4414,Z288,Z288⟩,⟨Z1316,(R (R Z5362 u20 20) u127 127),Z1316,Z1316⟩,⟨(R Z2237 u99 99),(R Z6538 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3209⟩,⟨⟨Z508,(R Z4759 u8 8),Z508,Z508⟩,⟨(R Z1465 u124 124),(R Z5662 u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2358 109),Z6863,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3505⟩,⟨⟨Z729,(R Z4931 u12 12),Z729,Z729⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6004,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7434 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4979 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z6060,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7523 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z173,Z4170,Z173,Z173⟩,⟨Z1114,Z5152,Z1114,Z1114⟩,⟨Z2083,(R Z6402 u88 88),Z2083,Z2083⟩,⟨(R Z2996 u124 124),(R Z7805 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4526,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,(R (R Z5407 u20 20) u127 127),Z1358,Z1358⟩,⟨Z2275,Z6634,Z2275,Z2275⟩,Z3328⟩,⟨⟨Z557,(R Z4803 u8 8),Z557,Z557⟩,⟨(R u29 Z1502 29),(R Z5737 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z7071 u80 80),Z2435,Z2435⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R Z5010 u12 12),Z930,Z930⟩,⟨Z1831,Z6150,Z1831,Z1831⟩,⟨(R Z2760 u56 56),(R Z7605 u104 104),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z190,(R Z4262 u20 20),Z190,Z190⟩,⟨Z1158,Z5258,Z1158,Z1158⟩,⟨Z2165,(R Z6450 u88 88),Z2165,Z2165⟩,(R u60 Z3056 60)⟩,⟨⟨(R u1 Z408 1),Z4584,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5526,Z1400,Z1400⟩,⟨(R u45 Z2312 45),Z6684,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3413⟩,⟨⟨Z611,(R Z4857 u8 8),Z611,Z611⟩,⟨(R u93 Z1536 93),Z5797,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z7249 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4054 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R (R Z5046 u12 12) u127 127),Z984,Z984⟩,⟨(R u45 Z1879 45),Z6228,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7675 u88 88),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4318,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5326 u20 20) u127 127),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2187,(R Z6488 u88 88),Z2187,Z2187⟩,(R u60 Z3072 60)⟩,⟨⟨Z492,(R (R Z4739 u8 8) u12 12),Z492,Z492⟩,⟨Z1442,Z5608,Z1442,Z1442⟩,⟨Z2329,Z6837,Z2329,Z2329⟩,Z3470⟩,⟨⟨Z684,(R (R Z4897 u8 8) u127 127),Z684,Z684⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z7408 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4098 u12 12),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1038 u88 88),(R (R Z5087 u20 20) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6318 u80 80) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2946,(R Z7742 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z295,Z4432,Z295,Z295⟩,⟨Z1327,(R Z5367 u20 20),Z1327,Z1327⟩,⟨(R Z2241 u99 99),Z6548,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u64 Z3267 64)⟩,⟨⟨Z512,(R Z4773 u8 8),Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z5671 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6944 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩,⟨⟨Z767,(R (R Z4937 u12 12) u20 20),Z767,Z767⟩,⟨(R Z1734 u33 33),Z6012,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2575,(R Z7451 u80 80),Z2575,Z2575⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R Z4986 u12 12),Z900,Z900⟩,⟨(R u35 Z1819 35),Z6074,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u120 Z2667 120),(R Z7540 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z177,(R Z4188 u127 127),Z177,Z177⟩,⟨Z1131,Z5160,Z1131,Z1131⟩,⟨(R u109 Z2122 109),Z6412,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3006 60),(R Z7815 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4534,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1365,Z5434,Z1365,Z1365⟩,⟨Z2286,Z6654,Z2286,Z2286⟩,Z3351⟩,⟨⟨Z562,(R Z4828 u8 8),Z562,Z562⟩,⟨(R u29 Z1508 29),Z5745,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2457,Z7092,Z2457,Z2457⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z5016 u12 12),Z934,Z934⟩,⟨Z1836,Z6190,Z1836,Z1836⟩,⟨(R u120 Z2771 120),(R Z7633 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z194,(R Z4276 u20 20),Z194,Z194⟩,⟨Z1187,(R Z5267 u127 127),Z1187,Z1187⟩,⟨Z2174,(R (R Z6462 u88 88) u104 104),Z2174,Z2174⟩,(R u60 Z3060 60)⟩,⟨⟨Z455,Z4666,Z455,Z455⟩,⟨Z1408,(R Z5541 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩,⟨⟨(R Z616 u80 80),(R Z4862 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5852 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z7270 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z5063,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6256,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7685 u88 88),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z276,Z4334,Z276,Z276⟩,⟨(R u93 Z1281 93),(R Z5343 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u35 Z2197 35),(R Z6504 u104 104),(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z499,(R (R Z4745 u8 8) u12 12),Z499,Z499⟩,⟨Z1450,(R Z5616 u127 127),Z1450,Z1450⟩,⟨(R u45 Z2333 45),Z6843,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩,⟨⟨Z696,(R Z4908 u12 12),Z696,Z696⟩,⟨(R u64 Z1626 64),(R Z5984 u88 88),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2531 49),(R Z7416 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4114 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R Z5101 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),(R Z6330 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2959 60),Z7748,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z299,(R Z4466 u127 127),Z299,Z299⟩,⟨Z1343,(R Z5373 u20 20),Z1343,Z1343⟩,⟨Z2247,Z6562,Z2247,Z2247⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z534 u12 12),(R (R Z4784 u8 8) u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),(R Z5707 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6968,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨(R Z773 u80 80),(R (R Z4946 u12 12) u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1749,Z6020,Z1749,Z1749⟩,⟨(R u49 (R u35 Z2587 35) 49),(R (R Z7466 u80 80) u104 104),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),(R Z4992 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 Z1823 35),Z6084,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2682 49),(R Z7544 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z181,Z4212,Z181,Z181⟩,⟨(R Z1143 u88 88),(R Z5194 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,Z6426,Z2152,Z2152⟩,⟨(R (R Z3046 u124 124) u127 127),Z7846,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z380,Z4548,Z380,Z380⟩,⟨Z1380,(R Z5463 u127 127),Z1380,Z1380⟩,⟨(R Z2293 u124 124),Z6662,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3357⟩,⟨⟨Z594,(R (R Z4837 u8 8) u127 127),Z594,Z594⟩,⟨(R u93 Z1528 93),Z5769,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z7195 u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4021 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R Z5027 u12 12),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1860,(R Z6204 u104 104),Z1860,Z1860⟩,⟨(R u120 Z2776 120),(R Z7645 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4290 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z5280,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,(R Z6470 u88 88),Z2178,Z2178⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨Z478,(R Z4730 u127 127),Z478,Z478⟩,⟨Z1412,(R Z5580 u127 127),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z6783 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4869 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5907 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R Z7299 u80 80) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4074 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1024,(R Z5073 u20 20),Z1024,Z1024⟩,⟨Z1937,Z6274,Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z7694,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z284,(R Z4366 u127 127),Z284,Z284⟩,⟨Z1304,(R Z5353 u20 20),Z1304,Z1304⟩,⟨Z2219,Z6516,Z2219,Z2219⟩,(R Z3205 u128 128)⟩,⟨⟨Z503,(R (R Z4752 u8 8) u20 20),Z503,Z503⟩,⟨(R Z1461 u124 124),Z5653,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2338 45),(R Z6857 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨(R Z720 u80 80),(R (R Z4920 u12 12) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5992,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7427 u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,⟨Z1091,Z5138,Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6344 u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2978,Z7757,Z2978,Z2978⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4492,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1349,(R Z5380 u20 20),Z1349,Z1349⟩,⟨(R u60 Z2254 60),(R Z6608 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3317⟩,⟨⟨Z542,(R (R Z4790 u8 8) u20 20),Z542,Z542⟩,⟨(R u93 Z1493 93),Z5715,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z7010 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3568⟩,⟨⟨Z787,(R Z4956 u12 12),Z787,Z787⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z7481 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4969 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u35 Z1773 35),(R Z6054 u88 88),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2614 113),(R (R Z7504 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4150,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1108,Z5148,Z1108,Z1108⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6378,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R Z2993 u124 124),(R Z7799 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4516,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1355,(R Z5388 u20 20),Z1355,Z1355⟩,⟨Z2270,(R Z6624 u104 104),Z2270,Z2270⟩,Z3323⟩,⟨⟨Z547,(R Z4800 u8 8),Z547,Z547⟩,⟨(R u93 Z1499 93),Z5732,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7029,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3990 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,(R Z5002 u12 12),Z925,Z925⟩,⟨(R u35 Z1828 35),Z6096,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2754,Z7591,Z2754,Z2754⟩⟩,⟨⟨Z187,(R Z4254 u20 20),Z187,Z187⟩,⟨Z1148,(R (R Z5207 u20 20) u127 127),Z1148,Z1148⟩,⟨Z2160,Z6440,Z2160,Z2160⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4568,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5479,Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z6678,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3382⟩,⟨⟨Z605,(R Z4850 u8 8),Z605,Z605⟩,⟨(R u93 Z1533 93),Z5781,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z7224,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4048 u8 8) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R (R Z5041 u12 12) u127 127),Z972,Z972⟩,⟨(R (R Z1869 u99 99) u104 104),Z6220,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7661 u88 88) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z256,(R Z4308 u20 20),Z256,Z256⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5317 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2184,(R Z6484 u88 88),Z2184,Z2184⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z488,(R (R Z4736 u8 8) u12 12),Z488,Z488⟩,⟨(R u60 Z1426 60),Z5603,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4889 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5964,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z7390,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4088 u12 12),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,(R Z5081 u20 20),Z1035,Z1035⟩,⟨Z1957,(R (R Z6302 u80 80) u88 88),Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R Z7710 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z289,(R Z4418 u127 127),Z289,Z289⟩,⟨Z1321,(R Z5363 u20 20),Z1321,Z1321⟩,⟨Z2238,(R Z6540 u104 104),Z2238,Z2238⟩,(R u64 Z3216 64)⟩,⟨⟨Z509,(R (R Z4767 u8 8) u127 127),Z509,Z509⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z6869,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3506⟩,⟨⟨Z747,(R Z4932 u12 12),Z747,Z747⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z7442 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3876,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4981 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6062,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u120 Z2660 120),Z7524,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z174,Z4182,Z174,Z174⟩,⟨Z1116,Z5155,Z1116,Z1116⟩,⟨(R u45 Z2084 45),(R Z6404 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2998 u124 124),(R Z7806 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z334,Z4528,Z334,Z334⟩,⟨Z1359,(R Z5410 u20 20),Z1359,Z1359⟩,⟨Z2277,Z6636,Z2277,Z2277⟩,Z3333⟩,⟨⟨Z559,(R Z4804 u8 8),Z559,Z559⟩,⟨(R u29 Z1505 29),Z5738,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2453,(R Z7072 u80 80),Z2453,Z2453⟩,Z3583⟩⟩,⟨⟨⟨Z35,(R Z3997 u8 8),Z35,Z35⟩,⟨Z931,(R (R Z5011 u12 12) u127 127),Z931,Z931⟩,⟨Z1832,Z6178,Z1832,Z1832⟩,⟨(R u120 Z2762 120),(R Z7607 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z191,(R Z4266 u20 20),Z191,Z191⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z2166,(R Z6452 u88 88),Z2166,Z2166⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z429,(R Z4588 u127 127),Z429,Z429⟩,⟨Z1401,Z5527,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417⟩,⟨⟨(R Z612 u80 80),(R (R Z4858 u8 8) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7254,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z5049 u12 12),Z985,Z985⟩,⟨(R u45 Z1880 45),(R Z6246 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2817 120),(R Z7679 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4328,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5335 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2188,Z6494,Z2188,Z2188⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z496,(R (R Z4740 u8 8) u12 12),Z496,Z496⟩,⟨Z1444,Z5610,Z1444,Z1444⟩,⟨(R u45 Z2330 45),(R Z6840 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3471⟩,⟨⟨Z692,(R (R Z4903 u8 8) u127 127),Z692,Z692⟩,⟨Z1623,Z5978,Z1623,Z1623⟩,⟨(R u49 Z2528 49),(R Z7409 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4100 u12 12),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z1040 u88 88),Z5093,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z6320 u80 80) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2949 60),(R Z7743 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z296,Z4442,Z296,Z296⟩,⟨Z1330,(R Z5368 u20 20),Z1330,Z1330⟩,⟨Z2242,Z6550,Z2242,Z2242⟩,(R u64 Z3268 64)⟩,⟨⟨Z529,(R Z4774 u8 8),Z529,Z529⟩,⟨(R u93 Z1486 93),Z5675,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z6951 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3533⟩,⟨⟨Z768,(R (R Z4940 u12 12) u20 20),Z768,Z768⟩,⟨(R Z1735 u33 33),Z6014,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2576 49),(R (R Z7462 u80 80) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R Z4989 u12 12),Z901,Z901⟩,⟨(R u35 Z1820 35),Z6078,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u120 Z2673 120),(R Z7541 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z178,(R Z4190 u20 20),Z178,Z178⟩,⟨Z1138,(R Z5182 u127 127),Z1138,Z1138⟩,⟨Z2136,(R Z6418 u104 104),Z2136,Z2136⟩,⟨(R u60 Z3009 60),Z7825,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4536,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨(R Z2289 u124 124),Z6656,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3352⟩,⟨⟨Z563,(R Z4829 u8 8),Z563,Z563⟩,⟨(R u29 Z1509 29),(R Z5746 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7116 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R Z5019 u12 12),Z936,Z936⟩,⟨Z1837,Z6194,Z1837,Z1837⟩,⟨(R u120 Z2773 120),(R (R Z7635 u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4280 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z5272,Z1192,Z1192⟩,⟨Z2175,(R (R Z6464 u88 88) u104 104),Z2175,Z2175⟩,(R u60 Z3061 60)⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨Z1409,Z5546,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z6756 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨(R Z617 u80 80),(R Z4863 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5856 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z7280,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5064,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6264 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2867 120),(R Z7689 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨(R u93 Z1286 93),(R Z5345 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u35 Z2198 35),Z6508,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z500,(R (R Z4746 u8 8) u12 12),Z500,Z500⟩,⟨Z1451,Z5641,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6845,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3493⟩,⟨⟨Z714,(R Z4911 u12 12),Z714,Z714⟩,⟨Z1627,Z5986,Z1627,Z1627⟩,⟨(R u49 Z2532 49),(R Z7419 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4116 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z5114 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6341 u80 80),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u60 Z2960 60),Z7750,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1344,(R Z5375 u20 20),Z1344,Z1344⟩,⟨(R u60 Z2248 60),Z6564,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z536 u12 12),(R (R Z4785 u8 8) u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z5710,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z6971 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3550⟩,⟨⟨(R Z774 u80 80),(R (R Z4947 u12 12) u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1753,Z6022,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R Z7470 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3973 u8 8) u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),(R Z4996 u12 12),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 Z1824 35),Z6086,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2708 113),Z7554,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z4216,Z183,Z183⟩,⟨(R Z1144 u88 88),(R Z5195 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨(R (R Z3047 u124 124) u127 127),Z7849,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4550 u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5464,Z1382,Z1382⟩,⟨(R Z2294 u124 124),Z6664,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3359⟩,⟨⟨Z595,(R Z4839 u8 8),Z595,Z595⟩,⟨(R u93 Z1529 93),Z5772,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z7200 u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4024 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R (R Z5028 u12 12) u127 127),Z962,Z962⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨Z2778,(R Z7646 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R Z4292 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R Z5302 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2180,(R Z6472 u88 88),Z2180,Z2180⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R Z481 u12 12),(R Z4732 u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R (R Z6785 u80 80) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4874 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z7305 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4078 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R Z5074 u20 20),Z1025,Z1025⟩,⟨Z1940,Z6284,Z1940,Z1940⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7695,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z285,(R Z4368 u127 127),Z285,Z285⟩,⟨Z1307,(R Z5354 u20 20),Z1307,Z1307⟩,⟨Z2221,Z6520,Z2221,Z2221⟩,(R Z3206 u128 128)⟩,⟨⟨Z504,(R Z4753 u8 8),Z504,Z504⟩,⟨(R Z1462 u124 124),Z5657,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2339 45),(R Z6858 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3500⟩,⟨⟨(R Z721 u80 80),(R (R Z4921 u12 12) u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5998 u104 104),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7430 u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4126 u20 20),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6354 u88 88),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2979,Z7761,Z2979,Z2979⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4494,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1351,(R (R Z5381 u20 20) u127 127),Z1351,Z1351⟩,⟨(R u60 Z2256 60),(R Z6610 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3318⟩,⟨⟨Z543,(R (R Z4793 u8 8) u20 20),Z543,Z543⟩,⟨(R u93 Z1494 93),(R Z5716 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R Z7011 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3569⟩,⟨⟨Z793,(R Z4957 u12 12),Z793,Z793⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨(R u113 Z2602 113),(R Z7484 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4974 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u35 Z1774 35),(R Z6055 u88 88),(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2616 113),(R Z7509 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4152,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1111,Z5150,Z1111,Z1111⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6382,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R Z2994 u124 124),(R Z7801 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z331,Z4518,Z331,Z331⟩,⟨Z1356,(R (R Z5389 u20 20) u127 127),Z1356,Z1356⟩,⟨Z2272,Z6630,Z2272,Z2272⟩,Z3325⟩,⟨⟨Z548,(R Z4801 u8 8),Z548,Z548⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z7050,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3992 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z5006 u12 12),Z926,Z926⟩,⟨Z1829,(R Z6138 u104 104),Z1829,Z1829⟩,⟨(R Z2755 u56 56),Z7594,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z188,(R Z4256 u20 20),Z188,Z188⟩,⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z2162,Z6442,Z2162,Z2162⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4570,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R Z5502 u127 127),Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6680,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3385⟩,⟨⟨Z606,(R Z4853 u8 8),Z606,Z606⟩,⟨(R u93 Z1534 93),(R Z5782 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z7235 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R Z5042 u12 12),Z979,Z979⟩,⟨(R Z1870 u104 104),Z6222,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2811 u39 39) u56 56),(R (R Z7662 u88 88) u104 104),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z265,(R (R Z4310 u20 20) u127 127),Z265,Z265⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5318 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2185,(R Z6486 u88 88),Z2185,Z2185⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z489,(R (R Z4737 u8 8) u12 12),Z489,Z489⟩,⟨(R (R Z1434 u12 12) u20 20),Z5606,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩,⟨⟨Z671,(R Z4892 u8 8),Z671,Z671⟩,⟨(R u93 Z1593 93),Z5966,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z7395,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z4094 u12 12),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z1036 u88 88),(R Z5083 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1969,(R Z6310 u80 80),Z1969,Z1969⟩,⟨(R u113 Z2934 113),Z7725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z293,Z4422,Z293,Z293⟩,⟨Z1322,(R Z5364 u20 20),Z1322,Z1322⟩,⟨(R Z2239 u99 99),Z6544,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3237⟩,⟨⟨Z510,(R (R Z4768 u8 8) u20 20),Z510,Z510⟩,⟨(R u29 Z1483 29),Z5667,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),Z6876,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3527⟩,⟨⟨Z748,(R Z4935 u12 12),Z748,Z748⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R (R Z7445 u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4982 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z6064,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u120 Z2661 120),Z7528,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z175,Z4184,Z175,Z175⟩,⟨Z1119,(R Z5156 u127 127),Z1119,Z1119⟩,⟨(R u109 Z2110 109),Z6408,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R Z7808 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z335 103),Z4530,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1360,(R (R Z5411 u20 20) u127 127),Z1360,Z1360⟩,⟨Z2281,Z6644,Z2281,Z2281⟩,Z3337⟩,⟨⟨Z560,(R Z4808 u8 8),Z560,Z560⟩,⟨(R u29 Z1506 29),Z5741,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2454 64),(R Z7080 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R Z5012 u12 12),Z932,Z932⟩,⟨Z1834,(R Z6186 u88 88),Z1834,Z1834⟩,⟨(R u120 Z2763 120),Z7625,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z192,(R Z4270 u20 20),Z192,Z192⟩,⟨Z1172,Z5263,Z1172,Z1172⟩,⟨Z2171,(R Z6454 u88 88),Z2171,Z2171⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5531 u127 127),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3422⟩,⟨⟨(R Z613 u80 80),(R Z4859 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5810 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7266 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4058 u12 12) u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R (R Z5050 u12 12) u127 127),Z986,Z986⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6248 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7680 u88 88),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4330,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5341 u20 20),Z1254,Z1254⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z497,(R (R Z4741 u8 8) u12 12),Z497,Z497⟩,⟨Z1445,Z5612,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6841,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩,⟨⟨Z694,(R (R Z4905 u12 12) u20 20),Z694,Z694⟩,⟨(R u64 Z1624 64),Z5980,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2529 49),(R (R Z7411 u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4102 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z5097,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6326 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2952,(R Z7745 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z297,Z4450,Z297,Z297⟩,⟨Z1332,(R Z5371 u20 20),Z1332,Z1332⟩,⟨Z2244,Z6552,Z2244,Z2244⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z531,(R Z4779 u8 8),Z531,Z531⟩,⟨(R u93 Z1487 93),Z5693,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z6956,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨(R Z771 u80 80),(R (R Z4942 u12 12) u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1736 u33 33),Z6016,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R (R Z7463 u80 80) u104 104),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),(R (R Z4990 u12 12) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u35 Z1821 35),Z6080,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2678 u124 124),(R Z7542 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z179,(R Z4192 u20 20),Z179,Z179⟩,⟨Z1140,(R Z5186 u127 127),Z1140,Z1140⟩,⟨Z2150,(R Z6420 u104 104),Z2150,Z2150⟩,⟨Z3018,Z7835,Z3018,Z3018⟩⟩,⟨⟨(R u103 Z346 103),Z4545,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z5445,Z1369,Z1369⟩,⟨(R Z2291 u124 124),Z6658,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3353⟩,⟨⟨Z564,(R Z4831 u8 8),Z564,Z564⟩,⟨(R u29 Z1510 29),(R Z5752 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7165,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,(R (R Z5020 u12 12) u127 127),Z953,Z953⟩,⟨Z1858,Z6196,Z1858,Z1858⟩,⟨(R u120 Z2774 120),(R Z7640 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4286 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨Z2176,(R Z6466 u88 88),Z2176,Z2176⟩,(R u60 Z3062 60)⟩,⟨⟨Z466,(R Z4706 u127 127),Z466,Z466⟩,⟨Z1410,Z5554,Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6769,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨Z618,(R Z4866 u8 8),Z618,Z618⟩,⟨(R u29 Z1567 29),(R Z5862 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z7281,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩⟩,⟨⟨⟨Z87,(R Z4066 u12 12),Z87,Z87⟩,⟨Z1019,Z5068,Z1019,Z1019⟩,⟨Z1924,Z6270,Z1924,Z1924⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7690,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨(R u93 Z1287 93),(R Z5347 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u35 Z2209 35),Z6512,(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u64 Z3169 64)⟩,⟨⟨Z501,(R (R Z4749 u8 8) u12 12),Z501,Z501⟩,⟨Z1453,(R Z5646 u127 127),Z1453,Z1453⟩,⟨(R u45 Z2336 45),Z6846,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R Z718 u80 80),(R Z4916 u12 12),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5988,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z7421 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4118 u12 12) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6342 u80 80),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u60 Z2962 60),Z7752,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z314,Z4476,Z314,Z314⟩,⟨Z1347,(R Z5376 u20 20),Z1347,Z1347⟩,⟨(R u60 Z2250 60),(R Z6604 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z539,(R (R Z4788 u8 8) u20 20),Z539,Z539⟩,⟨(R u93 Z1491 93),Z5711,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z6979 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3563⟩,⟨⟨Z780,(R (R Z4950 u12 12) u20 20),Z780,Z780⟩,⟨Z1754,Z6024,Z1754,Z1754⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z7472 u80 80),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3974 u8 8) u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R Z4997 u12 12),Z920,Z920⟩,⟨(R u35 Z1825 35),Z6088,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2714 113),Z7559,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z184,Z4220,Z184,Z184⟩,⟨(R Z1145 u88 88),(R Z5197 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,Z6430,Z2157,Z2157⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4552 u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1383,Z5468,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6666,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨Z599,(R Z4840 u8 8),Z599,Z599⟩,⟨(R u93 Z1530 93),(R Z5773 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z7207 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R Z5036 u12 12),Z967,Z967⟩,⟨(R (R Z1865 u99 99) u104 104),Z6212,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2785,(R Z7649 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z244,(R Z4294 u20 20),Z244,Z244⟩,⟨(R Z1198 u88 88),(R Z5306 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2181,(R Z6474 u88 88),Z2181,Z2181⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z483 u12 12),(R (R Z4733 u8 8) u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1414,(R Z5597 u127 127),Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z6791 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4875 u8 8) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z7312 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4080 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z5076 u20 20),Z1029,Z1029⟩,⟨Z1943,Z6288,Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z7705 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z286,Z4378,Z286,Z286⟩,⟨Z1310,(R Z5357 u20 20),Z1310,Z1310⟩,⟨Z2222,Z6524,Z2222,Z2222⟩,(R Z3207 u128 128)⟩,⟨⟨Z506,(R Z4754 u8 8),Z506,Z506⟩,⟨(R Z1463 u124 124),Z5658,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2356 109),(R Z6860 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩,⟨⟨Z722,(R Z4925 u12 12),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6000 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7431 u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4128 u20 20),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1096,Z5143,Z1096,Z1096⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6362,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2989,Z7764,Z2989,Z2989⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4506,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1352,(R Z5383 u20 20),Z1352,Z1352⟩,⟨(R u60 Z2259 60),(R Z6612 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3319⟩,⟨⟨Z544,(R (R Z4794 u8 8) u20 20),Z544,Z544⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R Z7013 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3570⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R Z4961 u12 12),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨Z1761,(R Z6042 u80 80),Z1761,Z1761⟩,⟨(R u113 Z2603 113),(R Z7486 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24652 ok24652)
