import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 1135023665269669972) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 7379481342685233922078) (lf 17114325167) (lf 17114325167)) (node (lf 132506789159081) (lf 140754334187576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9740205152083120300036) (lf 3285391) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3154468903) (lf 6715425569931664982032) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 8265006130714777223212) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 74772159954952) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957263) (lf 12080930868) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 100067101294636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123159866687700) (lf 954868682172563520) (lf 123159866687700) (lf 123159866687700)) (node (lf 9372058511608756486326) (lf 1153049057888632852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164980977407000588) (lf 819747502097350696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (node (lf 13060808272824844976162) (lf 738675560569667598) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3162371) (lf 9076861025044543668262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1144046257687216240) (lf 7046766629) (lf 7046766629)) (node (lf 11953940565910847266820) (lf 774711502937882664) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13429734148749317144620) (lf 127553751547984) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 9371900831738748370960) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1080958476622889004) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 8707529812508821061644) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 1008922872817385556) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 6789149506826970382372) (lf 1040507) (lf 1040507))) (node (node (lf 15101075601) (lf 1144008874291871788) (lf 15101075601) (lf 15101075601)) (node (lf 1564851) (lf 1134993975837704220) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 140754333892628) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 118753162035268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 109960827043856) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286921) (lf 810740299956912168) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 878288798419763216) (lf 11610988677) (lf 11610988677)) (node (lf 4362444841) (lf 16107044892) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 8707836057283482812428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116560313360530) (lf 107214061027356) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1144052852273938552) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 972867685371641892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 963877534721294388) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 1008901980485435420) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 137999715794980) (lf 16443547813) (lf 16443547813)) (node (lf 3326231) (lf 1098997064119550032) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 711647914015047696) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 8855446054063609479208) (lf 15906611341) (lf 15906611341)) (node (lf 17114718443) (lf 9002677715489687502856) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938927759) (lf 1134996725959720976) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101206) (lf 1008905280631341108) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69826975260727) (lf 1153012773601722382) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488007) (lf 756694358199435294) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1153049058962374692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1080987063388209180) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 137999850012710) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1153056760107286632) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 117658683899990) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 9298113863140357341214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992019110232232) (lf 138003205521476) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449468967) (lf 9297969740255699828752) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8855337969871575646252) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 140746615717896) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 13422362659) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 117659287601196) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 9371954901322555981888) (lf 778333) (lf 778333)) (node (lf 66528440295513) (lf 6125057705276382412822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302559) (lf 1134999476013858856) (lf 1302559) (lf 1302559)) (node (lf 101717040857256) (lf 138553498501216) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876163) (lf 137998239301646) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 972878680488017976) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 139648916504696) (lf 3825541129) (lf 3825541129)) (node (lf 179227241021446) (lf 6715398561528040243240) (lf 179227241021446) (lf 179227241021446)) (node (lf 139104127639725) (lf 138005219033168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9372080975723843518480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 8264961095818015064110) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 738667309266403340) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1597560) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 9372081013107238862932) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 123158188507280) (lf 900827139535339566) (lf 123158188507280) (lf 123158188507280)) (node (lf 1466539) (lf 810740295393411100) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 137998776172566) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 134148203872324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 131951059927056) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 7896026211044618059816) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 140754334613612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 25840603766799) (lf 783715955024183312) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834157) (lf 92369580261406) (lf 7583834157) (lf 7583834157)) (node (lf 7986733143) (lf 7822284277342989189172) (lf 7986733143) (lf 7986733143)) (node (lf 1135041812513849524) (lf 6051207674188580175886) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 109964249595932) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 131953610063926) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054815) (lf 1130485978969063432) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 1044925280483409956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 107214464286772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 100063611633692) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 1044925281758674980) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 1099008059235991632) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 7084306408210998558736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15839494284) (lf 1134999473396580392) (lf 15839494284) (lf 15839494284)) (node (lf 140203773452463) (lf 6789140484234552836104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480971) (lf 1597468) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882133) (lf 8265006136212335362102) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310421719) (lf 9076861011850404134926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003734659206) (lf 954870333990141982) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 13422755912) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457315920) (lf 1130534357481406472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 1153056755543883812) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811084653856798556166) (lf 963880277192015907) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341879) (lf 1144052852273938460) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642281) (lf 1130533259983028262) (lf 66528037642281) (lf 66528037642281)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1144031966183538774) (lf 3825541159) (lf 3825541159)) (node (lf 141300197728441) (lf 1008893186003435550) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 138004682096708) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 3277175) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049810471) (lf 9297978747454954586128) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 8855392013067104190508) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 140746615816200) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 14228414548) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 9298113886230101524552) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 7969732112650693017622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516147) (lf 139654083887216) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 140754333843470) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1098979471933440056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 9663905808) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5436416069) (lf 8264925063722461151272) (lf 5436416069) (lf 5436416069)) (node (lf 16980517101) (lf 1130531064315183192) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485265) (lf 11677319196) (lf 3154485265) (lf 3154485265)) (node (lf 134704738771093) (lf 8265006131814288850990) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329300565) (lf 8707601870102859120652) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190509573) (lf 17046986878) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 1144031961552978006) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 1153012775078117412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 1135002774548742190) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 1008898681950502940) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 1130538756467507222) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 1071975465952673860) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 819734300642738192) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 7896107275837910876200) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194347) (lf 140754334679156) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 864780748316999696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583637521) (lf 100066161770526) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748119) (lf 9298059832039456702516) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 738668409583337486) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371463) (lf 123158389325852) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 1130494775062216712) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 1107975676206120996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063557) (lf 900819991971561526) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 1135017065582231580) (lf 16980123837) (lf 16980123837)) (node (lf 909415) (lf 1130537657895387172) (lf 909415) (lf 909415)) (node (lf 3440927) (lf 1108019656671526992) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7084324422609508073488) (lf 130303739076749) (lf 130303739076749)) (node (lf 1949918) (lf 7379481350381815316524) (lf 1949918) (lf 1949918)) (node (lf 1974385) (lf 6789149491433807593480) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 11275624488) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 117659019165736) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 9371846809433940754486) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310323383) (lf 738671708118220820) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851398) (lf 107212987891742) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305049) (lf 1130538755527983112) (lf 15101305049) (lf 15101305049)) (node (lf 141304224686273) (lf 91264834371622) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 96218610196615) (lf 109964249989192) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 108807751488355205487591464) (lf 101165472186424) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1135030262339436640) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 7084324435803647606824) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 17181139012) (lf 1941613) (lf 1941613))) (node (node (lf 900812294115631238) (lf 3506553) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403384971431) (lf 9298059812248247402512) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 8855446056262632734764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 9076861008551869251592) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 105564793733166) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 9372026963314640552008) (lf 1827027) (lf 1827027)) (node (lf 13872496543863466033208) (lf 1107967979624726550) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140077751713934) (lf 1080958479508570156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 756691601501437980) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 137998641954836) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 9076861034940148318264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 95667175669776) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973352521) (lf 6715425583125804515368) (lf 5973352521) (lf 5973352521)) (node (lf 139104127590573) (lf 140754334449752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 9663963152) (lf 11610988683) (lf 11610988683)) (node (lf 7583686697) (lf 13422362652) (lf 7583686697) (lf 7583686697)) (node (lf 9003002018649834406036) (lf 9371846805035894243374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 1062926485121695756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 92369915805724) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 12080578612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 1135030259722158176) (lf 1810645) (lf 1810645)) (node (lf 141304224719069) (lf 8560118002699601379364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 1008900880973791260) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 1130504672546062372) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 140753863868484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 6420178585559972954128) (lf 15772000427) (lf 15772000427)) (node (lf 15570903176) (lf 9298059825442386935848) (lf 15570903176) (lf 15570903176)) (node (lf 132507192058031) (lf 7969624018563054534664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387275) (lf 1008913528579162128) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124835160998084624) (lf 117658348077086) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1108007568621101266) (lf 954862085102796852) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 8781388847497343172622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 138549404860444) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038111) (lf 137997836648456) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106334) (lf 9076770951952484466724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 1080963977066709046) (lf 125906229436549) (lf 125906229436549)) (node (lf 1135012671898681516) (lf 1144030862041055260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16040927463) (lf 1130504672680280102) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 9076861052532334362712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 7084333429808762830864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15973728398) (lf 7822239236948668891180) (lf 15973728398) (lf 15973728398)) (node (lf 62129856913489) (lf 1153012773199069192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 11677319203) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 138549740404776) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509781) (lf 1008906380142968886) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365750) (lf 828743700665794580) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1269907) (lf 1269907)) (node (lf 66524816023593) (lf 139652204838996) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 137998105083916) (lf 843877) (lf 843877)) (node (lf 1157564759124345024) (lf 1098969576328790054) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 127004935774343) (lf 963886881576763476) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 128108608430249) (lf 1130531062167699512) (lf 128108608430249) (lf 128108608430249)) (lf 3326259))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 8264952079822667284510) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461640) (lf 10402529348) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92918464454791) (lf 3309935) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154468879) (lf 7379508356586416799760) (lf 3154468879) (lf 3154468879)) (node (lf 1513271052884049936) (lf 9298023798844391161900) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7584161873) (lf 972852292208853000) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140957193) (lf 12214255651) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 105564659515436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311374647496) (lf 8265105220901695832128) (lf 119311374647496) (lf 119311374647496)) (node (lf 66528440393833) (lf 9003074038853966594068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020038606868) (lf 900812295390167080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719529) (lf 139652339056726) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 1130493675953225742) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1153052357631524902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1144046259834699888) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459221260487139332) (lf 9297933724652820332584) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16175177963) (lf 138004279394384) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 1080943083460100112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 6715425586424339398702) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 6051207673089068548108) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967398977690) (lf 9298167936022699835476) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 2072827) (lf 747687702660694052) (lf 2072827) (lf 2072827))) (node (node (lf 12886196368) (lf 1144021519279570988) (lf 12886196368) (lf 12886196368)) (node (lf 1564843) (lf 1144001175226662940) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 1130493676490096662) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 127550328799300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 116557896908816) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028745) (lf 9297969753449839362088) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574827) (lf 140754334580840) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 774698310208405636) (lf 878294295977984016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020234769) (lf 983068) (lf 3020234769) (lf 3020234769)) (node (lf 7986683991) (lf 7379517383576880857140) (lf 7986683991) (lf 7986683991)) (node (lf 134705544077493) (lf 1153040261258608652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 100066497314844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523620447) (lf 1130481580922486792) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 1044925280483311652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078370853) (lf 1008905283517022260) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 1144009971319816220) (lf 4094074909) (lf 4094074909)) (node (lf 1099008067021611172) (lf 1130522264732368932) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375389) (lf 1108004263508508752) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 9297870661063897497616) (lf 3020201997) (lf 3020201997)) (node (lf 1933532) (lf 1008898683561574440) (lf 1933532) (lf 1933532)) (node (lf 140203773485231) (lf 6124994647185017716744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671497359) (lf 1135014318145765392) (lf 10671497359) (lf 10671497359)) (node (lf 12148170899) (lf 139648580960286) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 9298167918430513791028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162455) (lf 140747018371086) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 1044920334828765192) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304359002353) (lf 9076861023945032040484) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 123153356161052) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 1130522264866586662) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9076870070726705397868) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 117660831383638) (lf 2751782949) (lf 2751782949)) (node (lf 12953575609) (lf 8265105202209998159902) (lf 12953575609) (lf 12953575609)) (node (lf 1080992018976014504) (lf 127553751547972) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110510650499205) (lf 3277173) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243471) (lf 9371756716550672252944) (lf 4228243471) (lf 4228243471)) (node (lf 12470512451469814947858) (lf 9298059827641410191404) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 141303419363561) (lf 972852292208951304) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956877) (lf 13423108168) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 7896161336625625464904) (lf 761939) (lf 761939)) (node (lf 66528440295481) (lf 6789140491931134230550) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551816850382935736334) (lf 1144006675268616232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565532897448) (lf 139653010145376) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 137998239399950) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1044936275599687736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 139651063988344) (lf 7046897705) (lf 7046897705)) (node (lf 1468229559387750406) (lf 7084333443002902364200) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 15906726061) (lf 17181139024) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 10603446300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 819750797746552878) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 738667310071709708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465171) (lf 16912769148) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 1008923972329013334) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 8781397866791225835556) (lf 2072701) (lf 2072701))) (node (node (lf 123158188507280) (lf 1080959579020197934) (lf 123158188507280) (lf 123158188507280)) (node (lf 1466523) (lf 864783491727163420) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 1130522263792844822) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 17180524612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9664659472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 8264961092519480180776) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361578709332567834670) (lf 1130538762373087342) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 25840603750411) (lf 878297594512916496) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583670289) (lf 94568603549726) (lf 7583670289) (lf 7583670289)) (node (lf 7986667543) (lf 7822320306140008218676) (lf 7986667543) (lf 7986667543)) (node (lf 1103514964915290292) (lf 6125057700878335901710) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 116559171977244) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 12214796342) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523603999) (lf 738675560167014408) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 1062939679261327396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 1135006073083625524) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 1135007169977434140) (lf 8389107741) (lf 8389107741)) (node (lf 860263) (lf 1130531060825522212) (lf 860263) (lf 860263)) (node (lf 3522845) (lf 1108015258624950352) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 7379454313390888255504) (lf 130303739125925) (lf 130303739125925)) (node (lf 15839494284) (lf 1144006672785539112) (lf 15839494284) (lf 15839494284)) (node (lf 16040911023) (lf 738665111048454152) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 10940039198) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 105564391079976) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421687) (lf 1153052356020912142) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191810515078) (lf 963877533244899358) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 138551887888456) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401323098192) (lf 1098963530357309448) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358904001) (lf 828753596270444582) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 6641584558137745408030) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205487820872) (lf 1130534359494672422) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 1080987066810892384) (lf 2751782921) (lf 2751782921)) (node (lf 17248559293) (lf 9298167906335885885470) (lf 17248559293) (lf 17248559293)) (node (lf 15906726059) (lf 134150821412932) (lf 15906726059) (lf 15906726059))) (node (node (lf 900799099506311300) (lf 3309943) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049777679) (lf 7379562399781945344016) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 9371900847131911159852) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541480) (lf 8560262102494514708488) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 963880279473832008) (lf 1810643) (lf 1810643)) (node (lf 66528305946681) (lf 8560027923010472411158) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10671546511) (lf 864785697394393132) (lf 10671546511) (lf 10671546511)) (node (lf 417835) (lf 16912449656) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 1130493676355878932) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 140749837041720) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 86871082516496) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286981) (lf 783718702192640040) (lf 5973286981) (lf 5973286981)) (node (lf 139104396091565) (lf 1130533263338471512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 12080021532) (lf 7583686701) (lf 7583686701)) (node (lf 134705007206549) (lf 7822320302841473335342) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 9076536751577721241612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 117659824472116) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 1080987063925211232) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050138345532) (lf 828752495953510436) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 92367030124572) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 140754333909014) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 140751984590916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 954842291477118992) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 8265042157312772997160) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192090799) (lf 140754334695542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448981879765196810) (lf 900827137522073616) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7583834129) (lf 105563719991326) (lf 7583834129) (lf 7583834129)) (node (lf 122610110881943) (lf 9371846808334429126708) (lf 122610110881943) (lf 122610110881943)) (node (lf 69827109511283) (lf 7969732108252646506510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 47832447049751) (lf 131954482479132) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321375) (lf 828747552714588168) (lf 15101321375) (lf 15101321375)) (node (lf 141304358953199) (lf 140748494864420) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229469349) (lf 900827140072210486) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 1008922871206674460) (lf 12685058221) (lf 12685058221)) (node (lf 974951) (lf 1130538757407031332) (lf 974951) (lf 974951)) (node (lf 3490079) (lf 140753863868496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293831) (lf 3228009) (lf 22541129293831) (lf 22541129293831)) (node (lf 846771849111306380) (lf 7379472327789397770256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1818766) (lf 7379508371979579588652) (lf 1818766) (lf 1818766)) (node (lf 62129856946281) (lf 747672310303211528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745353871) (lf 13087604776) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 123156577386536) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 8265105215404137693238) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310192311) (lf 8560027921910960783380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1134996726899245086) (lf 237595) (lf 237595)) (node (lf 35737953542185) (lf 131955623329876) (lf 35737953542185) (lf 35737953542185)) (node (lf 17248821469) (lf 140747891343368) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 972868784883269670) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338443943) (lf 1135017070347386952) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 756691606870229022) (lf 12953575599) (lf 12953575599)) (node (lf 108807751488355205353373736) (lf 138001057873976) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459221260487163973) (lf 7379472340983537303592) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 68726792478765) (lf 17181925444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812294115631236) (lf 3187075) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 131403384971407) (lf 8855391997673941401616) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 1008900882584829996) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 6051171644292049518604) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 109962840309806) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 1144024264971583560) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 1153040261929697302) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953313425) (lf 94568939716652) (lf 12953313425) (lf 12953313425)) (node (lf 1548459) (lf 963857187447488540) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1153051259327840312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 98965710602256) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047094345) (lf 7084360464600666636328) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 1130533264412213352) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461201) (lf 14227767324) (lf 4362461201) (lf 4362461201)) (node (lf 1098997070630109332) (lf 8855446057362144362542) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 134706483601589) (lf 140746884153356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 94568939094044) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 1144037459111116896) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719037) (lf 9076626836764408348708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 1135001672419213340) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 90170355908644) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 1044953867785797712) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 6641539514444890226704) (lf 11745452171) (lf 11745452171)) (node (lf 127557845983368) (lf 9371846801737359360040) (lf 127557845983368) (lf 127557845983368)) (node (lf 17114734831) (lf 1152998479547695112) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 123155906297886) (lf 1466419) (lf 1466419)) (node (lf 999917878962176150) (lf 9298113875234985246772) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827109511223) (lf 9002749776382260445198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488019) (lf 138551552344092) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 12885884992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2089183) (lf 85221278613512) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106302) (lf 1153040262869221412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6641602578041397330052) (lf 100066497855542) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 117655797940252) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 91269867536422) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1153055659521900632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 7379481334988652527632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 8264961094718503436332) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 828737103596027912) (lf 7584211049) (lf 7584211049))) (node (node (lf 44531361898509) (lf 11678277678) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 139649252048936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441764553) (lf 9371954895824997842998) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280234678) (lf 9002839851673342902292) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269899) (lf 774711505823563816) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 123159664394326) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 876645) (lf 1130531059214909452) (lf 876645) (lf 876645)) (node (lf 1157564759124213952) (lf 140748629082150) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 100617059360903) (lf 1080980471888609364) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388489) (lf 1130534360702631992) (lf 132506789388489) (lf 132506789388489)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 1144030866671910996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 8855337962174994251806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1080992019110461608) (lf 16844980292) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449468971) (lf 7822230214356251344912) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078722576) (lf 7822320301741961707564) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 1044909887320522760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 12215148598) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 109962706092076) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 963875881427320896) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393817) (lf 9076861015148939018260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10478164998020038606860) (lf 1008913530189774888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925349) (lf 1130494775464869902) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 101160439021624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 138549404860536) (lf 57728185999397) (lf 57728185999397)) (node (lf 179227241136200) (lf 9371720700947792756776) (lf 179227241136200) (lf 179227241136200)) (node (lf 132507057873069) (lf 138004682096720) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1134986279257047056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 7379508373079091216430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 6125057699778824273932) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 983075) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 11677925422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 747687703466000420) (lf 2089211) (lf 2089211))) (node (node (lf 15033680016) (lf 819750800632234030) (lf 15033680016) (lf 15033680016)) (node (lf 1564827) (lf 774711497837576220) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 1130494776001740822) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 129749620490308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 117657408552976) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852101) (lf 9371756729744811786280) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574767) (lf 1108015261108060268) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 774708755769425936) (lf 1171471) (lf 1171471)) (node (lf 7583670313) (lf 16912449564) (lf 7583670313) (lf 7583670313)) (node (lf 5973401623) (lf 8264961099116549947444) (lf 5973401623) (lf 5973401623)) (node (lf 1135041812513980628) (lf 9076861010750892507148) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 107215269134364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 698139315229851656) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 1107975676206022692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107765) (lf 1080962874132037660) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 1044925280483049499) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 140751984590928) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 9371657637358869921808) (lf 7315234853) (lf 7315234853)) (node (lf 1802380) (lf 9298167911833444024360) (lf 1802380) (lf 1802380)) (node (lf 16040943791) (lf 7969669054559328321544) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 1144003925214478352) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 95668786282536) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 9371954894725486215220) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 972855590743834638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 1130531058946473992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 9076897052742051069988) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 1144046255204073500) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 9076897092324469669996) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522875) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 31338833174565) (lf 1135024764781297750) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559295) (lf 9371909846634584522782) (lf 17248559295) (lf 17248559295)) (node (lf 1925227) (lf 138004279394372) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111941) (lf 3342709) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 7379517363785671557136) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 9371846803936382615596) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 1044909887320621064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573477) (lf 131952938975276) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 8855392028460266979400) (lf 778323) (lf 778323)) (node (lf 66528440164409) (lf 738672806824542230) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10551960965571011592206) (lf 783720904101576748) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565532881064) (lf 16107110512) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062950674377605176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 1144052854756982908) (lf 7046766601) (lf 7046766601)) (node (lf 179227241136134) (lf 7379481348182792060968) (lf 179227241136134) (lf 179227241136134)) (node (lf 16175177957) (lf 17181925456) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957888523) (lf 3359103) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485289) (lf 11274616860) (lf 3154485289) (lf 3154485289)) (node (lf 134705007239381) (lf 9297978763947629002798) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867061) (lf 7969732107153134878732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190509587) (lf 16913031292) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 9371954913417183887446) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 9002758795676143108132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15033958544) (lf 95668451344430) (lf 15033958544) (lf 15033958544)) (node (lf 2056371) (lf 900812289282998300) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 1130531059885998102) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1044953867785797700) (lf 3244301) (lf 3244301)))) (node (node (node (lf 738671712145571973) (lf 3211609) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1044936279962468488) (lf 138548129792016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 9298023796645367906344) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666995246) (lf 140754334629998) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 81604190059559036492267526) (lf 810737552788455440) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362412049) (lf 95668115193886) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 8855337974269622157364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 6789140487533087719438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830836371475) (lf 116561319460892) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101321431) (lf 1130493675550572552) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 1071946878650286116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 1144013272338382900) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 954868679756480540) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1130533259848810532) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 140753326932048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 7822176171160722800656) (lf 130303739125901) (lf 130303739125901)) (node (lf 15839494284) (lf 9372080988917983051816) (lf 15839494284) (lf 15839494284)) (node (lf 17114718383) (lf 8560027915313891016712) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 109962437656616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 900819989085880374) (lf 66526963769431) (lf 66526963769431)) (node (lf 135805995245751) (lf 6125057704176870785044) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851410) (lf 1080953531370700830) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558569) (lf 139651399532616) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101321433) (lf 1130537656016338952) (lf 15101321433) (lf 15101321433)) (node (lf 141304358772929) (lf 8560118003799113007142) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 1130538757541249062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 1080987068958376032) (lf 7046766631) (lf 7046766631)) (node (lf 17248559289) (lf 9371954882630858309662) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 138005084799044) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 91277957943849737030778894) (lf 8855337954478412857360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 8855401020266358947884) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 1153040260990173192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 98967723868206) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056413) (lf 9298122893429356281928) (lf 2056413) (lf 2056413)) (node (lf 66527500640313) (lf 1153011674626949142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966579351) (lf 963864889196724268) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558540946620442) (lf 17046683768) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990891) (lf 1130504671472320532) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 8781695115361749106744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028805) (lf 9297942731852075089960) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 1130537661385048152) (lf 16175177901) (lf 16175177901))) (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461225) (lf 12214255644) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269854716114) (lf 8855337970971087274030) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 112434528969722038816768052) (lf 1153011673955860492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981046450943836164) (lf 89620801110044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843421) (lf 9298240000213807661152) (lf 1843421) (lf 1843421)) (node (lf 114852565098911132447113276) (lf 828752496758816804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 352291) (lf 1144009973803499566) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 1134999473395925020) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549)) (node (lf 3326223) (lf 140753058463812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 79172890492944) (lf 11745468587) (lf 11745468587)) (node (lf 15571026121) (lf 8855337967672552390696) (lf 15571026121) (lf 15571026121)) (node (lf 140203907735783) (lf 5239505895649074839560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448981879765196806) (lf 963859940119330832) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11216124825265393434640) (lf 109961766567966) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804250415255) (lf 8265096207105371308084) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440377431) (lf 8560027918612425900046) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10256632915856606773254) (lf 10939727900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 117660629778496) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827031) (lf 1130504670667014152) (lf 1827031) (lf 1827031)) (node (lf 141304358953183) (lf 8560262117887677497380) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413499013) (lf 963870386754863158) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 1080980466318344220) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 140748495478820) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 140753998102608) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 6641611572038928285712) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1949838) (lf 7822230229749414133804) (lf 1949838) (lf 1949838)) (node (lf 62129856946257) (lf 7969741112153366380552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6420178585566483398790) (lf 11544059948) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 131952670539816) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769417) (lf 8855401025763917086774) (lf 66526963769417) (lf 66526963769417)) (node (lf 135805189939383) (lf 9076536755975767752724) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 1135014319085289502) (lf 253979) (lf 253979)) (node (lf 66524816023605) (lf 14228062292) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821465) (lf 140754333794312) (lf 17248821465) (lf 17248821465)) (node (lf 141303419248833) (lf 140748628983846) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 100616656707719) (lf 1144024267454660680) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 9297915704756752678942) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404873) (lf 138001057972280) (lf 132506789404873) (lf 132506789404873)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 131954482544752) (lf 3825541157) (lf 3825541157)) (node (lf 1459212463588810756) (lf 7822194198753371848744) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 68727060930605) (lf 118757658394704) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 954842293893496848) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 9298167914032467279916) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 639588118269378572) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 116559910174766) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 9372081006510169096264) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 9076861016248450646038) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100797073) (lf 1135001675037114412) (lf 15100797073) (lf 15100797073)) (node (lf 1548443) (lf 1008893184392282140) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 1130537656821645332) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 1153055657374416952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 100065222246416) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416009) (lf 7379508369780556333096) (lf 5436416009) (lf 5436416009)) (node (lf 16980484269) (lf 1130534363923857512) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731940485) (lf 13087408144) (lf 9731940485) (lf 9731940485)) (node (lf 7583834159) (lf 14362001436) (lf 7583834159) (lf 7583834159)) (node (lf 1098999269653364884) (lf 1008901982096457774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 972854491232206860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 98966046916740) (lf 107213926793244) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 9372081019704308629600) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 1153022670682914852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400995) (lf 954870335466537012) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 1144008871808172060) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 137999715696676) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 1062968266563715152) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 15772016811) (lf 6715326490739862650896) (lf 15772016811) (lf 15772016811)) (node (lf 127557845983368) (lf 8265096200508301541416) (lf 127557845983368) (lf 127557845983368)) (node (lf 140203907735727) (lf 639585919246123016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387271) (lf 1080971122617221136) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 131951999451166) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 8265105214304626065460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440148023) (lf 9076536752677232869390) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532435) (lf 139648916504604) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826975) (lf 137997836746760) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113757855906) (lf 107214598504502) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 1135024762163740700) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 137999849914406) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 1153056759033544792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3309933) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763625100) (lf 783705508053106704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750363153) (lf 9297978762848117375020) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211025) (lf 7969822176946659196936) (lf 7584211025) (lf 7584211025))) (node (node (lf 1140973577) (lf 13087653934) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 9371846814931498893376) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 9002983966861419020308) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33537050976269) (lf 783718705078321192) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289750364200) (lf 131955757547606) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942181) (lf 1130533258238197772) (lf 942181) (lf 942181)) (node (lf 1157564758318907584) (lf 1153040263003439142) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 127005875364007) (lf 116559172272212) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 8264916051025648255006) (lf 17114325175) (lf 17114325175)) (node (lf 132506789388457) (lf 1130537659237564472) (lf 132506789388457) (lf 132506789388457)) (lf 3424565))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8265096195010743402526) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 118757658394692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261111943) (lf 3457393) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154436111) (lf 810727105817378832) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 7896107278036934131756) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1098953083654275080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957257) (lf 12886237248) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 116559775957036) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866671304) (lf 1008911877701107776) (lf 123159866671304) (lf 123159866671304)) (node (lf 66528440393785) (lf 1153055654958497812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663780156267462668) (lf 92369916461096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897460) (lf 15033368672) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 85221681168398) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 972878680487919672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 138551552344184) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167279622) (lf 6641611585233067819048) (lf 179226167279622) (lf 179226167279622)) (node (lf 16980484331) (lf 138005084799056) (lf 16980484331) (lf 16980484331))) (node (node (lf 765696608578928779) (lf 3473789) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1071952929991475342) (lf 1143993478646005776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771155) (lf 7896026214343152943150) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 6789140486433576091660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1335416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 9372026969911710318676) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 7969741127546529169444) (lf 2056435) (lf 2056435))) (node (node (lf 15033958558) (lf 864786796906020910) (lf 15033958558) (lf 15033958558)) (node (lf 2056383) (lf 783718697226534940) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 1130504671606538262) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 130849266335812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 123154966773776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 7379517376979811090472) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324271) (lf 1130538762238869612) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 17043571204107) (lf 878296495001272336) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362444817) (lf 17046683676) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254295) (lf 819754096281436212) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 116560313360516) (lf 109955994902556) (lf 116560313360516) (lf 116560313360516)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 698140414741495816) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 972867685371740196) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 98966986227764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 864791188308672540) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 1044925283906158628) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 140753058463824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 6346436645261274316816) (lf 7315234829) (lf 7315234829)) (node (lf 1933452) (lf 9371954888128416448552) (lf 1933452) (lf 1933452)) (node (lf 17114718439) (lf 6125057697579801018376) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 1335324) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 98967321215016) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 1080962874669400116) (lf 53332287348821) (lf 53332287348821)) (node (lf 113038991888536552793096246) (lf 140747018469390) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145159) (lf 900827138461597726) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 131954818023496) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348688) (lf 1071941932593037320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 1153055656032239652) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 30239724216359) (lf 1135014321366990912) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 139646433427484) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642313) (lf 1130531060959739942) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 1153056760375722092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1144031964036055126) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 8855446048566051340318) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 138004547862596) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 819734305072136208) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 8265096202707324796972) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990184) (lf 1098953083654373384) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731940489) (lf 14227767331) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573461) (lf 11543707692) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608356753915930) (lf 954873080219074632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077785) (lf 738672807629848598) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 138554572243056) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 1130531059349127182) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1071957873766563896) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1144052856904466556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 7822203205952626606120) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 1044953871208480856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 11543085084) (lf 4362461229) (lf 4362461229)) (node (lf 121510599237781) (lf 9371765740242601426990) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528305913909) (lf 8560027917512914272268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465157) (lf 17046683683) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 9372026971011221946454) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347516) (lf 9076545771971115532324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 107214061633582) (lf 1335331) (lf 1335331)) (node (lf 1400987) (lf 963862685005709340) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1130534358420930582) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 1062968266563715140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3293529) (lf 1105927) (lf 1105927)) (node (lf 1044936279962452104) (lf 139647641436176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 9371810772940340330536) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735787) (lf 140753864188020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961376916589078724614) (lf 819744752043212816) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7583834153) (lf 98966650126366) (lf 7583834153) (lf 7583834153)) (node (lf 135804250415315) (lf 900818889574252596) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041811574325428) (lf 738668408778031118) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 30238650327047) (lf 117658683621404) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 139650191573046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 747682759421771784) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 1098968476817162276) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 1135012667535654940) (lf 12953559213) (lf 12953559213)) (node (lf 7986864231) (lf 1130534359360454692) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 1099009158747635792) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 8264898028930557345808) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 7084333445201925619756) (lf 16040845455) (lf 16040845455)) (node (lf 9372026984762366017710) (lf 1153011673687425032) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 11274616867) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 9298059833138968330294) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 6789140490831622602772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 1080971123556745246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 117661971955796) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821471) (lf 1107970729612066824) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 9076626837863919976486) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059377319) (lf 109962102505544) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341855) (lf 7084306415907579953182) (lf 8523341855) (lf 8523341855)) (node (lf 108807751456828358694338600) (lf 140754334040102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 123158389522528) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 1144001175227400222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1126030764565946538) (lf 138005219033156) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 900799098364952592) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 9371909854331165917228) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 1153049057083326472) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 100067235512366) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 9298239987019668127816) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 972859988790345750) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819095695) (lf 1008913530458210348) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 139654889193596) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 85222083821588) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 9003074058645175894072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899512329) (lf 9371729708147047514152) (lf 4899512329) (lf 4899512329)) (node (lf 16980484325) (lf 1130538760896692312) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 3154452497) (lf 12885426204) (lf 3154452497) (lf 3154452497)) (node (lf 990910679573217428) (lf 9298059828740921819182) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664576213) (lf 8707691942095406694412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 107212987154460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 9372026976508780085344) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 7969822192339821985828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 1144021519413788718) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 1144006672784883740) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 1108015258624950340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 11611234443) (lf 1143993478645252112) (lf 11611234443) (lf 11611234443)) (node (lf 14497161352) (lf 900812292504485928) (lf 14497161352) (lf 14497161352)) (node (lf 16175194343) (lf 630578719991365640) (lf 16175194343) (lf 16175194343))) (node (node (lf 87420906365067) (lf 963877532305375248) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161132335120) (lf 116558836432926) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 135804116164759) (lf 8855392017465150701620) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440377399) (lf 8707601871202370748430) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10256777031044682629126) (lf 13087211548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 85221278515208) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 9002983975657512042532) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 963877534855512118) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 1135023662652096540) (lf 16980091053) (lf 16980091053)) (node (lf 843815) (lf 140754334023716) (lf 843815) (lf 843815)) (node (lf 3195173) (lf 1153049062452035672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 6715398548333900709904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728398) (lf 8264952087519248678956) (lf 15973728398) (lf 15973728398)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 11275272232) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900403601495457864) (lf 9371909859828724056118) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1144050111280365782) (lf 9002758786880050085908) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1302683) (lf 1144003926154002462) (lf 1302683) (lf 1302683)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564942040) (lf 1130493675819008012) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124345056) (lf 972868784883367974) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 9371702681051725103134) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 1130522266074546232) (lf 132506789404841) (lf 132506789404841)) (lf 3277107)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 1135039060579942512) (lf 2751766537) (lf 2751766537)) (node (lf 1459221259681832964) (lf 8264916056523206393896) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68726792429613) (lf 138003205521488) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 9298113855443775946768) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 9371954890327439704108) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 1152999579327774732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 9371909876321398472788) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1153056754604359702) (lf 1024123) (lf 1024123))) (node (node (lf 15101075615) (lf 1135014320024813612) (lf 15101075615) (lf 15101075615)) (node (lf 2056381) (lf 86869471903772) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 140747891441684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1153056756886061112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 105562780467216) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047159881) (lf 7822230227550390878248) (lf 7047159881) (lf 7047159881)) (node (lf 9298240007368016167084) (lf 1130537662458789992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611021453) (lf 107212047613968) (lf 11611021453) (lf 11611021453)) (node (lf 7583686673) (lf 15033171996) (lf 7583686673) (lf 7583686673)) (node (lf 1098999269854716052) (lf 9298167915131978907694) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664461493) (lf 140746884251660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 116558232961156) (lf 95668450738204) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1144046255204139120) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 90165322743844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1466531) (lf 963869287243235380) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 819750793317302300) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 90170356006948) (lf 15906676901) (lf 15906676901)) (node (lf 3277079) (lf 1071975465952673872) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 7379409277394614468624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 181426532737034) (lf 8265105207707556298792) (lf 181426532737034) (lf 181426532737034)) (node (lf 16175194287) (lf 1152999579059339272) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 89619862323216) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 10604183582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108004270019068054) (lf 8855446060660679245876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975260759) (lf 1153011674090078222) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782145171) (lf 139651063988252) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 139650862661696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 972862740790706184) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 9076843009546522525732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 1144031961552699420) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 91269867634726) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 9076861061328427384936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300038) (lf 3244399) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 7822284272944942678060) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 8560117987306438590472) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361898505) (lf 12080021539) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493385) (lf 7896161332227578953792) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050110474928310) (lf 9003056024455457079316) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10478020865789331144716) (lf 810740295393411107) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 14362280022) (lf 106115288719541) (lf 106115288719541)) (node (lf 843811) (lf 140754333827084) (lf 843811) (lf 843811)) (node (lf 1157563658807279808) (lf 1153049059096592422) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6715398561535624495238) (lf 116561319755860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 1130538758749208632) (lf 128108474212521) (lf 128108474212521)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p35081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c28c4c8550fcd461e88c881ca30b15d47a95183886a17b433886731e9a3d4c8bf87e12303227440f841ea2ff06cc0f5915b03d20cb47a8827f22fb177c3a9910922f71654337517989a613442915177a2e217ba8bac5ef22e710a48b8d0cf10dd45be1a48f50a2db0a240f4516b8c7e165436251698b62127421051678f4e459640788330851458e17b813689c31d4c7a944df89be14642705161893e10828afc061086a132c8aa915902b14576019807ca2b70cdc89b41578856055c8acd133105d455e2628b62a2ab174c265842aa2a7065488e5151a252015c8a7c875229b01f48a5c8550f490d86033809686bf0d7c1d08360a29316e4303514780b2027c00650c58362431289bc1b3226d45160b7816d0026038c049514383660a1c0f480cd22831f8c89fc88f0f6544f6009800f02d144ee007816aa27306cc10b81e921e201f289bc5cd00be07aa89ac1b3022a0cbc0f581590fca44ce44087bea2630914897c45301350cae0e8813b064f0cac1cc8326a25b05d4390854307de1d347f6818ea0bb155426c4171880241720b6c171003605b2895c1b90092076a367c11b02791b2636785870d9144a62e585eea24f0d5c1a48248a24b028406151238d361b1a890c2cb1595447e1fc8358a23b046c0b5511b901e21da88cc89b222f20a42145115814203d2889c7250e461dea37dc6fb0b1e1bfa888c1bb040f178c103510f87e64192886c8b7101b0e5440d880c9007225c401510b8dba1b645a751098bbe1d4c37c51078df21bdc1ab84daa20b123c3535103860e04f2880c1bd04ae00aa87fc42921b601fa86ec05721b943f619881eaa1f7175c21450f980c610aa445c881111543de17083b4a1eb06ec2f0859ea1e707ac878c8190f3d43be2a78472a1db08e42f0806904052a268768a890d562a12876c6ad0d5e2a7a875c07b0faf1f5c874c89d0f41439e2f690e583d2438e40c886ea1c3226c3f850dfa19e20da86ec42900f6436e414889b0f3d37f612a82a29b3b37f41798d9c987f1aac61f50d9914a210e44b8842a1af19b407a847291431764302472d8a621cb43c9c8a10f26435642c85648e5b14c439650d3877a102244ac8a50e321e563ca8894a1a31f54867c89b1051433628b8464a1970cc462341c78362071a397c71f0e5d432603380928e5b1c7c39650c7948a28f40a98a328d3b1c9c34e50578b4e111c20f47d9a0ae1f6234ec69d0a45431617985a900760722861c5a7089617ba402c37d0fbe226c40250c184aa029407a50bf8d821d0285ec11b027d42ee2af84030ebd42e629c8464a16f1c942ab86f30eb91ade35e86b70b3d42d639086d90e9142ce42f8861102d1d0e39283f70aa21db43ae85df07a214dc3a18611028d42c62a887250eda42be1fb875ea15b133442487d0894305cc2b284a1030542ae29e8742a1531ca42ad86610ebe0e8c30b41478e461d043a1869b0b7a167a0a0c1410026051a853c1b9008a170418c823f03c1026e04d800f0131429603380988f0f00343c38784a147159c3a790a1915a215a84fc4010ec142760dd83450476081284dc67b0b8e17c284cc5a9038d425e1fe875aa12b1774102509385d20ed2848c53908d1423e170835aa11b064c07a802102d5422e40f8420a113046c0b747618e4a1d82403c881100d421e2468522a10b14e42915083a0fa21c2840c855104941fe0c98169004203d283ec89d0fad1f7634d86fc8f231e443ee507b82f6029a82ad0550841336617b8cd8a0db073401547cda0da1f3283cc64105511e763e6879d10ae159a83bc725040e17842f18760a0eb178c10250738376081a838c11b02d141be07982a8a0db22bc42b506b8b2a1b1a834c66d20cf03cc832c2550551418e29c84b6a0c3067c555505fa08e159a82ec7250ab619b43af505b8c6a119a82cc82120af223c3d647b98f7204da82ac1371046414e44087b890f7223c43d50518d361b12827c53508c941363918742a097227440f50498f8a21623f6c8a30fd9411e7f9885890931e544245045904a21543ed50438a7a11aa820c3cf204140fe27b881f113a213281ec7fd112e1f1a3adc7250eb540ee40f889d10e129ee16982bd14f540e635683c50e6140de308863ea06b1ff444b88a4a067095415250318bb6180a817c2550c76073c13a460b8b061be2255c4ab0a45182630485830c150b6e13983b503820b6c17e502d8f3222a2815c0a90c324082814c5df0df1221e09d84be8f2f1e5c443500b878e402a813c8ad113d40967f9901d87864072811c1bd037e0ed2810c25504f1400e8018a95058e322280fc72307ae18f43a24ffd8e3e3ff280ec71f0a621ab4398501ba002102280cc8130f8b228c3e2501783960f4c139501590261fee45187faa0271064291501189d21224252500f8182075413d500d82521aa425c500b8a621874399500985c2401a5e8c3bf077a2f42803c25507a60ed2802c1730a62060a801c2c905a629ca800cff310253ffe1ba8b2e9ffb14c43984ffb8b72180a432c7d51033226c3ef479b8f3620623c1c78310ca16027fcc40107e61de23f7c8af0fdd3fde08d802a9feb123425c4ff3914622827f8c8111fdf22bc3e64fed916a1f4e43087d2915b22bc4564feb815209e27f4c3d304e91f2645688af10211e663cc87c88ad705cc29583bd030515a62b585090ad1) (ReplayFast.packedGroup 6 0x1ecc2eb81b300c20434768878d013e0a1c066814b03d904667a38f0f098a01847a480731cd609141b28f2503761774102832d068e3d4426f915515e22dfc41782310e0a22043f58f4f0f7e22240ac87ff023204541808ef106362cca1a1c5d703660cb41a481ed1ea21fa48c8919c8017091404c824500163c94304909d1e1e025c0208eab021a3b441438b1b23420d0c15182ab04aa1a1c58282671e9546868e4913ca13b09140058f25021e3aac04b802d00863bc408a810d1da21e362eb80630366027c14391470f1e1e343c2880f10aa227441987e70f6210ac0f681530199002e30481bb0bba4274102860722923c3c19683470b4216dc7a780611ea23d2c34c85d309964554415882f113a220443387bf02b2002c8d08f52a32b40fc8ce47f5a3e210aa236d1b901020cb48f38f5085af175c03187e10fd22274407881f106610ac2608503236200e479f40a79e6a029c2d082d708da114c7a38f3f0b5a3d2c3fa8f2511e6084457b5143885240fe0688a97a27e20b2479c70d1ea63d443468a968feb17748e2446d9e6a181c2ee914285af168479a823d1e4a0b5c2fc860108a6023c7a38f3f117a22ec52585ad0b621c347a58f4f1ea63d4439b869b0b3e18443098f4d051228e47fc82a485af4654787823d1e4a47fc3fa40a79e6a47ec2368f0f207e0b5c2298f471e7e029c79288f31d5546268c481ec952f176c30248f384222bdc47988f10e261c347a98f4f1ea216e434d85db152e18142cf88250ce21a3430688551e9621f41338620814f114c7a38dbf03761774102820306ae3d4438684c31496022c5bf892902be00ac06c825b014d0b5e16b91439e4a084457642d785ae3aaa81fceab1e6a082411e8f2500c61fd42fc8453011e3d1c79f8a4b0e261c347a78f510d362a5c412881d10aa226c3f38829234d2a5e01c841e8feb3aac52082090fea2a4e0868ed08feb175c03181b3050e027c0f491430fc21fa40c4889d101e1e14419842b098244740b58ef1022600d4006446d9e6a0524030919508da3c942eb832f0fea114c7a384c5151b10ac41888550fce08448dc47f59e6a1fd404a8a6b152e2a34021837706f22a0c54982e1079a0c823facf251e6a04347688211050e311c61687ada23e0fe41d482a288db465403091fb1d563cd40dd85dd040a080c79f832d05ae114c7a384c50f763bc4021846d01211ce6867842a88db3cfc196806108a63d1c26287bb1de217740dd81491e6a3d1c7558f3f00720fe4086846d16fe24a426f86ed0e7216e47a7849d207e45a239cc6050b3e097432982a888db1c4c3868f4f1ea23d4c2dc869b0e721814346846c85af3cfc01c85dd0376080c13f86090c0e19c42db8f4b083e20944108855111e1fd43d6826705aa02cc16b809f06f23b440868a96a32b018479a8209047a3c940d985d7065e07ac3f4880f106610ac26084c51e8e114c8ca51d1903e227403191d0a3f747ec10492038082043c04851fba3f6480c87e50e1a1c21f7a901cf250bae018c0d98f3523fe114c0478f4714961c343898f511ea63d3c34d9201237207a4196828922123d32900c5d700c645928ffc10f148147f6020810f012546a68d48f4ca3f708f487ec10f14691eee01e849f022a10840ac881d11361eea039cf4900e643f28fcc32f03d5476e25891db1e7d47de1c281a2910713541a4816c80e701cc10480570452084c16880fd1e6a3c9476881bb0bba220c10251dda33a47c4040407380e6015c2bc91ad233102060d98080a3a7183c3104073a3ba01cc8e951d7822a0562039c5dd03764774104820500e608a416880fd1e6a3b44441c3471ea217740dd820904060a7c7a685cf04fe475c8f68f4b1062183c44151f58b22164c01551f3866e45548dc91f1a31220c28f7c32d234646e28f6c5d3085147ae0c9816ca3d3155429151e789aa05ba8d1d1a30fd147962eb832d069246e478787e9098a203c419842aa32f465c87d51e389463d3a8f0d1ad00f9477e2e88428a3bb015c79f803300fa46043d051b5a322109a87ecf4921fa46d48ee91d2a2cb45943f451dda36a08242d085dd0c0a3cfc2d691c11e95476e2d88f4e86a7015c8ce434d869a0d4c1da51b580ae15e487f50fd9e9243f48da51d9913a219c2c051d78b6e08248e251d583760812441c64d10aa220a87ec2291e6a082487e91d384263c928e8c82b21f5473e02b91a500f143f602b81bb0bba42741028f0f065a0d1c7a89155099620a4417889b11021e7c3df8079000a05622eac1b300aa02062ea90fc80ff01fc0008080a39b0d1c10251cb806610828e4c19b0715471e260832d02dd47168e08604a113135484451c38d361cdc36251c18d1a3d4a8dfc7c50f9d46f612e83b4a1d343a440f473989661ce436251bba36214028d0c5810d1646828dcc1b30bae07aa8dac057235a01ec3d0889d103e46d28dbc5dd213946d620f8f3ea36713847a651b18936108479f51af8982109a8d6c0331e7d43ce0d9832f21e601fa8d5c1931da146a63458f52a34f06cc2eb81eb08560cb426086fca34b1e9c8d1c80f106643ea8d0c60f1e99467e02390bca33b174c261842aa33715d42824805865e1c4417b8805226d46668b3807ca32f20a444d879f00f946568c28504a3271f747a75191901e20ca8c7c00f00364636258831b0285462e37d86fd0bbe)) (q (ReplayFast.packedGroup 6 0x1bdc1aa87690aa21d7c086865d211902ae086809280171e340668e6b1e4a3cd410885d700c600142178f491e1e0cbc04c87e1113a1edc055800b1de201cc07b884c801716e47a78f3f060e00f400540ab8f1a3c940318f3504223c3c04c87e9101e20cc2eb80ab151b3d442d6c4cb085902ae3c68f2500c63cd41088f0f01321f7c44d87f1019a39ac002842f1e92176c30180ab1da20a1c2d6889381f204d22d6c671000a10bc7a491c105aa3d2c1338135a3fa3aaa055cf3f1e1e3cd43c680cd1cd600142178f491e4a018c10880990fbe226c3f885db0c0604340398ef10fca22043df832f022a05540c485d7226a130433887e1113a1edc3c281b30b5a00f40088041001a3aac281849b01ea04d413f80ad01560b522d6cf490bb61e3479280631e6a084478780990fc222743db87850bae06cc7789135007a0454260800d013a2a342d68892951b3c3c08a8f351b8236fc24d813705ee3d3c34d84ad0dfa1bdc1fe8359037e0b9c01588f38ab6404a404c0050f5b10cc79f478d9e92177479a8005085e0334735823d0c0e45242db8f4f012e010c0208ef1064e0c1c17b909116610b5e45788090729033606680048233001473580cd886e3cfa005c11522c500160058f49019a00140348f2500ca3b44143804f00ce3c3c2eb81b3048a04647a384c5085620ac418889d10aa207c3db87e703da0cb41c482ef1e7e0b5c778831b1e9e12742d8841a85af045424f803d026d04660348f2500ca3b44143804f00ce3c3c2eb81b3048a114c89880f7021e3aac08c8ef1231e3d3c3c682d703da0cb41c584151ea51e362d88f3e8233045401a878c800b3d24005800500d63b4408c8f251cd6013c8d691a511e51e967a6860f1e95001608c8f0f1e4a175c73580cd009e003c00d87a51e8e131400287ac90a3153c2bb47ad9cd6084c22b8aec800b10ac414889b0f3e082403e807f000a00bc07b81571de206248fb813c8f4b3c3c08c8f251cd6013c3d28f51042647ca3d2c04f1cd6046479291ad0bae1e94215882911361e7c109807c8f4b013c0668e6b02323c9478787ad04261e923ffc69b0ded1e9626085db235a01f43d087a70f4a3cfc44e880f10aa207c41987e7234e46e434d832d02a63d3c1c58ac90b62067c8dd47ada35a08248cb43078b72478c79f41199cd603348d6806d1da201bc787823b0bba013c00e80fd1b8236fc03c87a7101e20cc8aa91df1ea23d341a38389071608041e683f305320ed418382e51de21bf4260802f10a1033608c80691e4a175c79a80671e1e013c3d68f47098a03323d6c06900ca019c2298f251e6a3c3c1978ed116820a1c3d68b1a823304640278f350ffe39aa053c4c5014d0466735806d1da203f473591ad1cd604647a3806f1e1e1314027885190a201e208ccf35009e046403787ff9e4a46b410b9196823346b479a804f1e1e0464792806d1da23c3c027800f00361ffc07e91ad00f21e8444e881f027e476c8d847ff80da3b448d6804f0ffe23ce07e807891273d3c17b84a3026d1ffe2ee804f0f421e9c44e880f103e20cc8aa8f511e7e214426087ff09361084444c579085121468da87a6909f00bc8cb47ff9de216b47a787c18b62128c21045ad8b721a6c36586c50dfa0b841ea8320814f085c0534119842e01f48788098814f175c3fa8099865e46e2039c0430125002e00580f700e639ac7a48099048a024405391b70b59029e0398e6b1e92002c04c80f71e7e44c408c409981ee3cd40538f0f0ffe0264048845300863d1c79f8ef10f8216b62d68f248fff3cd40538f0f01ee082411e8f250366018c2eb85ad0126114c2ff85f90c021ffc427842b106221543f391b903d20cb414391ab20e1213e2608f2500c6046c8f7816e8fff3c9410485d700c606cc07b87ff085620c442a87e7237207a4196827f050e41fc76847ff9e8e3cd479283431ea2130442787ff12522e34493869b0b3e0afc37e86f7164a0d5412e86630549213e1a18f5100c61c4c7a7869b23de1bf22d6c5d700c606cc07b80110026010475580f91da2064c07a816921f609fc19691891061029e07b8061109e026404885ad08a6010c7a38f3f1de21314053484f80c203dc104823d1e4a175c19791b90fc21fa444e880f103e20cc21584c1098a3d1c22985030126126c016841d1e7d1ffe7a38f3f1de2127c79a8f4f064e12ec66c47c183761774102832d06ae3d442e984c30f771c343e045ad865a0cbc3ff40a7814e1eec2d085ad11e63d2a426c1b3021e04347558ed1013e0a1c02d81ed228203423ffcf250376425225fc043012112ee25d8513097d1fae04f91948f83127c01e84f7109a213c44e8855103e224c210857d0dcd0d0e03191dc8463018c8d18080819b0cbc54640a7822a127c0ac84f70f82203c428400b9e9201cc73580a7048a002c2298f471e7e033408c80910026010c778849f148608c45228301891a418a118c4c1098645bc0b741199e8e3d240398e6b048a3c3c03084c50232175c215882b113a207c048802d00863bc424f841c819b3d240398e6b014e002c79f84531e8e09140878eab007203348db8f250bae018c0d9810d1da2027c14383430716066c0b4816d02261304006842b23221e3a066cf4900e639ac053800b1e7e043c755803908a63d1c7878061098a04642eb842b106220b442a888f0fce) (q (ReplayFast.packedGroup 6 0x13862ab909e813b02747a380050b963bc421f8f350e2a138479282191171201600285cb222d13860028f350e2a10fc77885cb100a3c3c26284e1085520167788f35100a3d4425c8069000a1c5421f85cb02ae082445ccf3f109700f4861903b232120160028715087e130c27bd19d09c320a444d884b09ee127c79f409d813a055600280c7886a3cfa04ecf35000a172c04e8f0f1e7e169c0638f25043205547a884d522e644a42f6916522c6177c270478590f200120aac2190e16020487185ee818f3bc425c809d1e1e3cfc0338f35018e055c0aa8f5082af06ec1ab907482ab3bc479a8f3f018e001479a870b04562bda063c0050b4e172c10480c71ea21c2c8ba40c7841200142f284d5224e178c8c2409d9e6a3bc425c81551e4a01a404e80c682ab001410c8156818f3bc408a8f35000a08ac0ab8f251e7e169c01e87851ea206ec2f18205065a001411591a711021efc0ac84c102aa080c47784b9100a3b4445c880f0f1e00348a380c721fa3aaa45cc005106621dc8ef88b92251201600285cb053e3d3433d91730bd9081e8b885ec82af00142e591f3223620147a887e10fd23d3c44e880f103e21dc79f85a7007a460c2108f4b09363d247a9409d84123bc408a8f35000a172c25c85e5049202747688207011e3cfc01e87851ea243c42f19185098213f40ab9193831206928c2c03d000a169c2e590950bde21c444e881f0842128c8c950f19de2045400285cb065a07dc0f791a711021efc0ac8155098243c406380c9085223e43c3882aa1e33cd451c828d149622e68788f4c840f3bc408a80050b9612e448491fd1d5600d48a391850f1e203c4198505098210aa04ec0050bca09240dd82091de2045479a85cb0972043479f85a7007a02743c28f510bc6081c14f8f4d0cf617b4438886f113a226c40f8829084210ac25184c123251e16199915e813b00142d382090b960cb40f791a711021efc0aa818901ea0274214882b1062227442a878510ea00342f688f9057e22e28d3c0050b9620bc21451a583760d1c2f18200a3471574238484d837621328d0d1b30df521064518840a32b19cc2f651918b4e45828c7c69d0a46048c24c5189a2f61bda8b7c00522db169c20f5163800a4254878832d06ae3d3479285c7226b06cc0f5511b836617348fc50f1800a1c447a78f530d3643863a986f6a1471d1c37d509d80de06ec1ab8206a12b001438891929e9316f48e14e6b90660014549c5cb08512a36075802a91271314215488d836645b243fc0050e223d3c7a984b10aea140243ec5a70b8e19ec2f648798b9645ca426c5e3239912e67358057000a110c2e584b90851209681d91288f6b1e9c88d85ec8f5b446c3d347a58cda427a270c67b1e9912e60028443045a20a444d879f23c112a633f85ec885b12a429142938a7212e2066c5432145002e2778b74800b002c0278f49019a39ac033806900ca3c3c7928ed10366175c00285d90bb63d347a8829309960cdc3d64005819a39ac2708f49000a091479f84331e8e44c407b842f0c0e16dc7a586090016019476880691e4a019c787804f23520a1c2eb81b30f4a21fc442888f101e20b43f187b5085a07b40a980d489c3002c0668e6b00d23c942eb80671e1e013c7a48f35042202643f4880f106613842ed8a8c89c3138479f4697880e068a270c00b019a39ac0348f2500ce3c3c79a85d7009e084404c87e9101e20cc546800b009e033473580671e1e01a4792821101321fa440788851066019476882870bae3d2434b85b71e961e947a684e10b0e336437b47a58c1e19dc326469780160334735804f00ce3c3c0348f25042202643f4880f110a1f8444e886700ca3b4414385d70366007400f8005085e3d2430188250d2e1a6c7a785b10b023d4c345868d0f492096338859f0c1a19348d447b3913a21e23d6c7b303d904660c4816a8017001400581190f5a3d1a3d7c89b0f5d0c1e447887e823300142178f4902320914898846d012e3bc401680411d560c1c2e285dd0bb2176c7928f4d1ea20a244128f0f01ee4684196884c904b06cc0308115066e07b43f0889d0f0a451c5494307800a10bc7a486090ce2181c2d085b71e96099c183882510aa21f4310860f235120260c481a28f1b438416a400b80161e323d9c7e9101e20cc216478d90123d1a236c043012d04d632687e9101e2212005c78d1e4a175c03181b31e6a00142178f4904220334735800b026a16242c5846d1da20a1c44981e90fc21f8c44e888f103e1ecc1838ef10236010c015809d01a10c1e79f85a1060e00f4211446d9e9204d42db8f4b1e7e162c2c4878d019a39ac0058f251e6a0844002842f111a046c021807308da00ac07b81090fc20274755889d0072099c3d580b2911b3d2409a85b91e9e1684005878d1e4a3cd41088063000a10bc778830705ee42547a880810d321c1c3f486b5101e223284ac4d50a06141429984bd09220d560c9816a826b1e340668e6b1e4a3cd410885d700c606cc002842f06aa3b4414381e90fc6223c3d9889301a2027c09a4355819a39ac002842f06aa0434039446d80c611b21aac78d019a39ac0058f251e6a08440318005085e3d246e083551ea202043f4880f1066043404980130326175c031816b19b3130421643558bb6135430185030a0a14cc1aa869b0f6f1a8425e43558dfa) (ReplayFast.packedGroup 6 0x46e21a9c44106a521de393910490cf018c87d484d8e4642aa40fc2252189201639290ae824f05e409346a78e4e1a9a12fc1bd04bd1d6639287588ebb1c943ae475f8e4a1d7a101c1bb040508060dd820083c706e40f141e1837207820eec1b903b9077e0dc81de83ff06ec0ff46178e52185a3a0c7230e811cfe391873e8e7b1c8c39e42ed837e0bb224cc4190931076e0dc81da833305dc0cc47458e461d123f4c3cb1ff9055e03781568f4b156c3d2478580de46da370c3fd216d138639290ba863714f480f40c780ba018c765409d87520e8c1ad4005813a018c7928785018e0824002822b1ea63cd41a286e0818f0014063842f0b960c6c2608425013a20ac44e881f000245b479f431b813a017476884b90f0a019c18d810d03262014048431b818e02740318f2500ba3b4425c878500ce023c0c9908d03de05b2063c09d00c63c9402e8ed109721e1403380c706363cd411c8345214a025c071913c818f1fa4260800509c2031c425c5cb22ee1092414c48d09b11fa604e805d1da212e43c280670fd2429404b80e3100b004c0b547e98f0a02740318f250972019c02e8ed1228a07bc08684b90f0a027402e8ed100ce42323efc31d0d9d12ce25990bc8f731ebc40e40d781ae00aa187c44b109509f618783b484ef09dc1cd827c8f0b3c3c030809c8e1f027c0684673827a15ee01080c289ef0854492431b800a1c5427b8f4684330fe48044205847201a40dd90ed0bc20a6414e820482ab0bbc0a1409d897200140aa809d1e8e10fc38a87090e1e3cd47a88f4f1ea607ac34d8f250af608548f2409d800a031c04e41eb80d208e4426409d813a13840aa831b1e4a07ac79a82191e1e3d4c402889b10de00142e58215124a17b47a6867110ce45fa325c80f0fd1190e3a986fa843312e4021800500ce046c8c68f4f0e063d441a4908883d7138400285cb0e221c2c10c8f4f1ea23d4c258869b1e923d2c0f58f0f22361fa4407883310ee10ac2f684c10ce639ac7a641eb89c212e400285cb00ce046c26a81eb1cd6226c7a6886f23290c6e25c809d02aa010c00280690c863c3c3258f35047221347a887031e7e3d3c258831b0712050c196811322bd192e04e84e102aa00142e587110e163d3c7a88f530962192c418885510ea3d247a584a9845612a2325c0050b9610ac260887e8c87055400286431e6a13de3858f510bc613541ab909489a7086488d41eb83661f7c41481eb0823471c215415582aa00142f28f47087e11545b4415582aa13dc27084b9000a172c034864b1e6a08e442684d31ea23c3c8aa883110aa21d42f584b904722bdc0348927000a37046df82b90cf60b3c5928f4d1ea62d6c2f0829d05321044102c2050dff0cf41da464b89c200142e5822b22e9138600285a71e7d02760028ef1013a138479286ff087e1ee4384870f1ea23d3c7a9869b0af6001421f85cb065a0d2478784c523ae4564215457b800a44247a681b30b96085433d8289124a07a42bd87e9101e20cc442842b0f0a192a3dcc0050dfe10fc2708f25013a172c25c87b91e1e1314477842a8f7341547a88349000a10fc2e584b90f722154418842b09821bec8d982150366426c14490e4a0ab12e4002843f0b964674477c83110aa1ee643a87e716d206cc10a8af70be207a404782bf14951bfe00280c70dfd1e1626090a28e73155423946ff813a3d1c2708f251de200142e588ef0f723c3c39c87851e9e16943818f511ea608544928aed20aa3d3419685df0ea63cfc37f84a309f62bba82ac0050b4a44dc3f08f3f113a00f4251908a8f0b001410a87849cd7177c8704739800a172c10491f31ea21e147a785a5124a3d4c7a687531cd6203c3f4913722fe0cb433886fb0bda130439c886e8f0b47cc7a880050b961a6c79f85a7007a1e1419689251e9a44247a94925836641d23c2c0050b4e47cc7a885cb226e1e143f09183113a3d2c40f85bd1ea6108424d91c28f7312e47a38ef1000a019c4928f3f0b4e00f482a8f4f0e06128c7a8842106921354411838902de220417781130f7141567788f3f007a00142e59055085620ac44e881f22de3cfa82ac4b91e8e249479f803d000a169c03384c121c60cb436e8389071605bc7a882ef02261a6c8c5850109364152871c005042a06cc00285cb10ce07aa83ac2890cf6439a755d0e30bd9249600285cb1e7e00f4492842b1056227440f916e924b08240d980050b96130443391b903d20cb436e828923423d42477c4e109ef3c9427b8005042a2bda45cc61108e1219e00287bf8b96459227bc0050b96082479f85a722e9138604e8ef1000a12e40348239109a3d442708f47087e130c38484f689c3001406384b9013a08e4034884d1ea23bc400284e11ea63cfc3218f0f022a457c19686e1882a0e2a321c005097208e4034884d1ea21c0c7a781bb1b8236fc1a281ff040a0e241c585e1079a0c241f983b5052e11d2270c4b9047201a44268f510376134c7878115099645544158831105e227442a888110ce21d43df8159065a07fc10285e11e9a3d4432184e116fd134e25c823900d221347a881bb000a172c1a281ff040a17847a688b90982134c215909f105620c444e885510ce21d4321c0050b9624945a58b951e7e1b842d385810c8617aa45cc27f097205b40b781890026024407b80e11da2477c416913f01a9)))) (q (q (ReplayFast.packedGroup 6 0x172c21490cf10de3d7c791500b89da2912779c0050b9a0824805832d1de5402e2178dc49de705b40c48ef28cf31a0c79f85f0840f10a433c82069e7f21bc2f9d0cf10cd132629a846282fb05f480f84c91d922d8c26290768993132403485f3047a3cfa3dcc0d10f7210727abcf0d1d46017404f8f55a07603422f9c4c900d217cc79fc09700823bc423245f382fa407c26480050be6082411c8b630996131423a85e10202402c79f4f478272049a79fcf591eaa3cdc3418b6720c2196c38886f70d363d5a789c5a50e2217ba788c03920ad3b4634d8e6a8be701a47688097008217ca768cf130b960174214882d1016082411c8f1102021a0c76884848993132481c8ecb02fa3b2480f8f3f16c6132c23a8f471db93cfe1048245216d132680f817d09923cfc7844f478bb23d1c2c386090cb61bda79fcb63098a431479344c982fa407c81c84c9013603dc79f8867105a44fc02e809b01ee0a1c068809f021e3a8a264c209048a3c2c1458b63098a1324862d19b1e6140e681c8ecb203e3b5486280048feb1fd489a50c58d0608542e68867219e21bc85fcf5f1d9d42ee4339055a0aa20b285bd0991d9940e680f817d000a42dc7a6809b01ee01645b184c51e7e3ca481c8f269e7f2d8c02c85d710ce3cfc41981530c960a1c0d950b7a03e05f400281011e9a08245b18059098a132485b8f292073172c34184290a0a20b42b09038a16f37140a98f3ea16b0cb46e250af8aba0fec0cc50ab850e07a2852c80700191e263c480d0a147197c23a509b85c20c8a7a5c2871e953bce0808ef29e8f176c3034f0b80ba3c2c7a38f089e233c447858f130b961c54341842922e217c27a6cf0900b63c4c10a8f4ca1330cbc6e250958d16180a846c23d00d20252845c5db0ffd3cd679a8f39042a3c823c4d13f0f1117ce7518f131e1a172c02e8039230e415a2f8c5f30af217c2844cea3098a3ab23c3c09f0f0d41fe2af8198a0ef3b4c8cd8ede8f63017479f907502ae1774101827f01aa1ec489f904b105a10a42bc85d3083e3d1283ac05d1d4a3c8c04f80cf20771ec489f904b105a2226444841e904320847aec80b0d06120a79fc05d10ce20b489f828701a905f6033817d002605ac6e0c55d08e51f8e81d8f5e8f1f412c210417d80ce025c033878f02fa0014104823d048a3c8476685d7050e016c08081e90fc644fc068809f0126043c753478f82fa019c0028093012e03dc104878f1b8208e47668f390d06172c02e9061085220b440584850ac23d3c2828f369b83082479f8dc10ac214142644dc19e7e3d3c6e090751da937060638dc11e9a41847944f4f89da2d8a3c7c067012e0824049810f01ee05f40028f5d1e9e10ec0638f290f1e3aba79fd0771daa3b2c3418f3f10cd41de6e08485106e433c83b88671e5141de0638a92a0a7016c14385cd03d137063418f290bae3bcc6e08dc4a073202c2424f5f8b4e17b27aec23908763ce27a7c43b1da93cfe86f84849de7016c14381e9228203526e4c6830cfa3d726e2c86713d347c443f49478b6e180a3c7c287013e175c7a5417d80ce025c80f817d047a402c10484c916c62da427690ef16c913260638ed31e9a3c9a145c05d1e990a0e79f886682fb019c7a7903900ce0014104901f012603dc8fe847506ca0924829817d20ea1c2c28285751ed105f60a48ed51b8a37247af8eaf1de601742e9809f006a10a44168833227e03440678283051606240b581130f1e06dc4f484c9031e1f3c1ca817d128d41d634190618b9617c443990559016120a81cd01f04120d941248475000a40e4829c357213a19b437d5039a072414c7aa870b1eb1414e38687151ebd40e681c8f551ebe130c5b150398b961a0c2f8886f219e10a4212805d1da6130c76e501f9e1e402e28290098ada11ca7a9c51908e53d461fc835a9e9f454c2394f0f9e1e00127a6c8670bae0a1c79f4f4b81a245040f44f4790ce175c14382111e7f20cc32581e89e6b08ac1088f289e4b17841014f0f887210c47a04ef18a2211ca768c5610a0937060c488af865a05b2451d053001922763078134894314ac250489ba026463a44bc5e3220d224602a9138911f110c8a84673842e43ca2d1c0470ce513de2e684f68953168c25448878bbe4622053c063014d2206035907e90db01ac846486b837641da434c06323e50266031809890c30474881485f8362426242ac723217d1d0e3a190b090a7151c85a483da0c22ada39ac539110d060e0b98182831705d40c5419182ea06420f6c71f0e6907160d881c4839306c40e4418582e606120c3c173030d05fe0b9817e830305cc0c0418f82ea063a0c6c175031906ce0d981ec83d306cc0f4474b8e421d2a3a8c7210ea11d36390874c8e931c843a4483b8e3e402a40dc71f20711cc638f87308e671c7c399474f8e421d3a3e5c81b0f95203e430885e85bf203c16f478f901e1e3a3d3c80f0f4d20c642a88308ffb225c3fe450f9146143a1cac8a30729200645788008f1722043c5483591022242405c88f10751eae44e87aa8f03226c3c0458190da16023fcc86b0b011fde43485808a1f214c287448b907a122a22fc83508bd0e56405839485bf1fe416f478b8fee0b7a006c78b00191e263c4800c8f031e04006478f8f1e00326dfc7370b7a45aa492c5950c7d23be02e91de910b019c901487f80c6) (ReplayFast.packedGroup 6 0x10e421548358bb24252269c209047e08d41218f991f023f7c02f85cd09a61c5440c886f21863eda417c045012520b62da81c7208a1082412c0a908cd20862f687eb8d063f2a3f1c5dd0b761f7e8ea820303c208640ef47bb848a3e623dcc2af146d076e02281da8f63155423b46e789ca052426f84c51f023e641af832f16891a8e24f91d1084117c602280908bd70194049457d885e024a27bc03f0b5212ce2f6918110e1055601f84210392126c0aa44ab8b9a086c0f4442d8bae018c1448282883718d4347438d8b4e2094788431388ca09b62888470840b172c21d8f0a82fb0a7c0abc5e120e5035e08d80d72239034e14f8f24818f1f8c788408b892e1a8c0934007895e10b2001c00701ee000c0638069000a022c0488041020a3a6a068c0611125022e0be8003018e00140038475047a3b54767842f0b9608e476682090d0642fc438904b1de6022c76480610bd5022e0828e9b085e169c20d9057093600f48cf8ec6800f000c063817d085e00140458ec900c203440038ed3098a034c0f58edd22aa20bc89984751b06360403485e1040a475419691d71d8e0c4c207838c81a7000c0458ec9000e3b4c262800502fa031c068847515e23b3403485e104060a641158ed502ae2df490180d282af1a2c76f40d3858a0b3c76f8b0916aa104c1394007800605f476784531daa0014063808b01a210bc00340d19d9201842178209047a3b542e586831e99022e0018d831b02031c034817d085e0014068815724063b7474d85d304da3b4c26184b30bba1e1410191d51d9e3b3419683f9069600e43868a45011613dc76d87bb1d8e034c3ef84aa89ef1a648b486e7106a208a259c003018e03440ab8edd000a05f41368ed3098601a423a8ed50bc247541a28ecd04562bc2136c42f08a63b540038ece81a3000c063817d085e0014104823d1daa172c34190bf1eba21ca004c38f0529001e03492031d3620847884003800a0404063826d047a01a490185dd040609fc0be8453085e0174001800700123ab404f80391ea90026034823d0bba080c13f9203000e01748ea832d096642247518427105a20bc89f913301a200240ac44b380ba027c01c80d11eae44fc262882d084d001e02e857d09662a5c213400380ba031c136823d00d2480c2ee91d5065a080c13f817d08a610bc3c2815708ea000c7568f59013e174c8a1400380ba17c4001911d0312001c3d8913f007220b48ce8eb280071ee47538eb309ee000a3dcc05d013e00e40688889227e127c416919d1de917c602e8ea90fd63d12069c0690086454c88e817705521b3c1cd83b101a60c8a2becf41098a3c32136c05d000a05f4217889b20763d0c08087b90be23abc087857c814709b430980a28f7300140be842f018e01a444d903b02023d0c02e8dc90bc23d842ba8501093620e4047810f04063abc13f809f00721ee2444c09f0f7120e62be889a906f0fc420b45f1807217c2287c5650a1e21622f8c483107220dc82590cf111115f6804857c8bd7172c21490cf10de1a0c2f585f10b4e08ac79948af80ba23bc146903e913711540be47ab85c20c82387c5e3040515f66e081a489673c3475480590e1d12ae14c83b481ab09742cf40d3896612ac44d400781aa001c06944f78e261c347b28f690b721076345860483671474239400380ba174c8ce84c3105620b4417904b227e20d406886e7000615f420f40cf8aba0662051c0a304bd031e0be842f000a033c76585d7018e3b4c2298ed51d9e08543418f3f1ebd031e06784f7000a10740828e9b110a3b24765817d0bae031c21784c5085620cc32587ab1d9a2bc415b81b3065a0e2c20a8ede8f57084404c441d819e3b2c002817d09ee10bc20e90ba8aff2e342768b7c883b1a0c340867d1daa3b5c7968ed8819f05f4217800500ba22bc08080cf1e4e114c78a8f28819f0014457810100ba13dc0be842f019e3c242628427105620b43d5913f101640e479181011d4a027c01c848301660acc06840cf820210bc03388851d4a0174791803920ea062488e8eed093e033c20e857f230d40ee080805d1e2b172c3418f0ba0aa10a2457c05d02fa10bc00288671066192c2eb828703660cb4080882d227e034404f88af01aa13dc7858153066e291458f810f08ea19b437d8eb29e173c2c1c584151e2940e60878a44915f22bc06a501f8166416420f4f2f8ac2069a457c189115e06ca796c5d90b6e1a1c3024ef38e161c4476e8edb1da23b7a3d7c53908c5190e1fe83b4823315840d2411380ce0242067c0fb013e033c40e841c819f1ebc3c080cf0226046227bc17d085e0824047808709ee114c2fc82450c863bcc7908f270e261c347968f2f20723cc2779c28b1d9a3b4c389870d1db63b7434d90b50df9190e0028ef30c863b2a779c0050c863b347698ef31d9213145bf4ef39da60d0c76e90b51d9e3b4c0b786fd02361a6c76384bb093e2dd227bc17d041210bc27b8ed505163ca2321c101149513de0be8209085e0014779901f1d96017c2e6868310d23b7476785a71ebe13dc4378ed91032190c89b501f800a05f47798209085e016481d8683203d41862628a44a07705f4104842f2402414a81cced108e9190e19686431dbd3bce0be8209085e00147798ecb0b9a1a0c0638f4d9d9e45cc7af4ef3800a05f4104842f1e9a3bcc341805d203f)) (q (ReplayFast.packedGroup 6 0x3b747db82ef05e616d47828483028105562da81549de71fac7ef848500f216ec11b88a09ddb16e411d88a0890700e474c8033093612c424184209dbf1a7c1764edd80723a64114803101fa014403b87a120fa23bc7f2879f219e07242bc8ffb00723a64028842f0851202e101821923a91fae40580391d3208b424287eb15e93b6e037834523a93b660e487db229601da76bc04b0b820c7c0f0480b80723a6422185cb1dd2014407e9167041201fe01c807f1d311e8e2d48dc8890b3ba403c8ed71fbe1a2c7f3442780723a6421e8eb300f643743d0879f0f4615e482590cf1016109c24284c1098a15847ec8501093610847db4ed780723a6407e822d00723a6402884430b9643fa76ac81308111ed62e58443006216a43da4ed384be0ed2767c61504bd3b2e2ca85850d953b26081807e8f6b1ed403d44d3808e467c367849b05de134c21042078b8e081a03cc0391d3201e40838fca80f31ea47db8fe30ba200e474c8079006643723f1c2370fc53b1e08591249d6700e474c802d006200bc7b18f051d5f09042dd831703c123be17a88ee9d4700e403b8e9891df16cc0e4489b8b6a107a063c2e106b901e67f180391d32031c4778fdf1d4601e4762804911353a8e217820900723a64109821f1f023d8c2ee85bb0c0d120e2268fd880f323bc7ef802d00723a64109822902063e047cc87851e3a014c03c87a310163f2c01c8e99020619f424148ef807208b474c40c780723a64063889b843e3d8a3d4c0391d3213de21e8fca818f00e474c84f71f32031c1098f8089ef00e41148e98818f3f8c7e5820900723a647238e45020e08b47ef85bb0fc60784027806d062e3ba4782843d005e23bc86d8078807300e427b8467018e08242298fdf042a3e04034920289ef031c1048467021e026a063c467008200e427b8f99018e172c2eb8fdf1f02114c1228e9a818f119c01c84f71f32031c7ef810f2261031e44d80c700d201947c08ee920a620644378ea2818f119c02084f71f32031c04b8093047204247c08fcb1dd210ec14540c7913610bc7e58fb7018e168a3c0c7810f5202ca756c10d01353a8e7e585a38d0610ec2f644f7807213dc2298fcb1d5e168c76281051d5a090c7b1827704c629cc54bc4311f6d168e757803909ee114c02090c91e3a3edc27b80411d5a090c7b1803f0b6a3abc01c8453211a3e0454b8ea300be1f8483e81c7115e07241308f0505de168a756cead1d5f043c2334a9789ee391c722821d04223d8c54b8f809d5b00e489784f79fbe13dc7e5482580b6209227bcfb704563a8c34184471ebe031e43780c70be63e02063c4470d06031c76280411ebe21bc867806908520174774810909ed3aa60328ea58212024a751cea30b963f7a751c5c50072114c7e58ea30412087430385bb1ec53a8e75185d71f013a8e01c84530b8a0d947238e4500d208f454b8fb708da45247b18f05064e0bcc2188c3c9b9300dc13181c6915f00f417981c880bf017c19791349137169c7db4825813e03e47a544f789ee024411a8f628f7717040f04679807e10d40e49083225110461e99020810b02fc23340398cf23d8c2088fd9115e3f7c21f80850072082411a88251f01021608784108073226c33c8f63008a3b1401c81e107a61eea01ccfd9115e3f7c21f85cb010a19e47b180450b823edc7f2803922d2207486780d106c23c723ddc89b20423f644578fdf087e021433c8f63008a104474d8f811b921eea74dc069012d372610a8287185922be7ec88af08723f2a457c4110f7619e47b182430b76021420880f7021e22ba54bc243008a01a43f148af9d8a027c4578fe30bb2181a44dc6791ec6011420880f71fb204347748fcb00ba10e478a8fdf04861a8e2dd81de810b10440478085085e19e47b180451c8e391422a87e30b763e040f086a31f320844412c28b0f751a8e7db842f0cf23d8c7ec90a7062e3f9478285b1007a1a8a3ddc10d1dd11b9e24691e88cf33edc01f85b5082203dc7ec810d021e3ba47e58ec5088a098c04f901e8afb00fc2da916105e6134e41387910391112e122809688233f6426986e70cf23d8c208802d008601047db8f051d8a10cc24f82631059104626980670afa3f6426986791ec610442da8fb68823112c7ef8f630dce019c41284111f6e046c01f8f0522c2209c3c881c905e61eec048482588963f7c7b182ef1049224e031888d8bae2232412c6e700ce024411e8f811f6e00fc0e485f30fa910463738067104a1f844158091047a3e0403185d7082221fa412d04b1f6e00fc210849b093e050c782444b9ec61b9c2e5843f0b52112c4128f990e2a17bc438904b20fa207c782811b02aa3eda225c02d008601047db8f051d8a127c131844a904b16a421f85cb0dce044c11c8f811f961a0c79f85ec8cf3134c7ec8045104a3f7c33c8f99047e044a33cc045022619e411a8f808cf31c5421f86e70cf23f2a412c04509a6090c08946e784121b9c7b18821808a044a373c221041608747ef8f810f0a3e62225c221089620b2269c4d31fb2137c7e58f1d1dd2040483044d3904a3b14020806501223c747ec820909a63d8c449842f0dce3e0411c823d1f323f7c38a85a900c213142e5842b22e244a2373c42f03ca134c7b182090bae1b9c2f9824510de3f7c2d4882091272094762806510e701040494839898a) (q (ReplayFast.packedGroup 6 0x15c215516f82f2012c09f516b8c2243d28b3c1d504e5459602b9163844601f23c1c17902f647d2306c60d0f05457e26184268167027c07c80b28fe741f43f951598a8a43928a9c5dd040545462288e02826b04d40f451478a3a11c28a2c17902f6077c0dc85890055450e1f08408a2834504105821f1a9d45066da82131a9544fe2e590dc90ab14ec1ea8854a273188c316859ea263106426d512f8b7a12d2893c0f32145446e0de81bb0545445e0ae81630055443626f84e3091a141a861c31f2185441e12d82a8a20b1ae435f859ea207150c72290ffa142159287ec58f0b061b2a87dc52b219139161f48e44a1e714ac86490f1a0921592876c52b219241242b350e78bea1152872c19121c71f342b250e1915a3fbc1f79061032219040628478a1bf12342aa84fb21b7417426d86d1029244b2864c3c7015e0612746cfa3086e3a32862c1ef054d430e2e081e2855719b4153c2ab07460a9a85fc0e50cbe0aa285dc63108c542de0f7835ea16b1da4846c65d2119330e85a8ccf06de330a85ac37506ce33b2853c1ef212b0274152508d88021d7a844c6ad0d5e344282cc53720b108062f18200a10714a440d5079892a049a83bc3d1209941d603681fea0e31914830c3ef0a961d3a181c3c103860ddc1814f0d82523c3282cc7732099415e2c7917aa0ab1c8436d82dd221a1d3281fc6a10931225644a87e8a077031483c50398ab620120eec5bf03b9407e8138eb2a01319143a54ff783ba17042df87449c8b150c7224ee98d663ba27f3c65f01ca11da7f2c8430949036e06d907a9fc707ec88f4fdf8dd61bc47ecc62f0c4a167a793c5471e4d3f2e1f1874c9f6f22ac7574f99878a1acc3984899901e226254bc54907de1b6454b8eae9e130f5c7844f5d81763d727b4c25501ca19b47b44f8184aa3da620082a89ecb072c1904f638c8a1d3a7aec0b500553d660e582469eaf0b841924f5583ea0d627a6c54b1c8d3d2e0f283389dd30f1477487308fa3200c3e84f098a6e3c227a2c2010cce11d27a1c5e104013d06456874e9e5307ec06e82a2908b1f2c4224f098ede3c22793c6d90e993c9613985bf03c13c8e1e585310c321cca78ec1cb1e223c5639b82749e23072c1914f0d8d520c92785c06d0055332e35586ad19953c26319904c9e0b03948874ef589da15a2779c3ef0e9a3bb67f681909dd340d417f4edd91623fcc40d4ed9875209d2762c3a304e93ace29686ab0e613abe35587e89d47409c3984e9987e60aa2253c4a70a45398e372874c9c8f0fa4722c6db0e99372616e82d6830f04cc0c34a97a04e1d32430c0e10551213e25886c88feb0524368835c8fd707bc151457980ae018c0308e62884f015422085d700fa436c215441d8b6a372210bc5bb028b01140ef407f8b72107203cc047028901de0358ff6807300e474c842700ee00e474c8fcb087a085c03f87ea80ef00e474c8fcb087a085c03c80770f421e7c82590cf10ce10a47c08579046e3d8c018841f1f6d1fae083807a8f53175c0f4478f820e16ce03d90dd0f4215e48c044f79b92040c87542178072015c74c407980723a6402b80391d32109c01c8e991fbe110c2e5916700f105f6036817c80f301fc01c807d1d3101de03c807701a63e042eb87a900723a6410b8f630062015403f9198883b176420e429d8aa21d7210bc0391d3213dc01c8e99042e3c14017807900ee034c7c0805500fe465a10bc5b31fbe01e410b807701a63e040258eaf053a046c2eb80391d32015403f807703260d54838867389820cb43fa45b380723a6403c807701a63e0402a807f0b6619cc7828ed7062e3f942d28fb7006601f444787a1209610843578ae68ce701e403b80d31f0200e474c805500fe213a2d9c07900ee034c7c080391d32015403f8f990b6601fc01c8e991dae3f9438885a5111e109e0198fb6842f01dc03580391d32085c7ef8443053a01e40698f81084e00e474c844300fe015418b85b3909e3c12213c0391d3201dc10b8fdf0886003c03c80d31f02015403f81e10b4217047db84591fca00cc61e807d111e1e84357878e853b01e403b80d31f023c7403f90991f31085e03c807701a63e042eb806b1e3a00e474c80550bb216ec10b8f990c0e10bc7e581070ce5085e2dd807700d63c7403c80d31f0200e474c805500fe22843388fcb020e109a03fc07700f20824069807f1f01034e03680d280ff00e41098e9880ef00e474c829d1f0201dc03f820f042e012c7b1407f8f5200e474c807f1dd1085e03b829d1f0200e474c820f042e086c7b18f991d5e3f7a03fc0fd00fe1e7c867829d1f023f2c54b8866890b01240ef448385e6071203bcf051dd20a747c080391d3203f4109802f00a201dc3cf88190bae42aa14ec0391d323ba4028807901fa12143f58fdf09063e64759823b1dda3f9414e8f050b663d8c2dd88a08b67087c2d982f91db10a763f58fdf09063e6401c8e9910c23d8c10f829c90c3012c757429d8fd63f7c2418f9904763acc24280391d323ba407e8051053a1f6c8a5807b085e182214ec079090a1fac7ef84831f323bb47f285b31d66071c6e48ec5008e1fac7ef84831f3208ec24280791c8e391457a82b305922b94575829d0532103c43083b489071fac7ef848500723a6477480fd00f2178402882291de63d8c0188ea30f42412c83e88ef1fca) (ReplayFast.packedGroup 6 0x45c22f7c0310b52223a255c05509550556825907d02a9172629c86e680bf03448f8805e897305e40bd8d96840f172438185ee80f3018c1034071a09645b2027ceab03d100b60d9802d00e212e403c8d5f00d6351c0368d4f0bae013c8c1919f1ab610e4216883910d2359c4198d6f0c96177c3d4827f238235ca25cc079005a01c46af90cd230605dc2e9911504fe356c25c8d4f08720a0a25cc5d30972451a2e9c10b219901c68c780708b6716cc70384391c0516ce21984311c3901c68d99183233e05e40bd85b3085e1e3c86680c31ad609842e981bb005601c46c3823d1a8a230a2e9d1b302f61e3c86680c304c2467c6b585b3085e460c0bb85d3222a09fc3e0828b115d174e3c790cd2366467c6b585b3085e05ec061826123060ebc0bc83a5054635142e991951192232c01545d38b6610bc8d985d3219935168a6828b1b011e3e2d9842f236601e48cf851d0a4201a4032806709b643346b580030ba705ec061826123060a2c6a545b3a36646b40494071a33e05ec06182611ad601c403c91831c5e35146e38e0b051716d43c74079851600b403c90cd22f6355c2d385cb230614746ad85a310de433c238847310ce042c25c8d4e80f301e40168d6305170a2c28e91ab23fa4332145c0792306147421785d30b6646cc6a9828b1bca11cc6c3c51d236a12e4238428b9b0e05ec0bb8063051636348da913f01e9361e03480651bca0a2c6c64d539aa6463c6c34d6b82f635aa6c3d19f02f643346b5c2710185354e866842f2306147408791ab1a89352e6ed828b1b0d35160bd80c304c205e428e81771a8a00ac6a585a70f1e00142e585a30d0621bc46e8d81222a17cc8bb84709a9714740bb8e031b76172c34185a90bda2374437914d0be644546ed829f08e135160bb81bb0366445413f87c10b521e3c457c2831bb51f066da828380c60a0a3c7c03f2089174e8cf85b3219a010408780708b67116403cd19f0a3a01e4343847080f300b48a884531aae10bc8cf85b72306174c6a785b30bb206cc03c86050482352c306c03f235101e62ec919f0c2200b42298d57219a10bc8c1817b0c1a01e413880490216030a306d0cd0b6e18141238271237218fa2e9c02d22a2114c6ab90cd085e467c2db91830a3a1e3c45785d300f211c434d8d731cd613ec7a440799aa6352c01f85b502f20e741d583231ad623bc3ed908108421f0424d80791a89174e8cf85b7115e114c0168d6f0ba61832457c5dd04761812306c453005a355c8cf90cd0f1e352c01f85b50bba06ec21785b72306354c3068d731136209c3c88ddf115e09846a284b11b7d226e01f889a8c1b354c6b78d4b03620e741d58521064635ac35387070d320bd447789c90faa18342cf514d9c0604046c34d81800a04046c04ddf807e16d40e345b39ab6359c6ab8d4f086210b2038c17b0c6a030a016d19f0a3a16cc016918908e100b68668071006200cc6dd919f0b6600b40388033230605ec138878f0186376c145810b1b0d01c603891468f1f08dc8db4071a19a467c2d985b7230614743088687229a18fc1308271017e01c423984b90f1e041c6ef91a91c051e3e02b91a7230d12e60bd8177053e01b407a407180ae01c425c878f1b75453601690cd233e45d428e914ca2eb05ec31e80c2a2a3467c8bf9146a29b042c2395045883e41140e34e21915e45343ed402da28e16cc01685dd219a467c28e8e2121870a7c239402da1864334024802d2306376c6da8057086e377c083807b0f42412c44d50c380aa43348cf85b32306430c8a385d91c4244fe13f82838bae0a0a861c437087a380a710c015002e16dc1ce85170c221a1c2cf866f2386030431f4dbf8d1a36fa457c5b5115d384e51d8133146137c608584768b6701c42d99151237616ca6cbc1b9009200aa2d9cd971c1600cc8c180570b66041c7104d97a19a460c8cf913f000200b4019802f0b96380c083868322ea365c2df827103c6430c18b8e131be247168b98f12a27f01c48c1919f02f6471c8e4913f01ee030c8e6826104e2209c8e284b8a39b45b470151c9820e44fa8e3d1830092471c825916d1c0636ec08386830f69471e02b882b152547163c8885ea27f460c89f51c3a38647040a351c38a3a0e941d585210d4e1cdc3ae51c18c221d4c344866ea37710f4710505fa0be1cca8d8d0470e65460e8cf91bb230646c410490cd1ac646dc1108d4aa377460c104822d043e371c86691b7809246da8dcc7371ae546de2df827103bd46d608490cca36346c48d9c041219946660bc817b233146c68d68209231e02428d6c51d23570194239515789b6455a8d4d1d11135469e2da803f21d743ac0e351a180da11ca8cfc51708c545162a581909fe3012c8a248a38a620f2c39947f39fe210220d4c17703510b563d187f305a91e36144878d111904de4518136a33705dc0d240a78882029a213c4c5084d107601f85b5232e1072717d19b086a38ba8cdce0b087e381a8ccc5890b1600aa717c4331c5d465e822841ea32b36d41438d80a323197c152518f8a3a46360868472a31310bc8bf5187a39e376a8c2c0e5022145fe2db868722fd460e104851d1e5a11c28c0c5dd0c093bce2a58ef2a0d741ac31f50dd8ba243728bfc5d90c0545468bd844f22a145ee6ad84471aad45de14f8db4a2eb36ec3dac0570f691e8e11087a2a2e3))))) (q (q (q (ReplayFast.packedGroup 6 0x11e2936c6c5064548ce5c480f7254e06946b1926d1781358e0e583d30796358c24183210d5204a43f4902d2009358e29883cb0752358c80b8619246549b695381cb048e49b412483d3082e05dc95892b309060c8491685b9256e007c00d801d00ca04fc44786bb0eee17dc2cf52b781ee024c30092b5857e2e12959c177037e0ea41d682e31ac6405c34687770abe223c03280a10056118480952b183264abe0ca8472a55b228430292ab8bb61d82954d0c1222a09e2953cb21056e2bca952c6db1de54a8e1e984bf240602440ea832125430ea4139526d83960f4c021804124d94a7e456874aa53b1554238529b8ab21bea94cc5e300da080a94bc0652526024294ac5db0df13ede1e590050f963eda949c01101e94a462a483ef1cc6054c91c528f87d64742946c3ed1e4d4a2e1ae85e3040601b4067528983fe41d403780cea50f177c82b86f8a50b48045ab5283808209ca940c0f3054549fe03590c0a4ef09541519033018a190493b91449ab7075c6ad527d80ce01940cc515180d24752837c25520de1dda7f6c72723e5376e7f68f108c4b45443128ddaa4f7093c124911180d244420abc06902ad49e6079910e89a700fc26951d18c8a474493bcfed20c13d560b08f54a403101c90052538802494a935d1171c1548069359200a4eb151c788527381ee06aa938c25520dd49be1ff9006a2a318bc8a8526b81ee49ac12a81ab20df0ffc837526da02e0ea4190526b85762c82934c00f03fd499e7a984daa4cb03dc0d65263a00a1fa48f3c12923cd496e094925a90d7157c201886aa4c30b8c08d8320a4bf0efc398525d8de61d82907d20f170d41be32f906ea4b702a40bf50098db64022148c2910e95188e3118616a4b31f0c7555257839609da92ac669213d494e334866323e5494631a8276a49f0744190524d83820c8a903c4010cd20a942f191b290d721ac90391b2a4971cdc19352258cb64892924c55b08ed491e318884ca48b18d413a52438c6a488a920c55b0cb611c291fd1a7116d48f606284749bcb0e841d48de4a4773d2491ccfed031d1fd67a487f5031d11ae289846aa46f06fc8fa52358cba138281dd06120764512919c0a91a9d48c62888468a0cf19b4833522f87420c82916c72904b20ed2915c641245303143d851d18a964742717ce2f234d489e1728320a44b156c3af520b81de482a911c0a921210e4e298873285230e4c1488338951b0fac0c840f181e22a32910c17905c6401a076c5310796486c0c140e781da039a90fc6f306b9487606483eb23293d1683a8f44a43740b43f44c4ba436312c631521b86f20db467c521980de080a90bc6c5064948562ad8470a4272e1c1b78b4698970dbc625521187520a9238cc6a90e31483e1bc8af2a41b0f4c1d4830b04e5482e074802a90d74274435806d111d482615d82d31975481e0be886b00de0662902c0a91aa548061698b84a3ff0ea41cd83af01a947ee1d4839b0645039e073802aa3f30b9435351f786460c9402581dea0cf100483351f585c600aa8f9c3d3200e408c172859e9a970f242988d4b22e947be7f78190a3cf1aa419451ab8de246aa8f2c25b0055478e0f880ed054d478615291db0551477e20087250de21bac06ad02301aa0ed2351c0490d454776024912499530f7c65451db80da4752654c3dd1951475e17283b4a3a303240c8427b84f60ca28e6c3b5204609642cf51b987a646e28e4c1d704ed471e010816ea3871a842cf51c18ab61d628ddc0a504bd46e613a91b5860a0ed28d9c55f08061d828d6c6690b3d46ae375859e8fc71f8c13b51a987ba406a8d3c79b081146562a48190a31f0f840c8518987f60ed28c3c1cb1ac60c828bfc15322f715240c75177815211a28bac5312191459641d8531205a432213dc3a904f5458632886570b3d45560e5824ea2a30f4c0eb914d84aa09d2329c6530cb2167a27bc21f09ed033639080cc8f1f10d43c7405f8bae017a03cc43b00f13d8e22091648cf316d433c438d88760e322d1c5cb0b453c461f68f62840f1694103448387a63c4201dc03b090520e603088388f6b089c3da435580d60d52416c03f105900f601e91609e9f13d47a750ab80b642aa16fc1b705bd1e2e0db878a9e93152c7a44e6387d2398a8a3c54f08ed44fe2a78d969aa70f2c6a950af8a6a11a2856c5df23811ea603187a89f3314b47cc507f80ce4472829c21520a5416603091549c17157470541e38b7e078a822c3d120b1085e12182169e930fbc3a64f0d879614c43e28ff303063c343f44f0b83de447a731c5471cc53b662a883fd0eb93aae29790c89c5f152c7f788ad031e0ccc3a64e0b87fe03cc0cc4e078a8615926edcddb0b3e1c9c17290069bcb0b8c6af4ddb83e619648194dc78ed620126dfc5410a5615926ddc165215d365e29a85769b1b42b40c74137813e00d409b4d878a8a1c842b380cd10ae19047f7910f018a06426c0c53d0c7a11a26b9c5651adf42843a647eb87f21faa6b5c55f08061d726b3c65b09c1358e1d48399039609d26afc2a5055202847854d5b87a63b641914d57877e3aca6a9c5310309353e0c28d4b8f9622ac3994d4780da44426a2c63d1099232e2b081aa91871e740c848af880219743ad488f880641fa0f1c04904e2078a3e0c5bd22d51e3e01985a70b9601f444787a10f3e412c867842109d2) (ReplayFast.packedGroup 6 0x18fa4cbc8ad23b61c841f381751fde22b48a28335018a0b5c12882a882b705840ad802a930b03cc705908700de0a8a4a8c0f7035a4b740ca80f7079a2ee4170895125f63c2c4c282cb17c2285450986a9064a0c8c025811b217a466c0d280e71eaa1fac1d88c1e930b0fcc17081ef06b63c2c1e68417132e1ddc39287530dd61bc437982a5054e47fc0c981d325de41fc123495197720b841e692dd07e6105c3b592d70586254450c8a1b18ca34f40f78f0b2476304c8ea8f550326056c19283230fd6012c8f24951879a4b741f984170ed60b8407b919b034a47541928323009606e44a890c50c8219644c28f5503de3c2c1ad819302ca42f43f586f70762166c60f498585c2319c4c28bb118c6317478681391162039c42992d918bd431617090c5130a317409c80e7054e441c0fd802a92a30f34170832303720c9402580f7034a466c96e921b25ee25447aa8f0b218a074c85e86530e4e307a8eac6a925ee07bc78590c506b6059476850c59e16064c8624bb9977231ee92792d6983f0fcc1e69023064a0ed409c91e4866b0fa42a58f49066a063a5dcd2dd0cbe4b5c1618bb9079a4b741f984170ed6307c86680f7034a03cc1f983cd22360aa4153910707520ec48fd832500962bcc8f181f303a6247401580d50236047c0cc929b0d4d317662e86ab18c52ee61e692dd07e6105c354876b17722e24354921b157d2ee696e8195177203e463d9127259d307e1e692dd07e6065407b80a9183e4b4497d922723aa1aa464f91250cda0aa28eacbb905962f8260fc0f7032a0f3496e83f3082e307c64f91250186475488d802502f6096c8838d3523ae1dda927c2cb1709475e34586890ca6074c2e14d358e4e475a64fc04700920c9a60fc0a9079a4b740ca80f70d52307c5dc82cb17c2489c64f8d34a44f0ea412d80c3008e493a69ac3cd07e6105c69a824f048e1a342fb85fd0d1606ec1548617224a005c02392270b3d34d61f983cd03720c342e081d1224a030c154802502f64bc43294c9f87e6010489280c30cbe441a5f0cd3524362f825dccc9d25722ee260fc195193e307c97bd2f718c9327e1618b0a98f7327c64d92a518f54bee97d8c1f0596318297dc2c305a23262843d0870551475689280c30032096c8839087854617848ea4ecf8a72421a052c0a51d9d4be63e290c8a5ef486c5d852f58d36182c362521f8806059490f52f3892a148a242d2ef090a0c823fac54b07de1fd2978c72707691fd67f788ad0fe94bbe19085c106494bb61fd835a9eab0fec7aa518985c246228fbc3230b7e47da975c249049e01a483952e9882e0fd40d252e78a7a18c43a252e5915a3d22971c61921212006035816885230f94456880105220b5a970d115001e449296fd0010fd14b760ca92db96420ac458552d98ab205940cc52d7832a2c2a96ac3f724494b4e3cc88b4a437486c8ba52d187ee1dac20b41ed8f9607b260ac3eb07da3052965c3f725954b3e5fe80af17394b3623b86572272118a311c64f0c454b2e3b59224a59341ec88b52c38abe404a955c5d925554afe80c8408a4f31b74907c4891b1b15246c65201892a138a762c06500d20a8a0cac19524c932ee1d4830d04e9202e9078b56832b06541e9880b039632ec12a863d04e932ee0ca83d310160e140e58c0f170a0afc5904c0f8ee218cc76284169017303c4058cbaa3731c8c1e991b904ea145c18c8744901703dc0d283f306fe49e490085e1101532ee65d8af2a0130f948044cbb997606541e991e18ee2491a607c1950e4603dc95f919b04322bcc0ca83d3257e0fcc20b87670ee2095439192c9037e0b94607928923c20a7c2f091d5003e01bc961819922d614449668274a3c30f4c1f987232442095488791e10b224b2a966c2e507a6075c186916b0e89303e12a82a301e6303a965c0e703aa34de0608272981f303c93b82d11a6d4a0e1e981d525054b2612a83d3258f00b41da52c5802e00a409f52bf95e606541e9928907ea4afa960c5e10cdd4afe20b877119754a9e2ad875f0eba19848d55285803207fa91dc54b07de0b841ad92bb24731b440a4923a99770adc1688cbaa40f08a411682131ed9476e3209060a0df1b647795069879640120cac19525093fb62ee824e832b06541fa92889d2f18d43484d639fb2185c2cf4cf987de152c91c9060832b065494246259d2e08847374195a51206549538625070a0dfc40585e124f1202e0bb82551db6476c8ea91e10332007c961880b0a3618448dc46258c4a4a22679ccf90db233ca607c2d1181d202e7f690f48c4b0f4c0ca8417254e06ec12a8b8902ee202c0e58d6304ea254431290690eed202e1e98195082e4a9c837817704aa1c9490382191016476c037888ea54f4a9c960837f032a40cc33692bea5830f4c0ca8417258240ca961c3d303ae18ec13a52c18cda197c3bb52bfa57e2e2a93bc3ef24ed4afe5a392bf15b54a8e03292a2a57f0f9c93b52bd9cf2085474b52bb85c20d62953c195240309549404195a40206545ab52638796498a0cac195070a4a9a6a7c3cb0a62353a95cd21b1aa507b645581eca56f01040484195a40206545ab52b3a416033a0cacb89032a358c55f52b1871e3aca0cac19525114a2e6aa822b1ac94a2607b81a4a467144423b44798d1611d20cad23325120b84945923300de064c0ca82030bc2)) (q (ReplayFast.packedGroup 6 0x470c291535f837e009c00e816b06c50bb617683b486770f9c19d4187878614bc0c3535d82e605d45ce535b913e20ea992c3c31e950a465c282d105211d461f4875099330fe49924c6198c2070c64c4cd58d5633529acc1651c154d1e1df8732a66f094c1e08394a5d7160c2df92ea85ff04a417f523987f207bc1f7854b1e1648e41ad5333a06e18449a34d4587ae351269bc1cd1a6d478e1eb83b4a37f073c1244d3b878634ec98a42dba37e4872148d2652512478c16d906705210b6e16d829123c64ad63b383cf1a890b6e579829123c64ad416d8abea65f1abc69142db85b64a22991c61904ed37261f28dc885b7065459a933317122c8439283cf07ee05dc99782db04a240d638f83c302e62d1c1f282dd101a4c8a16dc3c3170e1ab4985903505b54cce054933314354ad614891e3079e4cf4590876b25694cce3e5932391564c2e9998b88a5e340ac40952c98d4a1254176429185222e2a940c367262149ae1eb863d0f760c6a8dec3f3079e4c8a148c29115e540ee0f783f924ed40be16e82fca00b07bc1fc903299bb0f8c8de4cc5a6a21d3a4e1cee701fa3a42148c29124c91a7e39382eb07690a46148928887573fbc456903a85f70eac43b4291957e06548f1829105f60f3c0bb83f304aa1c8c1da9023205e0c6c34f86cb079e40bc94042fb879e09540ca82fb19c627144e1930b115a4d648028cc504e6398c0e68cdd1c1603cc9645005817203044e189c526b23314731926b19b90bee1e7902f04aa0bec50d80a904e606e4940931507864cdc8028d22a50324749784a1b9aa62e2217dd12705f52866320874885f71f1c3fe83c3079e09543bb933d265e2d1c16e8a19266e0bec17f8d230d5e34e250cc3cf07e61ddc20b87cb115640bc94086190726286450d92f0a5030f3c1f98255229a08cc94052f18a7205dc2ae80f3221e317439392f0a6b3095407987eaa6af0ee49a147518a8e1d42148c29125114d563e29314a6a74c548168f98a6a30f2c45888b7234f1f448d3534f837206ec1244291852249929a5c3f50712105a148caf323c60a449a7934a9a7704cc69d534f879e10546a2534d839a030413b534b96420fd41e784170ee24ad29a4c1770e46157429e8523202618f4248934920850a460ca8b3505222afa9a4c0c10172056c95953478b0619ba921c5c916f50a4614891e30eee2e245c3901d11521e6498a8d5324862dc29a2c0a904e50bee1e1853105f64012148cabf23c60f3c99e83f5082e0d945c583c302e62e1c5a382dd16420a4444f901d17110a4639086db05214d0e1f1934186ea102298cc811115a3c9a7a5c6db1e95478e8f18b0a99f70f741f18cfaa49f180434a51e3a3c649927a5c3e906d60b740ba854b1e923bcc82a88b3018a09444018f4b0545478e98c91e30ee2493a99fc69b0df14b6e2e490fca3c703dc0d2931925b6493c1e8930315e6197c8f1823b0d2549761fe925ca67b0fc41c18416a6431aa4990533b8a7a18c423450bb8a7a42ea99cc7631acd4cde0998b70a66b1a6c87e86f898bf07bc3f582a70752317a84ac3f903de0e0c99a87d3116a3d2483086d10c82425299ac38307de152c69e818f25c703140a49211a5c61faa0c6c18d029242dc785875324214b8e1d48f0a8fa30f2c3e8429b81524b8a052c29b01494c665c48abf1616065459a931922e94cce80e8b86a66307bc04e90b703261faa997cb8706d62d1a91ac76b246941ae2de906aa65b07ec151532b86960a8a994c2e70769078612a902104ea01242dd81e0a64f1fd444f901ca64b3fbc45687f5075240ea991c255205622c43e7903aa643070417e531fa03a409c793531d8b7609da33ac6750e654c6e30c8466a6332e1c98bc7cb1156407298ac3c30a5e04cc0c14ee98a6204cc774531390264c461ee8408a0570f2c29887c51fe640aa81dc3ef20750bee3e387cb0ffa22ac17d87330382186413a517f87ce45fa987c6ad24354c36355921aa6170f2c29887c3113e40ae6a9902b0e653b762988edd1e99261612a83ff13094c263e281828fa31f147f9900505ee1fa219dc1530a920cec3e8818ea60f3b7c0908e0aa60b16e4363530387e6105a69dd03d05fd07b629883cb03da354a3ddc27904ea01243dd4d2d8442087c73f4d2b8092011c1904cf39a5633cc67d4d2b9a5634ec36e8d2c9a571b6c3728d2aa5cb4b9440851ad8cc646b2980c8ad1f9506560ca9264a5ff003c09f52fd87aa47dc3a252fba17a327a63dc32500960c8a0cac19518f54bde0218246a5e3123c2914f9f8df63e7a96ec025002e030a96cc54b07de063a8a2c3d50d8214ec3a24d3d87de45120cad2dd07e606543b883d51a7a105a96bc13b20c54b3e3fa8810a5732e1c5b884f316c94a6e4568f4ca427484c5ab52158cda4852933c65f08ed48fe2af80f3244f19b423b4c4b98962d5a4a8c55524cd06564a88194a3c703cc8f151e58c82031415349519a7a25428f1c65f054d34f61c28d3ca3af13ec18051d58b7a18fa0ecc1d9064d06560ca8b0b058e2d5a8ded23f0e9d317e3a98c5ea18b06f40dd82a49fc707ec7f1806b054d3d562ab87609ddb41841f7854b1dd934f60ca8b0b05862bca64fc32125de077a3a8c6e50ea1319e39491bc98bf0a641ad4c5d8cca19ac2cf4c1f82360c925f0cc9f22492ee624684fb142b14e425a4a138b1a) (q (ReplayFast.packedGroup 6 0x37040d3445d89ca11746804bed97da4e0c612c68b08b12fb6206846f03360f349c1865f0d1630649c380c501a639c46808bb526fa30945f6856505c24dec91d88591e1a2fd29c3d3830d123bc423153858aba038c23b538388de11d40858312801713d4005538187921cc2872cbb517db4df46128bed07de43929bfc3c703094df62a1854517ed4dee5db923b17314afe95f8184a6f3042c23a536f929a256c3558956981b150c2a28541181947d628d847288df11bc08c4a658a86151453251dd8f8a354c05483d304f20ea47864feb9e1a354c1d48feaa1a70f848694a8d81922a3284cd2430c0d395e07e80f90202395a749c55509b5395608381051ca939f600c800f018539965ca84f516d9358e2cf82591ac539669b88e83086a3a4a6b7cd6f0acd2f867a088568407150c7e5416187420e5c19140cf9e86080c1fd8161019d11be6e093790d121ebc9bc868b08de29e420a915501a615840d28e7122aa15840c98a3508b2141c6808e6523ea3ddc7c490991e2d047e08f813e974f06e49b7446f88de4de434487ae88df15840d28a790ee2481c1e6840d26f20294237865f0d161a2460c8177032634d422c91dd049e15842838bd701a639c495d8a35205244346808ba70d522f8472c4bf387c603325f6cbf317da440c5fb4e758a3611c2732c47d020e39f473290991ce94de62b091a303494dde00982e30272327a9b2d36514813d1e2488f4690ef0b9443b518982ee4622945d28b045208b46fc53758832166c2c886f909b14dce1de8184a6e3110c21b8faca6df06f413a51dda3ba119a9b6c26d08d13af61f791589cb3396474581031d794a362dc85bb0645396608381051cb1481e20a8a789cff0e143bd4d058db61b946824e7796ee139c5c04cbba08e1cc25dfcf0d177d309661b905517ed2ece1e98cba94a3440c5284baf87aa44143a24ba7984a150c2b2885710b222b47f98ba721e61fa46114ba7974e2ecc9468bae984b2edc636921b184935ce2a18d729ce3481c73b8215045639c273bd2071cee084473f536b8a7a118a9b3c3ef07ce2d3a921c1b924854d9627a8a4aa6bb07440265345817a00aa7a3c2e31e8d2ed6294852b176905162df8144a6471b0c19148778d7621da98bc06d1e89402e25b831f09690046008800f01e912b68058a4a894f12b425351cd87a647325ebc5290a56149c5eb530b8f8a061260cc65b183211d2936c0e3034d490e0dd8246a3eb3eec2218e8a9e8b156c7a2870f07fa1d8260ccc1901c615843b581a697770ef41dd83bf1775438e2a290e3031d46d62788aba99ff33fc27684f116dd0c4618891b48c871c9417086429a032bb427a8af699ff2dfc2738b7498df340468284f119fd30ae355889498331dac53cc561035929a6294925e94cf299c5344a71a04647d41da4a6994f229c45348c1894f331bc61582c314f1485e2c785830d8944ae0dc81bf2255471e56f84f115ad44ae2ce858b24d942a66ab83bf203541561f5915894d30ab41588a689a0313b42738d009e9f2c3c2768b0889d73d3c5bf84eb16d140d6192869b25de485a804c80f0ad1299e8048a671471402615d82c715f93e6e00c91c694cf0abc15a8a669dbf166c2c886fc94e30adc1568a709a7702fc8484bc18b3616243654a1b8a76156c854873d209a1adc1cb86670ebd0a3e50d8b85051e05c47cd8af294372e2c55f8a1b079e34ec5c28bc126ce066c14790090e46460c7cd83f301ca09541da908700363b7c7788740a0133e6c5c491bd15b534ee1478af297832f0459a41dd83ba44ac2334bc1a6ce0fc45e0872307a2105c50d828f170a2bcc8c18d3b1f370ae45904d3b81ca4d925e0cb8526ce286c55f819b15b62e2c5e08b21237a2e225e0c54b1e2222c47f9930a94372e141478af3058a2c2a19cc1fd0cd60a9a147c28f02e20ce41fb8365082e0f3c9b58b8486730ce459a439387961f147f98d53072602a49914339a6ce066c147855b07ee1d7440286670cc205c419c8a1b07a22afc5a382dd123624745c381470a76200c5b84a1b97122e1450d83cf26d5286e5c28b2115b62afc3688b4717820b7419d891b123a2dec5c386e9262e40d42cf8a1b04a2073c9a24bc185662c2a19cc3f7170a0e0c99e83d1079e2e2448d891d170e2c2c19c92a690071abc69d43398d5a18747ce85bd1f350a3e59a8b8b17824d9c5c2819b26ba490c9b6828f16420fcc55f9325170d0a3e2a582dd07d20d9455f8b8707861b6c80490551de622cc147880306714db60cd8adaa4870e0c5a34bc197824d9c9218b3517160f4420b83f307b6066c5c2935d0e422b6c2a58b211e2222c445988b510061f4c69e8b4705ba2e1c55f86db06d60f0c19c828f0729490e5c28b350336490c1cb839b079e4dac5c58b8915b60eac44f8abf10762c2a921c41707e62e2c5c48adb0a96490c7888b20a4870e9c1d288b1116a3fcc3e98b471f3245fc9218b70a6d72c2c9b4c2b316414d9e1488a4697830a4499e83f107320e6c1e883cf148e066c5e0935b83de03941514cbfa04e1cca5e0cb85197e2b6c58582b319822f043fa935a997f32fc1598c9c85ff1aa417f536584aa0cf61da833d054540de2db9036a65f17043634cd599aa4cbc6714cd58d5a3352710c0331c411f5e03e87d7038d4a4e032929301254d8e40093618042006c07a51c3a026) (ReplayFast.packedGroup 6 0x1be426084d5065a2efc43f91f122e117566ee85d704120e9c1d686d10baa0cc41ad87e710621c944f1805713ba1b64215843d1c090d0e1a185ad014e02ac6b287e50ce635623f2cd510bae018c10483b1074e1c941d685db0bb20d6c6b882a51ad2020419882890fce1f944188cd88ce73544393872513d635c433993a5177d19ce2eb806304121c9c39286f70ce61be24f5cd5104120cc46e284311ab921e6221805710f116b62d68df28b8b37dc5ff8e008b5b02ac12680ab1aaa10dc6ec82090b5a17642e245ad9bb208242d685c5885a37ea2d6c2090af21a2c70045798e521c94337827f05050d0e05585e504990cde227915c814f0eb41d383590156082428d851f049a20e41a185c50bee176427183371ae237fc6f68db1014e38dc5ff8e52866f15e41d383ad06b20cdc1d883a7054a1c942d68da51bd60ccc26587e519ee191467a45ad8e4a020419887e7106216b46d782890fcb32ac65386d9195d0cde1d883a7054a0eb41ac8dd91b4e37ec19b84cb0fc9109e70d84371ae90d0e0dc83ad074e0d64055824d0b7620e439487270b3e09341a1851b0a3e138c1d683a706b2109c4f58ca3195a35c421b8e16995b1c944eb8331066e369a651cd51086e3772213c3ad074e0d64104842f0c02109c5ff8def0a36147c27187251ca60cc44ebc9e313ae1b644ee4bff8e461c942ba8776884f37646d388691bfd0d0e1d683a706b208241a18d551bb2369c6fb84271be50d0e28d851f09c60d0c6d28de31bda130c19989d686872efc28d851f09c62ffc1a18db097ff1c9419789e313ae277436c8d711c2e38dc213c033084d27ae28d851f09c60eb41d383590e4a274c4f589f70dca37fc6f6832f1b612efe5df8d61086e38225dfc4330882356241cc7270e4a4a52403c4b10d891f961448ca68e1338043858e5284631c2438a8dfe815702ac11f823086f710fc21d8e1e847f10d421d8e04815708c4055842f008a019c28d918d012502ae12182351bce175c11f8df9041236b404c87e7106202ac2038e43222615d471188391c6102ae12182351bce08fc6fc8dad065e0e9c1d88209008a08c421783ad06b202643f2880701560a8c3928d8f050e32bc28d819917fe152c1f78723195a0e7c1bd8e3f19561ab43838ca30e9a2efc458437b8e4e1c8c99782ef06f502ae03280aa846336ac1218231046a17cc6f34dab8462433c433911886870d0c6d55119846a446411890cf1b4a172c0308428a233172c9d0911904614e8603182352746090c11890cf07620e9c9d082a500ba36140338045021a024c2ef87270e4a11549d2c4d50ded4e8602e8d85021a4e8443653a3846a08fc11890cf2746018c02e8d84a7470eb41d3835b032605b49d0c4c108494e66086888090fb1c2c3848df6846321bc11f82350486082443e8df91bce08c41218235041208fc437887d1bce0a0c1218e41046a379c10487270e4a0a2471e8dc5065a40a243ec87d273209fc1418ddd0b4e168c6f053998b964e646f985a70b4637d29ccc7290e4a12a49cc85df0cde19c47af8e0f215a386a9ccd3990462385c2d385a31c514e666ee8ded0e164e6243ec87d1c22169c2d18e2490fb21f42168ddca73f383421b8d64a73b169c2d28e14a737175c10590ab10ca377a9b6c3d126d9025603482390129013e02d8215050e013a9ccc5a7086a44a29cbc5d90bc2092a2d6c0610b59013e2e6804ea6570ea4995525f87c614a492f53958c8a0332461c4810192230a9c9c3c90c3a11ba929c72524a5230e2a2852911854e461e7902aa29f1f147f9880f094312843f447d786de4c42117c265043e1f5a106c033045e172c8a78f5e80bf083402f538f80ce11b29c5c2f305ea3c1a7d9cfb308724e2a9c6c055042601ea87cc5d721f14e2e2198faa9f673ecc2188fc49df30be477c4cdf89ce36fa630cc6119bd4e2629984b482c30f340b08416a70f2dcc5c284ef16cd35be1f485431add4bfe00d92fea70702fc13b537d87a21cfa9b6c7730e813fd629984f91fe909ee1e981cb04f54c6e054931aa68317a41b8871ca4bf0efc7038d7310b2218c7f9879b24be1c1c2044de585ca31746f24a1b8abe05dc3918a1b09c235ac31b86270cce470a8f0c3d123c14afe8508568a4db14ac51846178c4e185a35ec6370d7a1d1291dc3ef1e4d454e1dc9340a1cb1d9c37050e18a8213b42b2505f8786060a7b1c06d22a51e3e1f68d728bdf015c3c74227844e17ba78ec0311ec5361e018800491130fbc6c340fb81f622226afd0c51abd307e2a590e092c70f4c78e40d780d6035a237c52920bd117622e856108de258c071923a97db0ef495f49638ac2069c22ec41508b91a7e0bc869e88bb11bc5f6845d0ac21dc405f926c88bb30642b0877b17da11bc9b6868b0d12194432b865f183202fc0cd915507a62e9c320811104ee09e406280df01a610340ea81d71ce22ed422e83a907a6258c872859f183e4402936d26d02214db6237847502164df4346936c983f423c95d869b183d4df620d8bec9ab716e46ad4bed97da1dc4237856124da2fb43b8856124752fb69c1868b17da09349c380a508de038c2b081a702fa0b842378689079a0fc408590cd076a145423449b7912e13624b1c963136e41544bc496397c20fbc1f68962a6f706145ef4bed8ac230645f6877a97c3150c5f08564a477)))) (q (q (ReplayFast.packedGroup 6 0x107c217801f002e025c20f89290c0d230e21984391d01181e21785910b12181c74084351185181e218842f0b22162421d86071d0924a620f891d12522164220843d0ad1230e3038e8c9123224483448a785c20f4c7b2484b803e005c04947e5836a06dc1ca47bf87d6230a20fc41f123a1ac63df86b10dff15d42b685711c5638b480946b18f7e229c42587e50dfe1ac2453c7e50d621efc45386ff8dfe244a453c5731f89212e70f8e1d0a9e404a3f2c90d109613fc3f2484b923a107e35887bf12f215a427286ff083e244a358c7bf13ee0f2c298891d0d62354c3e287cb10b222ac2b485671146139429f85450a8218643d788a71d6625a442589d6914f25c4505884b88e6064c89846b18f7e3eac4fb891d07961cac05489fb14de42e4233831313fe186432086890d62228c3bb8a1d114e19b42378797135e150415c884b0d0929be05487bf0e5616242cd8fa921721b124fdc0a90f7e27dc7d5872b0b12166c85c846706261b1430c86410d123ea4451877f0d56229c20a89fb0f2e3e14388868493ef3eac7028e0313a527ae2ba8faa8f7f1efc48648ed8aba230607184728f7f24a442c89dd1182139429887bf0a2224742b285450a8623b449991a308e6196c0718923090222f246bc8d70ac923064ee88c093d30f8c20448c1918224724eec5350f7d271646c81951389274e2b785732025230646089d312f32164494c7c51fe6354c98d88a2918314fc2a2854311ae2304920913126ea05944bc48c18a7e235c2a2845508ae16442c489291182023c30248c1a26223040c984729253120449148d78a8615042a2853f12d6284423884730cb6038c503848111ad245e49484ed122d275e4fc84ed13fd274e2988565083e244c2788928912340b445147e5883214cc3f284b710fb1aa409480ec8fcb10649c447d98e4a154480947bf88c6119430c87ad8152353a37fc49d093e03b220fc4190a7212d43d784650d52186405481ec845f16bc117405188a2169c019841f21d201421a0c3410dfd184e308861305511e3621785b7206103fe034846c80a3014407f845100f5014e029878c8f3f015c01890ea8bdb16a42f6478d8062458a380c3c90c3a14a439940b38fb202ca306c2670f19175610e8f8a8b9b10c43064421807e10822e2c53726d916b60ca8a6e8b4b380438a8e42895303446d3423190fa08c471b44298796406c45143498aea224210dc21b0b9a041c34187ac866f042495b433387da14a46b9405d80ba2a4a18fc68b1ce908de10a822b1bb108ce39387250bc60d1c37c420d9bf21b4428d83a7075a147c6d684e306ba132c1998c48840b390c3818e5083c70a2461640018002145423291b708c502ae28a846280fb10ec2218d5c80e301948fa40559c1a10c4711402f805e10cc2188e1e805f381421c8e08800302ac0178d591aba015411b80ab005e35942d380710412168c438886f2096433c549800122d901c602a8237015600bc4e98d64805f015411b802f0af2015411b802f00ae38340198071041201f2038c0570f3e433c03891ed1c8101c602b91af014d00be22185cb00aa08cc104802f1be6169c2f780711ebe168c33885d51c0101c6019807110e100be1028209005e078c2f7844300ae083433886830baa39420f1c05704121c9c39185c1066e1e8482586c50936275a017c2051c2a110c2e58057041210a441988310f4e21d403e8ec9095200bc6bc8e0f1b320c7c0f143198e4e1c942f183570e01081622185cb00ae01541198209040a47146f942058412015411984430b96015c2f791730409029e3938725014d08162e58f5f1e2619c42e240a78bc61bda02ac0ab00aa35442d680571bc21a0c083820480ab16b40558055014e08242e6831910de20648298d4310fe433c1a48d7122b635240318cd90fc90d262d2832d069244dc6a445a58e4e1c9481488931ad10c6605580a700aa16b42e682090f7e0c646b685a50bda274e21d8d5c8f7f1a0c6ae40558b5a274c22180550f7d275e2d3844f2395274e2d6844313a50c6639387230631274e05387270e460c642d68f3f273a082402a888d0b9a44d419685ed0d06389c10389d3006612ac15f938d00e21e824e9c7270e4a385c8148e108f5b17b43d6938c86330c649974891882a444a3f2c32d23d516b62d680a7048202ac6b28de71c46041c8e780331c191e3633b878c8b5b029c12080ab273d15e621e8e22814f02ac053824c86871c9c39286f70df213041968672814f0d0c2d680a7073e146c1d383ad0a3e15e42fb85db0bf20d6c3f289d309b22ffc20b889093a70e7c1d3872513a6105c4eb89dd19e233ac4f1c6d91ca52776392836f19fa341472949d78e4a33b468d8d130dca394a448c89116d1274e39187250eee1de40cf816c91232d041b78b508fcb110421e8e2d0bab2ffc70f4579837216ec1a185ad014e02ac39487270b3e175401984370fca15e41d683a706b60824392889113ae18044fb89f10db6274a4ebc72513ae2774515870d1bde2ffc6f149dd8a36147c37286db13ba282a4ebc3ad074e0d6c28d87250a3e275c4eec4d917fe37ba448c33113c6277436c86728af308246f685d7112218042bc842d1c95224630188911ca60a243458e4a8fcb175421b87270e4a1bdc26a8457121919ce4f490f88bab082439387251bba175c2ea8e170dee) (q (ReplayFast.packedGroup 6 0x24dc4b58853214236fa67ac00104e927261f78be0800f106400384a7139127b603e939e922f0f1c13381849227244c51748d380020ec41cf82748fc71f8c67e88ed0132245c22b89ed11a60afc4d449178d62247420c87e30aba11cc0c98e93122e23b400f80170126024422a8209047a09140d687e30aba11cc0c985910b2e33f433788ed0d62247404c8cf50ea61d9c68287b3083e16ca682cfc31eee21a478b47e38d6216442c487e308ae1154302808f034933f62ae8cf781e611ca67ac4191946156c1fb8d6b08e6105c0c983991d260d6476f4ced8c7a4daa675c5970b124b74232846719b314f431f48d791ae15a2657c3e702a6483a656c41f12a532ae4a0841f1365328e2ad801f004a435c23848dd9946237423e89ec9947120423d88d28f671ecc4a94c5f9d1a10d42218e809893070c0014bbfa1661022479c02d11e52a4e60c9224941705dc5054a2792ae107c51345d584421752537c937083e25d2412c37f1049285e91784168fbf00043ef4a0b8e4a4b0a502c52f0d5e40424ffc3d70c661cfa4fdd315108a12924fcc767051d27de29d87710c6641da4f8c6332299274e3b88854939f40048a149c187c6270241bc37f106d25a61e68968939314ec25e49c58cb61a424e0c3b926324d0a19dc2dd06d61b7419d49bd8c7a02fc82149b9a032060a4b4c2e106fe0c92445c2e106fe21961f88358904741242b44029805214f435a478d87da2f82014c02920260e743a086b591d2128e20f892c805f00bc27f878c8897280c20f894c8053386c01480170896126c251813f1b4116c61f18d728897219470d85b100020e7c1d6844b12d226f419186b512f2130470d80011bae00fc2c884190842207441390cf0f22072410490f91bde08cc76d84e28d6b27fc3928a050b22166c4fc86f713c5112e70d80011bae00fc2d8839f0e4a0eb42c88029003e166c4dc82ef0646112c21784fb08421bdc40e8823104e394c867888b0f221a6482c81c90d6a36cc102816f068a114c6f7820f1ae9112e391878d1c36007c00b8435084e112c72149b9938a270427d89791371270639289cf139216442cd86f713c627024e2c0011bae386c2d887250b2200a400f859b05ea38044e2842f09f6108437b881d1ca6433c82c8db302de0d144338dee938b1c8c4bc89f30d5a27c24bcce1b086238b24b4c0011bae00a400b82ef05f2050c6d048659c36106425a88651c71236642c8ff31f311ac629a86b111b2153c2b7868b0aed1ac6358913e9227107c4af46b18ade153c23989690b2e1644489866f01e61ac43b981a28d6315bc2a784730b22165c489866f01e619040628099125a1ac44af8eed126d25a646c85910b12180c302808f08ad24a629b85510eca15da489c72511b216442c4876d13a6180c302817708ae023c0d148d988aa1f8e04c890c8f1b27cc20f89488c1f409c6ab46078a9a136a0f4c945083e279a09ac3f31bf902660f48099085e16442c481350c0607a421787e31f660264494813483d310cc04c4135887e10e47d140998fc625e41048913047a02647b981e91f6619c4489868b0d1a236409a8fae8b5f15342bb41e98b5e244a04cc9790fc6244c122860f04863c3c11e8209085e1644218803f1eee018c04c8fbd03d21e347fd8fc30c0e3f020f4c43101323ef44b4891281331f8c4bc8913047a10c47bb85d700c6091430782431e1e08244eb89c50faa3b9440c81e910fe026413f832d27323c5a307cf8708623e2209ac60f0269275e1328dde8c0f181c04049c584ca4e6a09ac5d1026926be1fe8c5e92f31f8c217801f002e025a4b4c68d1f65244e4898fa1086a3eea489c43b08623eb246ccfbf08623ec2463d0091151230e2209370913b10cc21f8e84904b0f3496847e38fc62092446c53d0e81219624e891290972374471861d118d20964128e8308623a2a412c43d086e3e823d9c48111da22fa306c701127916ce50f848111c515be2a78470883f107c01d802f8ade00bc21886fe805f00bc2d989d31f6515be20c860d1f6615cc2b7802f0b66148a306c5750ada15c470d8e192025181e43288ee826b018c14481348077181c01d860c8b5f10bc2c885890c0500ee20f87e309ca3ecc104842f0b1210e4219843f1f460914121823d1f0a00147b88063007620d47d3403b8e56165c2c4888d0fc241f42d788a31f4a22a434687990c7e41a4130803a8b5f22343f087b30b5e099433b91d28fc71104461460d883e1834218891d12f215a2306c6070412107c21785910b12007c00b88251f563814701889d10963a0402b84431f46180c41a868d1f4e3e9446c856910b21f146a980a9020618341338f710fc6231a46cc72b0b12166c46c89c5142e065435686c71f5122764128fab083e10bc2c88589003e25a48fe810b1d02110c44e8fa292d320942338619114622a440785691239227623c8602904b181c104841f085e007c21e843b113a3a247da884b23fa08f40868ebb1eea3b8c2eb8824913b107c303889d087610f421789691d0a212c086841f085e1ce42824969883e10bc29885910b12180c41a868d08ce02a46a987c50f9621644558969142e11d440d810b138925a62b2853f08e124a6425810d08f1227621d843d041210bc2c885891f663a0c7d6823d1ee6018c2eb8603106a19c43468fb11f5e0a2444e888c8c0f) (ReplayFast.packedGroup 6 0x4a5493d45d78002375c10e85d710fe1ea4855832d04fe4e646c848dd874e0eb4368835b2195235e10480011bae087c1058d7501fe37ba45fd08919963342430c00704f209d4050906c90bb09541fc92c6909700b410c483787ee3d52403c3a907360c8216ac22104c60b52402c007016e4d123f1cc6f16ad1f6600385bf22d512e600384b921991ece009913a8f2f2ccc66f8b3480530ef43eb4007800e00a448e40178a56381c859853e800f158400b800703591d6e24085688eaf03841ff90648d6b132c7294007800e15bc35a470387fe218235ac01711da069a2b8c5510eb114fe1de89e88a4b0ff43af40178d6a1494014891d000e11c423a855b0aaa031400b896f1446254c5038d3d0a563fbc42b90e11439005e2b8800708ea039406284710ab614fc35a8017137a29bc4898cab1bb634f235ac19b0ae11ac62af851688c30fc4230468586fe423a306c5431e2116ce240859187da4e522c4c3f32065149635a8017000e18cc3b886908a2f1d9c402446186fe031a225c6ab27010c4e20a824e84db4be442c40999e6a0874110820b1ed900961fb875a802f23dc0038313000e09b4231861908ea0314238855b2346005c94e80250052247449191e10a2e139404c89750a520f248d888d681331394499892d0a523af2012c0070ce233ac15988fd003f039423a4017921a005c012800726f2007c00b8029123a16442c488dd0c06317a00fc017004a007c8fe402588ca112c2334017921a026401480170f5e141a00bc017121a02642728029123a49048f080070b660094517895b033614ac23a8975018a3af2012c6190052247429480251152203c486802d013213942928461202614fc2b245b3800e0c4a012c73311460f2449e4017800e005c01280c30625166e13687408b2f150c8794571800e11c42ae8029034914960038e748a2f007c22a84570c02480a01cc7930e6500be1d88cf4805315bc003c0070072247426486352176149429a846525ba00b43ec85170152190401789dd140614bc014402f805e1ac2292c525000e00e448e84c90c6a14d423292dd0c3200b43ec851721761ac4320894512b6257c49b8bbb07c6152c3a788b11fe61ccc296802f1299149601c891d0a6a001c264863508ca068496e45178072067448e44b3800209ca251cf21042639a220fc0e11b7510664038320861b0f3441b430984ca3ad2066cf61042a3cc201cc0072176128c00392411226150c01c864112b614a40668567071e21647f987310e6618643d7936e8543099414540858b4e00fc11084b28073001c85d803908c61ebc04241e9818a3bb2042c0072482244c2928085000e1904513841f129a13c432f878d1281021600386411406197c4d983ed17c213c4513403b997e418201cc0072176186431a8039000e4904320895f12b624f42a185290792197c3998941113e0fb47a04039800e1a1c31a90bb0ac200e401d800724821904517899f0a8614ac04289f308aa13948798be111c60f8c0cd89e6810b11f447688e2807314ac0038687217649043208039145e25d41f78be109ca10e422a89f28073158401d402994de244c830841f1162267c3e2937e800f0a8439280070a7a23ca003c2a10ae2247400387e309ca00a4295841f0b66156c336847311da26cc062905514dd00a62b8891d000e1ecc53782a10ae2247439287e309ca156c3368473018a25041f591590a4a00e2003c029099200a400380850fc6139448e856910b23fcc184936b03d223a4164899e861332b420f860c80530a84042844b0e4a23ca003c2a10e4a1f8c0038419005214042ab8039805a404a014c039000e16242cd851106121b140144309800e0a84042844b258a00e428b83d126fa2f0433682a107ee1c942cb802504be0ed41868309142d112e2cb858919b110660d0808519d500e6150876711d20a8404280070eda1d9c2c4859b0d8a165c31f891d0ea61f8c27286410832112c2b488590f8a00e442586850c3a22fa342c99f1d56256a01cc0390ad2289c42e87970d0a1c2c38184151f2d10660cd82a10eda2474003876717ae02142cb85890c7e1d5c3a987e309ca1064280844b0ad2289c53784e310b2052423387c51fe6438c054838f030a3acc4ad48e992a6107c50f48bf883e24f2003c8bf05421c943f188e9005a001a474c0850b2e162431f87ae917f156c15046ff8be61f544eb40858dfe23b4150866d010922f606280a90221021615088bd123a1bfc49187e309ca19042c885890ab611cc06280850c06043462f89491352259c2959054810b247427285690ab611cc042810d08b1021642e87970bca1a1430c8084917b1bfc15087e30aa223a423946ff8fc61bfc0d688bd0542248c33688bf083e255c95a89b292af0afc49148bf92820afc45f402980523f4a2b8c2a10fc6255c2b88a0a92af15442398ca311d3042c2b890cd0fb10a8649185910b2e19bc67e858911d2153c29a84c908e60a8414f802d20261c8c31f8a6f24ee244a474c8e901ee16442cb866f19fa1f8c2728641123a255c24080f719d615a442b88ad20c233b4537495799d633b448948e98b22165c33787e30c8233f427288bd01ca3bc423984650aaa153c05480bf123a23a4515897112ae0fbc2958be091d323a450889a312be36fc1e3852b26162162474c96b07de2f8429588e892d7))) (q (ReplayFast.packedGroup 6 0x113c000828b0009025610381b080a30144038c51508c900ce28a803308ca014603891f5009f010475240338a2a119401e80530156013c22386830e52146c3928095006601446b4868921864b02028c0011a9a171c0424033807a02ac02784470d0600040198107045a07ac028868921ba373a028c447152a042c00080511b05025622386830002146c12580951b6e3544110810718aa29ac3448df0812b111c2d3868300020ec41d3821518aa1a241528c2d0512373c6b4803f0435013e34180011b7a16a40f182631af202546ee804f1ab21144018821a809f37740008dbd0b52010411f804f1d52362204ac0011b7a078c1318d79040a3564020810f012908160008dbd03d71a0c0f541e3800236f434181e31ab207ae08387b483c707ac0f14127800e01041d6851f037608e407f8069012a0d840938f5c83d70ec41cf800104e6010428d8473017e17aa0f1c0011b7a088434181eb1ab2078c1d883a71912306c34482391c223774152828918e107ae0008dbd08a200c4644885f0d1241f470888710b8e17b20f1c34906f506c671482331bc1029e22283491c6101e61338d7680a700f439187251cea1a2c0294061863e1822029c4150ef100f60008dd700f2390c03088d71b42386c2da81b11c7210cc01e881d219e014c6f7806321f2467426080a71ca5014e02980791c8601840d88e3911ae36840008dd71c3616d4219803d103a433c0f18d75093e147c28a84b70f0a08140f58db30d6a342a0f1c0011bae083c1a98def0466394a0d8c0791c86014c03088d7041200046eb85150a3e082c6f785dd040a452425e8502814f1c9c39285db0ded01864bc80791c86014c3928061098206c46f7823b014e316c4f18c568363001c03c8e4300c21ca43938725085a39342ec81b10b3e27d426087270e4a1bdc4f189ee836300046eb85b71c361bfc724407b854a078a030c0791c86014c0d8807b1c9a174403088330c9608144498dee840b146c28f822280c343e42158def00c21e146d9407b800e06c403c8e4300a600046eb87290e4e146c391851f0bb201ec4c18c592292167c72885a11c36081441590f91bde088e3c2823309c5081601f904b20fa108435981c880f7000403d8dd6836301e472180530002375c628807b847609146f78d7521f200c441987a706324e3203cc4c300a601ec1198def044e00046eb85a90686177c72680791c5901ee1118d75088600046eb80311ca6089c2e585a90bca06c4391872500f637bc43c91290bda081420c8671065a0cc443f86731c921f8432586d90daa41f42c08d1d0c36217a20cc4430002375c01885cb0b521c9420c844d0dba109c8b890d1038d113633986d919e1109e13085e5040a110c0008dd70062172c2d481b10e461b7436b9171105620c483e91d910ea072430d85ed05de3924338906a88331c8c3928d1d0db633ba198c0011bae1ca439387230b7a47543628261093620b470d407b800e110c2e580011bae16a42f2872700f644a42f682050cf619fc72687c11c9101ee22180011bae015c0188875229601ec18cc1071c59088e113831900ce089c26182231c350c66729851b0a3e36cc27184cb063237bc26188688633014c11c84c318a1089e00082211bad088e0008dd7083a47f46bf40538446390c029846d063235d400082271bad088e029846d1c0200046eb83191aea0e7c1d684191c72088c728832305ea11046674223800e109c72983191aea380420c8e390002375c11180310e521c9c2dc83310b3e17748af8dee8663109c72983191aea380420c8e3900a606ec6f7833113a2113470d442780a620e220cce0111d2014c236831900020e7c1d684190646109c667446d9c0211b441c8e530e0e1c3472884191c7111b670080010e4e0e7c3918725075a390c2d287110e1238e472886f925ea160c4334053800e11b40dd83191c0200046eb872907621c9c1cf83ad00a6390c2ee859f0b7216dc9468e51084e392413a82f504ca31ca029c46d1c0200046eb83191aea088c01887270a360e9c39283ad0a3e110c2d485d71b660d7402987a120fa225c42781c88baf00046eb83191aea11b41ab8709044d11b61968e010002375c18c8d75044600c41d38725075a37bc1ad835910fe1f843f3907d229623bc78e8e511c72213c26a81c9211616a472143199c0200046eb83b10a360e9c1d6851f043a0c64032806900ce36441518def1b660d64143832f0f52394c27184cb194d0c6670083190bae23a447180011bae08741cf85150e460eb428f84191ca20c8c479823d08da310c62084bd187d23ce39383a70e4a0eb41ad83590bb64e9220cc0010e4e0e7c39183ad083123a60008dd70e4e1c8c17782f5260a3942471c5d7063200046eb8e01043a0e7c1d384170e4e1c8c1d688e3083316e420c930491c720e47298e0100020e7c1d68e510646238c11e8def0e0e0cc466348e3987230ec1b78c408baf380418c884f0bad219e89184b10641213e0008dd70e460bbc17a82f31ca2213c6d045d79c8600046eb85a91c02087470d803f086a465c0e444c3887638b218cc5d71bde1c9c28d87250a3e26dc71c88e310ce380418c8e530e1a130c68948679c72146c28f91571b65175e71c80011bae38042eb8db311c6017a2ebce011c72175c3f3883110ce238e21c8e2c8f53000439387251852) (q (ReplayFast.packedGroup 6 0x15041d3444f8d5e1292226c49502ba1372223c6ef0dd200f2222cf270f9214fa221c545151910b62a185270f263e62215c25520ca0a8c81087d904e5109e2a8876d07ee1d72212c3bd137214fa210c7c51fe641a48068730883b154429b875d00a21d7a20cc52f026627ea137c6670cc200f2135c26b04de0ed2003c0a1008e001a0a2c14508cd01462ef904d0c2201421d3c5270ac90e3645888b50f8a1f4c1bdc191026f41a409b8d52863f152c18f43538f86227c1a143498a622fb419884288687354c451833181521864857431f87de3fbc4568d3d0e9e0314320914686331534414430f8ab6198423b40778dfa190c37b4007800e01da17cc0071bc908fe0038a1a8477001c8e64237800e358a119c007175d08be0039236844f001c538415b800e056a112c00718b9088e00391ac8437001c966420f800e4582106c0072565081e00392a681e3001c0784205800e482a073c00701cd07fe003925283d7001c8f940d5800e03520f1c00723fd072600391aa838f001c7ef41c5800e477a0d8c0071abd0556003916a828f001c3e04143800e3f62093c0070ca503fe003911681af001c89c40b3800e441203ec0071eb901ee00380d680f3001c8804061800e43d202ec0070d6d014e003874280a3001c0a3403d800e167a015c007005500ce1e68a16803700f40308033003601742f2800104923ab403e403d80c20174028801b0bca00cc01e800107620e9c12482a300f602cc03c8052816700cc00d805d046e30cc019801b00ba08dc3918c350e4a30dc368806100a2139401e80b30e2203442ba8c3081a314a42a18d730aca0e3c65d40b39be6111c6fa407b87620e9c15180010bca092411b84e50e461c941d6835b00f615d403c8c31186e30d46198c290a52440a03cc28700f101ee1d883a7054600042f28249046e139439187251bb237b46c2870b0aea30cc6348c6b18c60fb4146852917c1018602e801b0bca00cc00082490066006c02e8060807314a42a1803880e3011c763405d80361794019800100ba093c038807b2432178473a407b80361794019800100ba093c038851b074e0eb48d0805680e3006c02e807d000e00f4019801b00a21794000805d049e4a2c0dd84e50e521c9c1cf87230e4a0eb462b8c5918b615d462985290a86440c2b28c4710b207f47f9859f103630f4991850680bb01a48fe807080af1c3c1ae81fe80a301ec02b801b0066017470480011b8637dc11285a90e4e1c8c093867922520bbc0288871209641f42108ddf09361b342de82651c65017603d8057003600cc02e85a9024e02cc6f982250b9644a4438886f10ea41f4867914b103e034478e8d991b523564021806f01261e8c0878d788167049c07f82210b9616a42f79129061e3554438886f1b2a02cc86784a8824f1c9c28d87250a3e225c11840ff844a1c542d4912910e2412c44d40b38236010c0aa405d800e06ec0008db91b7a1c542d385cb000a08ac2d1838d061e21bc6bb8d93219e011c068805d1b46360c050807680f70dec00d4061846e2bb202bc0330002006c2f28249046e0dec57640519bee0bd471a401b8036014401e80330a2a015c02fc5b708c5015e00380010e521c9c02b859f0bba017c123860880bf17dc03040578b26426202ac00100aa36e46e882f71b2501566ce82f505f2365201bc68b0c1100c6346863e803700cc000839f075a00c400d824900d2015401b832123fa00046e583b1073e35ec139826315fd00de02a80310002006c12480691b9637e410e80430002372c049810d021e363c6bd803704c602cc0e240558062000400d824900d2372c6fc821d05e6366c7068055008600046e58093021e10746bd401b806200046e58df9043a383402a8057187a0bd41798e3f1b36010c9c78dad012e01a400d8de680af01540188001073e0eb41908043012e01a402f40318002372c6fc821d073e0eb46b2824f00620c8c71f82f50af230f2018c0011b963594018824f1bf208744f680571306017c70685b51c4213dc6cd8d7b00f63904269820c80f7001c0008dcb00621ca439385e30b3e16f41178e3a80bf00046e58df9043a0ec41d38de711ba39041a185df00f638f200dc0430002372c00d8143096238c4219805e814f000411082151b6d0256867842480ab08fc02a40858442082c6f340798876362a029cde708763782027c001009e01e46e6404f84ca098c6be403380a600040198dcb1c4638342da804f04c202146b28449020e087c3cf408587620e7c000827304c2372c2da803f024e379c10581c70faa10c42f9404f80a600cc7068e23007a029c0298033015600f404a83490002372c10f8d650412082c6f380ff1b3601a470683b1074e145428f8e31096e127c64282c504c60ab40428d7b19661a2402782a8812b014c0198e0d0002372c2da803f015600f439385150e46147c1a48e31012a226c413879103920bbc3638e3f096a127417787270e461b346888e3f0d5a343a04ac0531c6200046e585b5007e1454391851f0b7a44bc71f9169093a209c3c881c92112343a042ce310e521454391851f0c7e47548978e3f093a3432019c0ab007a000401980051c0a088404a8e250b8e19ec11f8084812b381400080050e521c8c392868900a2357422781b104c24ccc8ea827f1c4e226c40e904b103221c425580948363) (ReplayFast.packedGroup 6 0x3141ed874f081a044a0ffc3f311f5044e14682891dc1029e16e933711e9016e27f88508063016c0188027002a04f405380fb8b16167439186c70a2a147c72884bd01f5029e0138015027a162c2ce87230d8e105402a89008063044c02d839f0e4616642c581bf0372029c1c29243082e0c8c19080310d5204a40f6804f133a03b449d40a78226016c1cf85150e4616642c580a7082e00c423140a78226164c2c5860500b60dfc05381ff133606ec0de82c3055a237c4d682a3054a1a1c085804e83ff016c0ff8725126107fe2ce87250b261be42c58605037606e40ff8def0416375a0ffc7230b32162c0dd81bd03721a2c01882a503fe373c6db8dd305121b6c4d241ff8376082c6f68de90db609944c840a786fe029c4c3411380b60e7c391808503fe08c41bf8112846326240df81b906460c84354812901da24e20ffc385269d044e4c3872513160e7c39185930b3a06fc0dc86f913021b6c0538e4106460c8489584b10461029e4c0859d0e4a164c37c898b0db610547294085837606e405380851b95016e0de81bf00b60f44963405b80b6044c0de81bf081e07fa02dc11304c6016c1e6899d0b16167436382a9079a263c49d81b9082603b47ce8f6702524e2a02dc11300b6098e0de81bf03ff0ed40f690cc80b7104c089805b03da06e4133830883db0054011810f0185044e089840f079a490c13188f08227044c02d858b037606f42ce81bf03720ed420b914111e20e1436381b91baa393c13282a8822706f40df8413076a10540dc81bb2282490c47840fb812228944e586af140102460ff89bb0d56271a02dc02d2046024402d409781c20a8a02dc3cd0376005400e81b903da08242078413013224042be8113021a043c04b842f08a6128c0138015027a16b40dd81b9000a3b347778f211d4e3ccc79b828700b600d424f80fa8227082400a81b9118a044c0e185a5119e0da479e457d879a07b4131c901081e098a251c377124d098e0dd81b90b5a128c10882291ccd07fe35686b313f907b60ff88f1079a162c2ce84130d8e239c495826303da246a131c1a1117507b60dc857d118a17bc0f682631ecd15f6047819b1216249c13888eb09ea151439641ff837606e42be88f0812300b481181ff11e202440dd81b90afb103c123409181ee005400e80910afa103c9a7457d879a06e42be8105000a098c47a457d848a082400a802301ee030c2cc858b003a009c0dc8093027a10bc30084530c7e3ae47588eb71d8215f475045f3837a06fc1e792c68bdf237c47086ad119917b631e83d7174d175e1fa83d120451746480813311cd171e0dd801d004e06fc0b592ed02dd16d616382d3133116be0dd81bf1ea116b60e188f48b530e4c98943438f8a3fcc1a145a787ba0f7c4d245a5837606fc43245a387c20f8c4bb459f8a8e3f2c1c988b08b0314cc2d74579802a008c6a280c28a3724041b3890685f3164c0dd859d037e0d641af83fd0ded0aa64cd898f0d5a2672138c92712021ab4495422b8de61e920ffc2c3037606f416682b705a2264c4c6899907e646420f5c1c9212d05ee32e876081d707bc84740719cae395472e81031d3901260bc817b0056174c88d402f805a00ba023c51d0a4213642ba919a805f00bc1f98255079a408c80380eb00920fcc1e6804701d609c419382551a6a16f403881b101e6042c08c41b185520554151407181d6011c1f983cd082e01c40d88271249506c61f98071005e401c5d9831a80e303ac1f9802f200e0f34811825500e201267f481d700920be2038c0eb07e609541e68d35005e408c0239221082e09c419385bd017e02e4060862b044e06c40f58ec502aa07fc2ec939708b204d404c80e70b5a01c42ba811a81d700bc10c83f3200e09541e6901704e60754115822f01d6421a185d39110b108ae1e6825504e60fcc01784110b7e34d48118225221e01b42c4404784aa00bc1e683f3008e4834963404784aa011c7f483cd07e600bc185919f076901c60388bf0808f18ec023411b9186227472c40ab8156046c11582291cd9046e0558f39045a39a2055c21d1a5901c662d8c59237a2eb2023c3f3005e00b480383cd2046011c17c402f879a0eb4391872700020c8c038802f0b7a1b141e683ad00020c841f983b100e209cc6958323005e16f409486a9082e006c39487270e461c942588139036216040308777033e02ac08d80ed12e649dc516411b926a49dc4ae40ab807a176422a40718e520eb41e6800106461c8c1f9841700e21dd48ea80aa80e30f341d6800106420c8c1d887270a2a0fcc08d807105520a8c0a3846282370f34391872507e6105c3bb83cd075a0004190812906461c9c391811b008604ec362928d0b7a4a2c12785a482370fcc1e68579075a0004190812906461c9c28d87230b3e04e408d81a50d8a066494685bd009e168c14f868e8b47092404c85a28b3f0fcc1e684170af20ec42d381a50b521a24027859e8b530aa486280e68b4f0f341d6800106420c8c361813e8b4b013c2d1cc21184630747db8ba48b3f0004394872700c2049c3458249013225ea2c0c001076200bc1398689036115e61f983cd082e068428d87230e4a3f9c3bb44f785c2212c3938001005e051c19144d389d249e2261c7f3031d12de12e86168957254423a81490c8233e2254c5b920a11276028875c88db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd941b68211043a2e9c04c89d90d1a3cc2131c3d9228507a60dd81bd054a0a8c32081e88443082c1108f7e83530f5c4f8419787e617ca07ac2ad01ee1c8c1b883d701ea408c2f981a881eb065c1b883d703720f6c07a828908160fcc607846881eb127c1ff826301ea279415d89aa84c70dc41eb8633174d065e1b883d704c60ab494440f585a60afc4d34023803a008c0cb80f4896311740ca44258a5e04cc1ba8424893f0ab49394469924224c447d91d111d50ab61568f0906e10ab607b84690af20ab20ffc5ed03fd11a607b876f055a005401185ed01850ab60de81b9055a07fc1eb8272855b06f40dc83d104e600c2144c1770e46175a042c3cf041206ec2c483f3174e17cc79680848123024447341af855a06bc1444329924e0dbc4824289851212c20d7c92b035e239c2c58015004e1674194892b055a09c447343318152413a156c1af11ce162c00a80270b3a0ab4363813d1fea0246048892a855b239c0d78365077a0cc449588eb124e0f848a190a903da204c48886a905590cc647383651256067445d82c711ea0f4c198826312610dee354851a86531b1c09e8ff501210be62978424855b1f142be427187a6127a0d7c92b11ce0ca40d78469035e24840ce82d3117506be013801d02d60ef40d78927122a23ac1f08549055a09c48a190a909860bbc4088813029a05447f787c506f50ab6493836506de0be448242718a620ef415688ab04e21cc2156c3bd0f36450c475409181220ab407640eb870203aa258c8f5058223c224fc1bf03721116191887d06410cc61f183bd037e06e429881ed23ce1092194c8e70662249c2ce85930dee06ec19483650b8e0d7a194c93107c60ca42228a0c865324c41f1859d0b261bdc1de81bb037e06e429883dd03da109435486ad025226fc194839707a64d7c4ca82c7033a23521eec3e308890cc647383bd037e06e41988a2d141e278451484b107ba00a40f6881110261aa43568fef0f8a27348bf906912ee04a419483d3134245d40ce88e486630f8c269853f1022204c45687c5093e3c9c50684290662354a269c92706ca06e41b7837913be27544c086d90b3e0a22258c9e106de28a224fca091cc6276a234c7691acd10162a890b487b320447f788ad04950e1e1b383bf23521cc21b4c52906330efc1ba89cf10350c5682390e0861313b487140fb81f6249a0f6d2df081103ee07d86a905120d94018858b0b3a07b43638381120e24ac48288e717764b7c988426382ee0da20f6c30905120c541c081ed07b200c40d389151202270449883fd0eca4894131431583da0c241ec80fb051200c42d683870d8223ac482891512220a360a984d283db0c241ec872301f60a241b28031034e07b42348381062a00b481180310632100414643198b5a06ec18c41ed80620f6414480fb034e1534184872306ca164c0dd801d004e167439d87650aea168c0f6838102d21be426e852120460c6620288e7077a10244088fef115a24c4475824b9a7a479483041ed87b20c24018828901f6069c3b285a30aea153429b87230d520d942c581bb0b3a06e425886cb0812123440a87950632092c0f690cd0a450c662f287170da20c62234c58b0b3a160436543d98062241c24f8509051b0a3447a43bb863e204207dc3710ae603ec45d819d123503ee07d87230ae605dc1ec83d520460f6c0df81b9065204a41b482890702249c184836508d20eec20488130f8a15ac47343d9851200c41c383090962249c2b0857305120d9401881ad0a120f642d3851501c636ea2d3c52b12760abc49f4515a1c224521ecc8630f3610241ef88fa81f715842b98177051200c400a80270a2a0e1c09e83d907f60da4811877b01f514562b980310ac206b4284892706120a241b283810b4e2eec0bb84091022205c456880f0ba2250c4ac85151c8a14a44ae90e10e4a17244a745d191ea102440987c50ba210a449545d18a56245a2dac4f1074d16b61f083dd12c915ce184828906ca00c447a88eb07760f848a1881110261f142da81a711ce15cc2e8892b085216b46a945d18eca0c7c49845b591ea0eec475914310261f141f08031034e239c29a85b5125614c448b84288b6b00c439e863104c516b630c91768b0313e42c045a58a5215922bed0690a3704a47fa4515929642a44ac4509837606f41ff809689630ee41dd898e8947150c3a7449f86e222ea0bfc0af02fd11a64c8893b13420f741de86db08121094408850926010e7e00d85c886e30c2416388f486d31c942019022861300c448342ad8ba22442154c401037606f48c842898512490c9a780311216023c30081fe8513490c144934e851b0abc47d4289802a00742178093021a043c2c9858b0c0611d4778868708d1098e4908907059223d20ffc1ff0b6a231416488da83ff23444f282cb1325029e28d8904806300c41fb89310062029c1f981ff070a23c447d82ad11e908c60dd81b9135a25f436d83711ede082c79d41ff837200c41cb80a7037e0c8409483230d5207fc1fa83db046223ac2a58263144a03b44aa42638db61d344588ff3125623d447383c91ff908c605381b900620e5c0df83210646005401386c1027d07fe01883f11209029e01883f511d6029c01883f71261029e01881ff00620fc4118890507b624043908175014d08c62a5803107b606ec45887cf0322) (ReplayFast.packedGroup 6 0x7a236bc76502e11b563b98d448d9b4aac301437b9fe61f14834837b0fd111a62a684688d8f0c7c1a946bd80361ade2e485d30461131e2638f488d6b153c67b46a7a0c234f4320923c8d0b0e941ce802288331abc20c467f8f8a481233cc7af0c321eb485c4653a53a192e34584548c871ccc30bc6190f5d17ce06284728bdf12ac2f6c0c503221f4c45a91db2539175e1df91428bab144c42845d18cda451a2e3c3cd21ed093e0e785fd049d170635d803c8b5f3d1c10645ad839649ea2d3c3f9214d168e1e5846e8b3f189c01e459d86de0dac596459996720d9c5ad459399aa338469086b31a71162e1fc8383214d15f61f88f0b216e07bc1d486d114320a922bcc3e3077e497c29484090e1a1c4c7518202802b0fdc1e8853d002915ce07082a68ad7120487641af965e2ae40998b60802b00540d741e9802a07a20ffc01503fd087600a821c885700542154007802a001a0f5c01503d509be00a826e888f00542234051802a0142011c0150045147600a88608a370054402423f802a08fa11bc015046d08ce00a8232858300548e1415b802a056a142c0150509089600a822484470054111421b802a086a107c015041d083600a820c840f005410340f1802a03c2102c0150409039e00a80e6839300540e441c7802a071a0a1c0150285049e00a812681ff005407f40d7802a035a059c015016501f600a807c80f7005403d405d802a0172029c01500a500f600a803c8057005401540fb967e2c041578b168063038c0d64015802a146c0184015920e03ec160801481f723c407d851b84c2005228bcc191acd145630c8d4e8a130e9428e875e89ef151424f44dd880e29e2269cfef06a512ee32d9248893f12049c9449d9d4648ea234c48d09f21372205c3ff01210d4629e874484033d0c1008758845f0754117404580d201142e087de86970d441a583b4813f016404f878887b30b9c83c43b78a3242e492d906286fb123c84243718a26449c778888109b50cb61fc911b04aa0a8c0fd841d20ca0dc4205864107b21fac01683b5079e0cb40ce837d15f62ab457c8aeb15ce2bcc1c6c3e30a8633121bed067065b0fe488d8255054607ec205841d005a0ed41e787eb15d60e341fc911b04aa0f643f583b715f23da412a87eb155a0fe488d8255054641941b881fb081619043f5846907c20cb467c90610fea22d49a887c310221f4c4bf8d5320d214fc69e809f022a00d41be8059214911a612a87eb15f50ede12a87eb15910e361fc911b04aa0a8c0fd840b083a00b41da83b720ca0dc41ec87eb08d20e345fa8b9917d61ab41ba81ed07c63da45fb438d87f2446c12a82a303f6102c20e802d076a0edc83283710c820f643f583e11ed2127424f8c4512fe2ea42a5874f19f21fd429888b50f86227c0c187d31aae045469e80590719127e1f086ad06ea450c0f6881119322eda24ecc4318da4b3c9ab446987f2446c12a82a303f6102c20e802d076a0f3c832837107b21fac5f78c4d18762eac9938f69189d11362ea80048857056c705441d87f21c9c469872920ca0954151863b00c1102e1fc839905ce0ba403e842a87b30fe412a82a303f61c8c1eb83d900fa05e499443d987ae1c8c1fc8255005a424c215437187a613da1b6c375010909ae000826a851b0f9c146433d82662812194c17724dd0c461d0932a819f034c067405b8a66016a179c687206d0bc62ac844c855b0f3c981417b880205ea154c3f10d090a2e29e86bc83c70e8c0f1428987f20cf2142c3fb2691033e2f080ce846f083c11b42818b6e4baa138c5b71ab5098e0008310840f0ff410341e38762078a118c1b30b9108762ab84470eb907fe2ab81e987a20fdc0d741bf85d21a9a0dec47d090231520ddc48d037313ec74941af8ece127428b41978aaa499a09ecef5214248ea07ac763248d029e4078ef4810b2efc2b240238eca107200ec0bf24a1005647a85990b2606ec0de81bf0372005400e83cf174e09cc01680a7010a03d431980910cde102c1f8840d027a065c0858022832f044c77582871f0504f61e7802d014e06f40dc82730b2616744da88c9134a043c92186f90461029e0de81bf0e4a0fdc1da4085925606f40dc83cf04e602a45d386191a9e239a00ec01511ea06f40dc801d174e09dc7f483d7120e2404054808505760f7c05f88e711c214c45f6837511bd021647389b10a62354c3e588ab103626b200ec01511ea241c00e808481231c8c8f1408591f60af4490401d91f618cc49583df11ce0ef40b98619037606e438f88a30852227c45483650f3209c4834890105e20bcc16b8281050a3cc43448f2a802b005447a890704fe065c00d842f010a06ec0dc82831b6e0a2c6ee401591ea005420381b9003a0f5c4f881fe803b005420381af0359005647381b9077a005400e80912286204c1c985ed1255024628489610bda0ef40dc81bd0a1225cc2d48965004f0fe49ad401d877a14240dc82cf03d225b40d482a912e6168c1c98ed4802b142400a88f103d223aa00ac3650a12101c2c581bb002a007401381bf2486023c00d821d014e04f442e85af223e0f5c048912302d6135425d421d837e0f4c42e832883d33da40f482cf03720874510895d228606a44098393145908760dd81b906da084410e837313c236dc6da8219139907a616781bb037207a4131839707f2)) (q (ReplayFast.packedGroup 6 0x25544b2c40d041a1254271917d08e10d2e035819321824aa41a5868d0499147e12784b11d2624c428f85f7128643024b0c88109be351c12685db11f5257e5588d53164d25762ac852292b7003c0e68951062617741234959849a4aac47d4955801e07344aa4957875209641ae86ed007906fe24981be92ab0c4c12385f920e524e606080b91271254e320847482bf057c1ec4951a0e623ea0dfc6ed037d23ee12688fb048d01e603c851c929f137c249910891cb125403c851e842323941148210929b2334773494b8e4e2354469494996e62e3c59b93531581248e46a8922928b4d644c240fd857e03f24a1c06d00ca09324a0c1cd049124fe6dd81a489431f3c7f787c51fe6215c250493d8326069249dcbb5126924e60d2840d0e2d24de0e591fb202d13be2b084ef057e4e1a081d0751e861ec207ecc2f186a3e6461340f981f2397c0818e9e81f303f407c8e5a89df2c742778b1a84230844739493595ca110c564427984f216fc13942139ef6084c748493390522352474d0570cde2354474451f8a3e4b241da493189264b24496d22d007924ae2fe91be924f0f141e18bce924b0f2c458914f1169248e1e9900e9243294452a491d91e203c248dc51308c5245e2aa8915841e11c2489c0c111e524461e99186921b1b0c50a490b8a1a16d2483c66704de23548e449058a7a08ca480ceaf09e2231a47ec6f309bd1b2e1eb851309261d04365904c91f716ec301440b84aa102a347c5fd0d1d20e642c88630f3620e247ac8f5154123de060846691eb295c5459353155123ce102889a91e305e4979489b913602e401548eb9c26290a197cf77065e3e22474c25904f1239e1f0915291cb39ec1098f6a91c72a24525459991c61664472416782ce057c01548e596960dd459548d781a6235a43dc27904ee095c0eb81d5007a03fc43d48e38b322cfa470c2bf16b1237e36d8a4a91bb0f8c42b8e2f10c5236e5448fda91a32344521459d954a2a1c2168a9c8b3316742cc48d785c20d8a46ac63b0c5600f244dc89b005523462788a4a919f14a42938a9e919b040407c8ebe84770b8437a823a91931aac25248c584c609ca461cf9916f1227644e820491770b4c5c8489d892a3a4a44dc07920f5225e15d82d31645224e900820490ff13944a8487b8926138a43cc49320b921d61dc92808d9718e43654871972a13c45bc486f8aaa436a434c2bb16511ace35686b316e9219e38a889e90cb0e149744597882235142bdc15908221dcc5bd8a4502b210443b387710af62af45848865090234bc2bf859690cb43b4430c543170515ee0ac84150af600bc20684110ee60f440d2919b04aa1c8c1da8861105249ac9988e6b20092186983831a8af729140ac84110ee215ea42fc8071e2a0c9a08ec1cb202e09dc39b91fa8043008408e8ed290bb049c34847f78bea1a4a0accb5508221fdc0d68f0902b11f9e5bf83751665048609082a284371a7410d41598fce2912006c15922660032427c6a1024612623fbca450fee2d52314c6390c5200f2425d2e5005116a61b785a890730efc3e8914290670f0c0c248318b0e2492416c61908d520ae35284988fc31dac846479d88022a4a38ec7c51fd511f623e90ec8d3317a41bb871c8c9b0f243d444438a8a1e742214411970229143ef87e1077e1a645c183e305762c7c3268ad9063e1f0c408840905a60b345be8af10fce18d481d8abd168a354c1b380a908222cca326c7e705a6193234cca450d3210143fbc2d316f91a6652282bb163d0c1e34c83068c9b49c45be43078c9a0c1c3fb48298e4e424a310c62110f61fda413c1c91ad5207e69886ab1a3d1f863ef8a4516aa1f8440b8b7d157a207c55e819f15b246f43c88b82903f459458447e196aa1f7c5228b1f157a1f840cf8ad901924b2c5c184d31a791f86522857b8fc22c7a0b5c57b02d520761c1933d07323c2a40bc65f0add20560828e9e900b1da491246cd8b6e1b323efc7df034a29145aa82d316fa0aec58f92710fcf0b1c58447df96f606945228b810fce1f7c55e923516fa45948338b088fcf1f9c3ef480390b21fce3e28ff30537354c14d88a280ef34d403b47e7948a2c7c96587e1857e2df23efcb8317022af42a18b7f07961ea433c8b6e8f8314ac5ee44bb818a12ea3ded02b10b11e261bf8788831b07bc0c647b58c8216220c6c9af018a06323d6c2b1163d1cd61eb8022888b1b0439a82051b8105be1e981cb05c21112090c12102dd1ea675990470b691e9e0908135062205be037816e8f4718cc9b547a18b461e7e33b8bf28f27016406587818f8a1e022d2c81110ae227c20485a50e2629a23c8c76d02e11e061e5853120d2061408a80350f010cd61f7872102ea3fbc456833505ad1e261e682e11e1a1d6a3c3c2e1070248e23c2c5310f86227c48b88a28ebb1ab402c901d01da22a408a812f0f3205646a987870f791d6e3e788b11e924b64368814908c11d660548bec8dcf14ec3734031806236ea3a7c6f308c11d36330821c8e8717ec34a473d877a054c2a484c28e770b741b588028e5b12342af84e28e0b1c143984715915a1c5238bc55901fe0662003c48d0e72418c00390b88e2b1d3c388c641253901463a980508e1b13ec82e423181ca08c2384c64101ca1ec218ac529062a206a383c80f0eb507a629d81e88dff156c00a46fd8ab6) (q (ReplayFast.packedGroup 6 0x72c2ed831b008e4b6a083c55712b103e6116821f1ec1022e12a81fd12960d0202bc08b00ae03cc08c40578116015c4a2811880af29e4045813500ae0ab411c84a4819f193c288408b8116015c53c8561019e03e494b873881f30f3c2ac80f900ca24f494e83370be2119413b85130c76138c25f85df20b623a207cc3f50ab2066444283d8819f0464045805714f215840de863511a60f3c1fa84170ab205dc07c8e970b921a540c980cf039e10bc035934b060a041c109820a820f041c73c8e6f0b9a3a22105cfcd000a0a847d541cf8a0e246c26d41bd80ae022c0de842f253a033c0e78213020e4af473c88a1041616ec73741cf95ea12047bd82bf050506f61a58177003617240de831281f315640cc80f902ba058c489408b8e7229e402b856105e2069494e8555079e4cf46a283f510ca22040dd81410d92073c25f836309c640a482b808b0c6a4d34102436382ee4a7424a8931040a17640468458839f18ec0e785ff0b850bc639c8a7900ae15841b18e97034a24f42aa82f1221a177c4a543638ac2006c2aa805714f2466c76783cf1a8a2194189848112910c4e2b0850709de3f12178c55523363b3c28383cf267a220428f84bf0c760c4a174c6930d2216dc178910c82870f3c1fa841726961a4c3488f630b6e17d417882e902850bc637686f505e10c5e28e84de860b0754182831720f20812069c6110bb21a1c337406b87e2034c79685fb11a6083c03586ed05d30ba41b1451f9102147c28384931d25147e2aa902911024432288c3f7043914361c29154897f0fdc3a644b187e220a2252c9c3020e040472f43d9919a20544a642f585ea3be202bca7900ae0ec612a83cf0ac206944a28e0b02c6057469b88f286b307ec09a434b85a20adc591432f8e461b9a178c33f12590bae37982a884772ab457c8eaf15dd08462db931c81fb14442314079897e17c419340718aae497202bc07100f229e41e78561047603f439c8065256e17c402b83b104e5015e032840d082a0f3c8cd833705e217c4035845304e602641d4805681fb08ec03c873900ca03f419b85f124a103f603c82eb01fa08ec39c8a7900e201e42b087770e46084422982f180ca10348cd806b066e17c494e84df215a09da108c07100f2084422a40fd84761ce40328a79081a10542aa807100f21c943b380fd255618142db85bb066e09da07ec065097e29e41e78561233601ac19b85f1037609cc22a880715ea139407e8568847701c41a5823a80d7064c035423b85e208ec39c8a79081a10542aa80790ac21dac1978e71255618142db929d08c61d4c49e851309c508ee038823b0697309494e423b84760bc639c85610eee1c8c2aa8d810a7a03044788205034908462728210847729e403c876b04760bae2408af4847701e453c8767176a24d453c87670ed61ce4206841500e2155403c819303762bd422b845909ca4aac302856904e203f642c8ff301f901c6676807080d700441e7888124fe01ac2e392a9222a3c92108c56910ae22b457a8ae50c1a2bea038c56100f201c404d82110eee04642b084b1003605dc0c9863511ee172410281410a0e08ec1ec907905d6182c1784295a5324432108ca7900f2026c3b3807900e20cbc53c876b0c1208440de84151ce1084603c8071065e29e420a8295042224ea197c0d3262d0a5620a819301de0a5410880d31e890a562b08d01065e23f40818294865f05dc00d85c90a0d0a5647e8f17065e2ba20f2cdbb24d21c5a038c079013601c453c8561127101e62b081a50ac21ce403c80c514f21034903855903260d2c2d681cd0013023453c87710ed615641e7820d0ca6125417383d909ca13ec2718359025205045eb86d10dda1bd40f28235090608dc0a182750d521a3c23382510c8202a4004854321fe1d22004cbd70a3e0a54286856510ae21643f787c503022f645f48bc300121ea214ac295030203b43e38fe51a510a565ec8be91786129441f88430fde229495882948a3f35040768be6839b019404981cd008209dc317851e8b5b29e41a58739032615642b0807900ca103490386f90c0202342ac820d0ca6125427d84e3222216b449581410116245a37cc093039a010413b868d24f644321a5c739032629e42b0919b00f2103490383cf069618e620d820d05ce487c91683592582468a20dc1cd008209cc13b83a9243e0d643bb81f70c72255a1a5c0790ac229e490387390ab2064c140808d12c90a060328093039a010413b828106964444886434b928240c4886424f8aaa093c8cd801b0696147a03cc5610e72106c03c451fa21a1bb437a8236883706940dcd19b091a064c0dc839e80f31ce453c92070ac201e2176d36112a24454860858f202e0bb203cc3cf2336055431a88d3269a106c1a581a50a3e18044a1915500f205041ec451f8a0e0f3c0aa863511a6466c20d834b269a093c11d441b82aa147c2838601083605f4126451f9102055431a934d049e466c20683cf0476147a28ec4930df108ee07788f30962245c1788141011505560d2851d02aa08ea28ec23b0a0e06940b288fd0eee18f4189d34d113908ee0d289550a0e25820aad19b02ca156420680ef02aa083424a83d91d26138c0a08bff0dda4554138823a82ab05942ac840d079e004c0e68313048e17e42ff89570a3a20a4314815524ba1dda4aac8810ab2) (ReplayFast.packedGroup 6 0xfac0c8818f0aca031415042d9961e13c458342a1829221fa14ac19b15c10a1e56f84f515a90a0e2f0921883b31b0c09d81d8841b0fdc379807105d60dfc06386672431057e0b2815f04190a0658d84f51649093e56e82498aaa307a11fc0b323f108e61588b12846f0fb4566400b80162da42788b6084532c742788b24800f13ec003421387ce1cf2055c4150155033e3b580ce841712fc81c420589ce11b2100c3f10b8d011611a804483db1c9c1be41cf8772249a0e6c0090b2d06f60328336837309543f540eb87f203aa0ccc3bd03d905f61f084c280930e9402441578a7608fa0aacb8d1ace2e520a1c529077e0212089c8b10f9e041e830922b1a79040e15d87b881ff0abc58640d185662c0a04ac3d3037101e61ea86bf0e7d01b61438f7c80d70af45604069961e39145804057849220bc126400994f20ec4004401182ca1bcc39640098ac229e40088009012a03fc034830d00da27dc246805725aa040c51c8a4d0a5201ac2728a4f10de28ca035ca4f01a201ac03c40ff812a01a453c80110012015c96a8a4f01fe06649b240ff80ae004453c800913ee01a496a8095149e49b4532848d079e159442b8859115a3fcc0ab814302aa0fbc8ac80ff018a0fc499e81cf0225025653c8069012a0c342ac8009020e06ec4408472812b01a453c80110ab2002424692d5012a13ec0dd905d02ca22041b88475096a195c99f409594f2004403492d500ae1564004926d079e0fd420b817713ee158404a8165149e4d942a1856510b23fcc0aa83ed17c21904174409594f2004403492d500ae49b452793650127292c8818a3c80d305f404a800914f200442aa845d00d213ec325847080d34a4c04d81cb070a084c049806908f209220dccff3037905f604a800914f2004422e817d09f6194a0bec3f50136072c1c282130b5e058c04940958012015c0088a79012a1dac527926d02fa066686f8a3282fb015c0088a7926ca00244fb876b012a293c532856510ae21644568ff302ae19040a183ef245245620aaca7d14fe420c53a414394c2296c8418a6281ff29942b28a4f10b21e3c7f988df151e2a048418a90812b002407f81650376158453c83cf002200242ac80ff082a050c6dd816500ae27dc3b58a4f24da4d9414a835f0da21e3c04a8a7d14fe1ab453a414382ca06ec6dd81650ab207341274107801205dc1cf40ff81fe015c53c80110ed6293c068926d17c235cc3688009091a1c3432085610ab211d40c9910c81ff004402b84e50ca64d92035d15917c20314089400980ae29e4004926d00d60c344688201149e03443888be081a30fa40aa406b8ac206942b08009040229e400880570ab2050447588d101a218cc365806b0a0e03fc0b284da81ff015c2b08a79002200240a088d111d60804068863313fe01ac28386cb0ab24cd426c406b879e0fd420b919b249e0e240b2893f028601ac34a40d191ea1b24083859c80f329848818a5c801301e453c8057002223443b888cf040229942b28857115a00240689297149e254c0ab40d181a21174008407994f20fd42ac817701a20024008877100ae0f3c20a8a3502fa1a3413888d300f2485c2548bb30d8a48b41da849304ae138c43d8d2b01fd01e653c80110012034420a83f50ab201e422e417d94f210541fa801108ba4a8c2ac8199037205f203cd27d00f1034653c80110ee2015c5258a890d9200241008561082a28d410288eb028203442838efb08a608a47304009801204620abcbe120c20fb452c40d191a2233c52786c9149623ac0a08a891df63bfc38580958f1e034453f400994f2004410087710ac2082c2838601046e10bc2ac82090ce2015c20382610982105404a845d011a00240ab911108ea2204449400994f20fd400881651b76031400440958d92292c475814115123bfc16c85cb012a1fc211bc42f14f2015c260820911a2233c20a82490396293c3648a4b11d6050454491030ce63bda105ca790ee2015c20a82050396117410580690ca6024c109c043100e4a0a105c05714f21dc4102845d082a082c495868d0bee08dc24992571222010485e8e92840b2344102420b91a2105412481cb040b1b2452588eb02822a2477e420194f24b2c00841e58aae1b8410041cf882e040c2aa91a5068a138a008c057002228e415c8a48837b3c8c38e41b99b764a140f2417d90420262008c057002228d20aac3ed14ed011e322878c80231ce453c83cf00224cf40aa88810376011a0aac17d0ac229e4008805700da1ce40a088eb02aa1b2c2aa83cf267a22042719287266a166a0bec56114f2004403680570e4a466c95a85c9028223ac0aac6c91496041e5448f06808f00446a28057003629e42b0919b00da17249b285610a0e011a036c3cf10c9011e52586c911b5004653c85610e7200440d283cf07e20e0c023919b032618e2023c06d03490046008873914f215840d28047273202342ac929d040a45f49004047882a4a740be917d008e091c000815480db105408340118e7229e42b0806d037200442f5801b0706466c0aac5c902a906e61e783f10706064c08380650836024a083c1b902a901b639c806d14f2158420a939925261564140406d80361ce453c83cf0ac21054206895b020e01b46a389510f061774176850d0ab2064c47284e2820f103420a801b020e091c12688fb0eee)))) (q (q (ReplayFast.packedGroup 6 0x234210dd0f317c2191452441bb87da150c17441658b92006c003c0070375045e10d852b02ca045c208848b0a822e5c1e584a51b7e21643e28ff31aa61ccc054861921222de43d48b94843715740bb87a30435122e1f687210ce214ac0b9841109160f2c2528dbf17c21e3c01c88590c8e192436f8620894b19e467f448b882214ac245878f0db22e4a245c4ed1725045e2ae817704c2086c2088541022e2e5c33c873d09ce2de208bc1770aba098410d841108be122c67f83ed0e42094c1e3852b02e636fc5f0878f0072215c42c88630c8e1b9430f82d70f8a1f9425281170305122e20885411cee1c6222fc1770aba0b7e386847082cb15742ee81770012086c38e873705be0b64589852b0a861e3c88186d108be0f2c3d48c7902ca31fa22fcc8302ca31f216fc73702ee157438e800904360b7c5cb8a4f261a2de216fc253078e130429581730e42150c1f6872d17c21e3c881856521e6191c369885710b20b5c3e28185030602b42e6878b05be117c287848b0f52293239bc73717291cf68798a4e8e6f05dc2ae871d00120fb458785430e5a43cc525472d8a862344174c2e921f51c76386929c8c433fcc3f287310b56188238cd0f31499106e276841a8e2f0af459b448387aa120a38ac4ed163d0a4e7a3813902460a4a386c65703da035c3d7470b89da2af2382c36f16911be62af88c08ddb13b4373ccff0cf22e02371c0e30e711b761648aae8d7f1c9429c86b08c5311ec5b5425784ae41ea2eec8ed09b917360b9811705ae1c8438f8b9689071b0442a92e70ef9117636c8d72843714f41ea924726764b9c22e821b05c701048924259817e416a0fcc65d0d25047669d81ed11a9020e1eb81cb070a047442f80bb03f20b8c04141f9870a04740e5848312c61ae435f8259007a043c7f68f58810704fc8a286c1023a120c03e82e5010618a40fc8f5884d70f5c3609145064600b413543f581ca089415341ff937a42ec0ff430381b2441a134c55511e2146a0ffcb8503fe066c2e6425d8d5e04cc98a903d060507fe0ff8b0a846300b41e8872306c60b841bf833904a2097413441ff95b617349b483f30bba07fc3918b47170e2afc36d83c725223d24779899716f622d43e187d325b2052c48c827f01ee08c45b8852f07e909a613480b3249907fe0ff8b8a8bbb17340ff9369171642541628af283ff2b6c36e85cd0dc61d9c42a8b4716e214f40ff85dd170d1b8e36e84b30b991b764fc81a68d971b045dc46c58a7a119217dc0e305f503860708dc08d6315740bb80e31ea6148a006c12d00190bee2ab847280a30a2c2ad853d08ee0c3c333805104de017417d81ec8d1f039491344b7896e00f2346c6270c6e07221cac637120902963fd839504a2029233ac3a905ca06c2244c73723ed0cf60c3884506790a0e1b3902e814b0f5c05240c787fa423c06382830ec1036e12b80da836f12242748418836b06d40db82d6846f0fbc11b46738d5a0f1424e46599556054c55a46558dca2d2a329c3cb07922aba30ac6450c29192e1e283cb156518e624488c88c1f0f8c3078f268c671b6c5a240ff8c8a00ea068c0d101fe2d62068c2bd01a1008e1ea80228c5f2c3c36c8b088c2b2c9436c8b1e8c232b0c36c8abc8c172e4c36c8b8086e72ab41b98ab28baf4bc42eb442187961082302c5510ed20ff476c875f038e1bac378864f0d2a084401e411f98f6047a2fdc1cb202e24dc43e88068bef0b1c52745f5a6ae2b7a2f8c619138917ae5ad8b0f055e2c921a0c771068117867578136898745fc32284c28bbb0a345bd45cd96ae2e141648b0a8b970afc56645c785662c4a2e1c2af164516fe1b38ab48b5f1b6c42545ad81ca089423a459d85a62baa2cdc2d31481165e55b8b5302662cb22bec57d1632225c51c457d857a0afc51f4579833e2b722b9c19f15c5156615f8a4e8a3f0b4457c451d822a04da0ccc6ad06ea0662289c19d15b911a60a484688a232e041a7cb9725222d320e2c34f03891436294934683d7160c0f540798e4a0f548c487670d620dfc6b586150de2072405980790b7e47ea0f5c65503d513ee29d86c125f913be2a187c30f8a1f2c45688591156418433a856689b30f9c36e8d8c894b1c841f6878f101a1b7c37184a487370e6c20b44c38fa622d43a844bf87024aea0bdc55f02f61974070857306ae223a052c27526421d1203bc077014a097c7cd888e82b70f3c0ad837f0f5512d61e7815b06fe426a259c76706190aae1e6816d0f660b841bf933d25f5087e07281ef0555075e10f8f5a83ab3fcc3e2926282b7072c39283d32312095c1fe82e102ee48b40eb81d50392056c8d988d7111d0ca61e9825509660ca2252c78b0ff111e63ca871888db118415487b300de447464f40918122114e07987a71c15106e36c878e84070efc1f1854324be15e42d28813115a3fcc382820287eb4dfc058809e8763407444f8fef25b21d7469e426d84da15a2161c2c315590e961648b90873f0e0c2be4389811e044200fc641003d0df65c88a4f05962c4a1b8c38526050d8e1fc90f686bf19643fb434b81ba07c415343458cda007a1a0c3d126060fcc12a89ff035218cc1a087bb04821a521a0c63323710cde1cd90be8627155c3f0430581ca428a178c37f005d0bb6688931519a10bae24088c70e010ba638a87c282cb059423042a18a8a) (ReplayFast.packedGroup 6 0x12d428bc5450b4621c225ac4b508370fac2a2819122b21f4c2958527116a2f648388bd4802b0fac2a2851d083600542728739253a03140c887cf1fde3fcc28b82d9017e241c37488788a2f1c043c28ac0802b155400a851d17ae145a20dc51d0aaa00541f585450e7203140c88fef10ae106c5bb45dd89de060a2dac0670231168e2f687388a2f456425ac0c50e7101b60369158883716d45c9420d84f6053c033820d096a106a143c4e5238e01dc14344b5841a4b2c1998ae3238e47842358516883747840a780670ac24b2c2aa919b0e3a106c8e384b5182e145e388878c896b019c2aa91e125961584004919b0e3a079e5658ae115ae079c57142eb879a0baa106c11915ba12d428b846b15562b7c5658ae1017e00b42d181651592471c56b80470d563abc57188a5041a1e549a08ad08b470e142fd451d8e4a1ada28bc53d0e46155439c88f101be146c362450f8a56011a25ac2b315b912961e5854522b2438c2b2904901e912861e584a0891702a485c44838c823a5a235c5290a562e82221c5290f81106e2948527181103fe30e83c901fd0ece240844285571c2c5ed40cb8a560fac2a290e322b2159402c80cb10b23fcc155433382ca0ecc35b42ab90761e02140c52b0a4e2f52114c67d0d0200ea07ac0590a3a060a056c0f5090500361e3937f015a060c01a800c829f2c540338b25159a053c5948237156214ac2228b1f083627249159158829f2ac4592814f050208a438a86790d962c9a0a7cab10a56019c5668545164a09ec1e6856510b2053c58b82e106fe3c345938767256a439442a884d05560cca0a7c52b00ce2b342a2856510b23fcc3e288571fde23e41f3917f21c6456458f814b029e155c00a85e1164d106e14090df04510cce346846085d70e14968427b80ce3cba0f4c3d5248d01de29c8bb921ce1aec06b846280cf1774033807703362c620adc8990e3501de0338b1500ee056c03381e9079a28e45948b23164a150c2408ab10a5643b42b38afd10ae21640e688ad0f8a1114722838f162e0614170837f01523c346c08b2683d32c8c5928a390902157c00a8b27156224048b28b1d15fa07342a08ef50b46216430c87c52446257a0adc51702b6066c03b415b80ce01dc58a91e1164e15848f081e90fbe15042948b2516521c54558815b0c6a36fc8818859162e0dfc8ee41e9a3c205dc5938009164a2ca4329854302ca1ea458e41e7879212920adca39156243cc57e407780ce177458c406780ce066c03b85dd1659019e03b8a3b00ee17740ad8b2d2596019a0adc0770bba079c0e6815b151649b420d8a8682b707340ad8b3d07da07a42d9852b156507a6673827b1789056e0e681e902b509ee295844483cf01dc0f38b3d1476150c59b8aff0ad62aca0f3c0770bba079c0f4d1e11659079e51d81770ac22cf457f8ab302b6150c1f687df21e6059439641db8a5211120adcb39167a2cec08bc4ed0db20cca033c2bf166d015e126806700ad026604c81db1ce101e642c820480ef045c37c8077022e143c13d8a3103ce01e40ad84b510fa29320f3ca3124da07342a08009079a157c2b0886b147a12b4525856510b21f147f982eb149a07a43b3850110ca3df40f38a3485d7157c39281771d5e354c4518a4301521864235908484f701dc287827b022d0ba62a08cff17ae159442c884105d23c345c9901116ed0ba65619011157509ee13d85170abe005415f8b8e84f7145c29481cd0a82157c392817704f6421417482b7171a43843248858856f14a424085a30ace186442c867f08d509ee3958529039a15040048cff0aca21643e28ff305d2354c83487e9114602a409486a90c3209ec15b823a85d3145c2454077822e145c03b861f149101de287811700ee1d9c28b82e916220b2c5c742e98abe1c940bb85610a52191c1748165210a1f7c87084ed10b20bac324c7c51fe60552174c64705d20b642788649236919860e9932282ab354c45180a9105901de08b850f0a2e0f342af872502ee13846b586610da21b4c1b2837f070a01dc2e4801502aa234436f8a4b149a30ac51846df94da0ae454d41558e8e0afc36f815509e20ba236fc2b119211b4e08b850f079a100c20b42e98da62c4456282e9171d1b4e32382eb0da61aac480921b09022c32369cb070c9345945b942eb955e0bac5604647971a2c3c8b28ac28c43139450a40778bbe100c0bb80768c3f0acc51b45cd958243cc586450f822e177428b88e1147d112e5ae8b531606112c5ad445d89da2d6a222c4ed08b9045e2ee8117088a066c55b44a58a861ea2222c1170bba2adc2228a3123c2122e15f8ac0888b05dc5638543088a00245578ac3158a0f240b287a9157511165618ac50c221c2c199437d96963abc5a1423b84762bda08bc8ed022d086e7318b3e837705dc2ae870d2709045e08b81bb0436293c15f8b90843714ac1f6821b06fa33fc5f0878f0c8a11140e68c94888b1b645c6437d84360fb4295837d0d82215418d857b1e9e2f843c786450db2328210dc3ed0a8614ac2228cff043511161f685430a560df442a857b088a2f843c790f30c8a1b6455144458aba05dc391908509221394222437d86fa19e4526437d8a5616cc33c8b8e837705dc0b2800903760df2174c481104643ea0ddc0090a560fb40dd82d917c2191458641bb87da150c295821b0376)) (q (ReplayFast.packedGroup 6 0x1ee29590f1030101c601382ef002a097c2b08071034e0fe41e6837f082d01c62b0825f034e0d7c1778015068a0ea40138cff0ac2140412f835f05de00541e6815100f6039423a866b011201c47eb82f3042e119c08781d68113303467f8bd70392159203dc02706be0bbc00a853d0e820df435c85ac80e308541168f7d22a23a52013c35f004e15840e9825f05de00540d383f3082a047c170807101b21ddc03d86c109f6139431080eb0526123c735808881b30b8420a83f3079a03640f780eb097e26bc33085d30389036617083f3079a02dc9bb82e50ea61bac3788fe30a36433401581d901a901ee2b082ef002a0d7c013825f034e047c03882e1082a0fcc1e68777181a4514360828b09f618647ab832b03de03ac25f812900f641fc12682a70da240c40a483890c8202a406c923901ba142c2958bdf177a13346c68847071e1fb411840dd8aca438c42c838f0f8a1fb40c182311779036660680d901ba142c29584cd173e2e8c42488b310a503762b2885710b222b43e2874903022e8a06ccc0d17362fec29583c7061101c6170841507e60f3405b80dd00e21d3c1f28663046a059a05bc25b01b202dc83d411f86be009c12f82ef002a15840d383cd07e610541d48345023d0226181834b0a3600ac09d808926b9047e3bb86fb0516047c43b81f309f503760e987770d8200b408f8c7b064a0ed409c825b0056037439c411fa28a0a2c33a810b0d89009e1af82ef002a0d141d4835f04be0bbc00a85610efa1ddc1e683f3082a14f4072811f07e20ce401381ef01d612fc3ff81d1217a3d5a08fc0e506fa14f437d81b303e6163c2ca811e83e70fd411281f3096d06ce1198475053208940d98d3487e30b841e692fd0d720b9437b81fd11161ecc97d42e585c20f34236423f8f66327a08fc0b305ca08fc08f832487cb19a4377883687530d7c1778015072b039439c437d8b0616141ca4371a33605921b1c2210e7108ce15382a30cd619941d4823286bf097c08c42218aaa2472066c22101990d3e170836300020c8a18bc00124c10c3e9848858842f1a8c10b811081f303e431243098aca215c42c88ad0f8a1d249bd42eb821e119205ec0bd08c9086e10d8b5e85d3442c32a8b9483af075c74a429b86be035c3a1885c84671224119426b878e14ac0c1425f85de005407982ef002a4abc705423b8bf217fc01e423598f607642e0413f8e4604fa0e8c1d125ee201a0e9c7250e461dda090c3a90241072642c8ff30475054e18b84da82a30f341b840fd88e603f4232810f0c2611642db863e829b09541e99166827f14f435840cfa36a2b0a041c48d25ad00669488b40802b09ec00a8541029e019c0a983f105c20dfc0e48019061a1dc404183eb019e126c08b885710b23fbc3fa87c5031e46544978ac7172e05440a68136819f08d442b88590fea033a08bc20d0b69020e56f8ae1022e2b8a00cc56100321ddc186402189da032a00cc4c10ac2008400c837f05c20fc4135402189820fc41bf81d30a1e0fac2a08cff083603140108857040a36fc55d40218e460dfc17083f1079a13047f7818f0292222c23085e3110e1ffc37b8969064631ec2ca92ff22de04fc919870f0042020c3a041d385c213640e988570ac62b1c518928f1581074e7f787f5243a293a0e4c067002a09ec0a984b3029e083414d81c903a61f342da420d8a520baa0e9c14f002a09ec0a9806709660a6c1f584b5232907261f5837f05c20f342608cff17ae438c8ac8149018a222c230903502524bfc174870f0d520c8c0e9830f0391076e5708f0d1555054e13d8015029e019c12f820d03b60fac1a7852906fa126c235929102a60c245ca41db95be2b445708ae307ca076a106c20d09821bec0b6856113a61dc42808cff1e36132c7ee420d8a1e083429585e109da17b65a59291172917861f585410aca438c42b8153115a2d2493a8b4e8a1f2b7456f8ae3155613b428745638a8213042958dbf0ace15fc24084ac89b32b7456f8a3315c6120427692bf24e9097e13d86ff002a053c033829b07d60df424d846b22fe054c7f7885704be16d428585290ac613645c9446b92062d2c5a68ab509da14a4252437d898233fc11a8bd721c6216432c81531fe60df45a6429b8a822b7c2358ae1155643841e588590f521f147f9829b15ad16d687085a3972619e4561425f8a823bd42b38529172508d61028541098233fc2b2852916ed07de29c80df03eb146c23240a38e4a156c291401986fe0b8429c83cd0e464514360828b25fa189c4b483230146222c88e801904be00b410040a387e20f340fa823503ee00f425c8d35034a028c8dd8110898714ac221c52715750bae2958ac4841b2b1c56084c315690056033827b002a083456c91e12596168c2a284430dce159442b88590f8a3fcc5c082eb1aa6228c3f480a90c32207c9188c1e8b47005455e42eb8dce1fcc86a420d829e019c00a820d16fa0bac56c85a3157a110c37380471705168e22183eb157a1b9c8ac84b5818a156c23942eb937a0732106c14f002a2c241598b7c83cb3fcc089406d8c5a1a5200ac20d0b6a09ec00a814f07d601b4199851723c22f5c2aa85450aca215c42c8c1f019f3fcc5cb8b79158e3abc5ca406da3c21dac2ab82eb1b8e0794067862d0e861ebc1f5856117ae002c283806c802b053c00a833307d6) (q (ReplayFast.packedGroup 6 0xf5c8104229833604fc09c85610efa08a45ae424ba3c24ce4797413982724784106826b001a2acc59d864b001a15041258b3884d704e4965826b027247845cb813923c208345c9844507de0a52135c13923c2097e0c08315046b2b0c5ba8803022d06d62768b38827306d40068235167a2cb42a08ab30a560ef413d865d02722ce459d824b8f5243844018b30846b00340da8b2d07c62acc2958292842f08d410b8181062a2dd456f8839022d085e5c98ae107c2085a11acaab158a0da456141b58ac2069c89381b484530a1c260823507c627045c98229022e0b5211acac713822b0a0dac2352672073c260825704be4ce4106824b036a081408b8b74846b130411a830705ca0abc135430796b62adc5af845d0db214ac3c742e58ac20f7c17289c1137a2b0c5c9877b09060e32172cac7042e2e52135c26b16050b5617785610d9233fc28086b31fb50a6e18a8b8c8527111459c4287972e0c545ca428389ce011a140c2c915fd09f60c08b7284df111456f406b80d62ac2135cb0916262704587425f96ba0c545ad4257963e2c9c18a8b248497092c0da8ac28497218c3cd83df0452454c5c94235963e08ce58c8b2913822c92118c4ed158508b600a8067159d075e8f781d684530f0c42c91a710c506d61ef81b4842f0f0c29581b481130224409421587be080e8a99001210506461df85290a8a06443cf846e8133082404c41f98a5a18e20f9c6710af907ae1dc828283cf0104233415f87f6057a005c00b2571036629c80d8829b02ec0a640df81be1ce20f2c58d03d5076e0bb840a802b0bbc00a40db8172095a05ac0b501b50636200818c83b314ac3d041d7877e16920eac673039105563e28ff302a9072676e83b082ab0554210414b8e02072405841318f8a052a096c545124a12841e5852701063c442778d3d25b204b4098809f1aa507461e181d083a7336c24f8cd683a3149c09981c48393051444f41c58a8a0c3c2b240858a8602120dac54109da0db20d9c1e51f310646294822883032364102408587c6021209cc6310ec61a4208ac8b10f9e216409c8564816315142958565008e215c7f792d910b21f1429583c704d64dfc058811502b73fbc0ba807b8e420fbc0da807a82a30e740f6826f0c6e4daa0a5c48b26fd05167f788ad0273131c96c4137815220ca08fc9c101ea2f2207ec2651f1903e698a87c510b213c4485841881eb398c3e4887481bb1aac24e40d982f2124405140cd89022f92056c89f11523fbc3cc80ac81131f1404440ad831e02267f7871f02ea06440da80f480e30394038407ba5b2027c69e40778ad21594240828080e319b49194059863a09f2013cb7f0c662e0a006c071001a0bbc00a825f0ac20f4c12a83f3005e069405f802d1189003600680270ac201ec05680590b461bb4385405980f60034272802705de00542468077121a0164732865d0aae427c37486ef088e078c3114059804e0034272807b00ee15840568059041a022427a8b5104062daa02cc07b001a009c177801500b219741898dc70ed613ac28c829b0d76188202cc561004e01ec056800d09ca097c02c8adf17262c3c5ca8529079202245bf864325223fcc3ad8b4a811315840568b930a52097c56f8539091a044c2108ac280b31584013807b015a003427680590dce2af202cc25f004e0034276808909ea0bbc00a83f3079a158403d80ad0a72139424680771cca2dac02c8b4105c21d6c80581d515710166294890909360bbc00a8059157102261438ad880f7009c17780150f3a003412f91c719fe0224438405987961b6c4cb912d1de61f0c07a400d8ac2097c0d3802705de005402c865d019a15142b0800d015a14e41e683131b8e2094968876b0a320d9445786d101b217942ed90b90fba02a425e812900f60834561815b0ac903663b581f880b3158412f81a7019a1584013800d015a126c17780f901b2144429480590bda2dfa06cc561015a03745c98b950a52036207cc20d06fe0b841778015079a15142b2885710b232645cb8f0d158d03762b080ad041a1584056849b05de01662a2856510b21f149b390e322b2016406e910302962e5c4978137158d03764818b4d094a2ad2066c561004e0034056825f05de005456f80cd0f3a2b8a066c25f15c214a42a1910300e2159456883cd10b20b841bf81da815b0f548f080ac801b009c338825f05de005413f80cd001a1e745eb80dd181a05d42b280f910b21c841f78ff317c235cc2e7860b0c5e0f2401c87310fca186c2d58306801b009c17780150f3a13040668bd704be0bbc00a80dd0a8a159442c8ff301f203f42258bd70a8a159442b8fef25b234f402c83ef10b21f145dd808511ba0d9464c800c81fb033412f80dd0a8a03e45eb80d881f32e545cb8b130c9a2de206cc2ef01b2005206ec1e715bd03662a2856510ae22b47f783f30756092c14c82970f61003655a8b431206003458040cd804e4784038408987de145a041c52907961772038c25f1e5d009e013825f05de00542b080710a72069c0a880890c12036427284eb1a02020c246900b01f23a6c06640d985de0054013856104be0d7c0d381510112182407b827f075214147eb80d91d2a0434087814500063b0c7e2868305a903661168aed08a23f12044c35f00e2097c1778015004e15840d383f310aa42e4085853901f9) (ReplayFast.packedGroup 6 0x19c9a98b790e5605dc14381651705011e00a806702ee00745cb8723020e01e45af804716260b1c52782290b922e0a03cc107003a2e5c3918ac7002a05dc8f08b9102262c4c03c801d0ad617241844113802a066c00e8b97172a2b1c295801500ce073487081f710b1041e00e8ac7002a019c5bc80f9172901e60cd8a4e808f00742b08d450f461df2010c079262900560108acd008e008408c8015020e2aac2958113022b0ccc56c411387da09ba083cacf07da150c56b810715c206047cc886715b1041e56b8acf15564c543e187c5115a2164306820515ba09a456c4047842a0086010804702322ac4083852b029e0ccc08a8b1e820f053c58e8203262a2c7c12487c280430084023c119022604c402381070666126c294872b07d6097c2228234820f151400a822d027206cc5988b33124a128408341b382724d4c0d9422d802a03dc1168b37166223fc096422da6a608b40d9c90f03922dd2023c1310226046400a80470272094c0d9827786662af2129c0151565011e2948ab304a6011c5608abd0b22001c23d8ab8808f011c5604253845a06ce55d81b3157908b6023827c8263044c00a81d7003a2cf49a9867916f1044e08c822d04a604c4089813904ee2e0486f86bc84ef04e48f089bd04d22c241578b548227046411682530262005409c811304d22dbc59980f916fd04c613b82830a5604c45c08b8f21be18a42c841318a560ccc4de8b7d1612183409888b085070fac2958445002a2ce429581158656045213bc01504ee0a0c089cb8116ee2cec9aa8112850714f439180150506037c2aa88f103e90a0e5be8b6f16661834969931484ef14ac13b8b3705062cc213bc52b07d611141018b7484a7046400e8253172e046409c8269003a2e0a129c01d17222e5c4de85c6845b0464116813904972b141348abc845b04645608ac5137a0acc557415582aa2b3a0c0cad703022b3a08ac5450229087600e8286842f0074295852717b1085600e8ae283af007456340478a52191402384c519f1073e2228a4a80432ca400ec00d003a008491f80668043073c1a2801d029e08b401082170a8a0f7c10a801d167212ec0eb4217842e007459d4217849608560068215068a007459b8021003a0b4c51d4021804200745964215802a00740a78717003a008400a8b2c8407139c0e84155a6a62b5a0a8c15510b100760a882a1003a26f4587802116b60abc1a28b2480f31f1403c41518536054435f82a083ef1f1441980a91b01054614d82a103b2054407c82fb16dd054617d8abc81b32b0407c8b7280a3156c06c805103ee054423b405181b207dc02840fb960643cc55b401d856e0a8410a8217003a2dfc56193530a3a2dd200ec2a1056e085410b80fb017e0f1429480210ac21ab4841831904060dd41c388a507b60e443fe82fd0382007413b877f0c7618ac10e8ad9104e2d1210bc1d9042d08560108b5b156e0c549a98b550a3a2d4a0e7c021119503ee07d8345054103ee01080fb156e2ac45618215158903ee14d8021039e0a840ec82b7063a17ac38f81732106227c455879b01f6094c58140fb805203ea18ed35300420c741a5819907be095c0088b1c86972dd40088b7e863b2d4c0088b54856f0a6c15086bf06bd0a860108a788537008479742539632094c59f4021a42a0082065c255079e4104016893280431bfc010819b056e002401080cb0536019c15f82568537008403382b700120c7420840cb856e0024208802100ce4b2c14d8b8e80430d2c010814f15624d4c58e8725005a053c2e4825680431584944836d069600541068021005a0a845598acf11fe2ccc59c80cb09e2059459842a185422b0c5bf935302ca2dd2150c7252106227c4548fef101e0a841b485c915b10a862a2856506fa0a8467f437d8e4a172412fc6791579008612f8ab3159e23fc0108b3886db0d2c00a92cb0e4a2cdc560935316e600b45c683150b922df21a5c20d002a0adc9658b8f164e2b8459d83b3149a02fc85c835e856f0d2c965836d056e2c8c5588afd22ca066c51c42b78696066c1a5806706da0df42af81770e4a0e245578a3726a62c1c0b290850822150415b43898696019c1b682b306fb4b2c5868ac106fa066c524437da596486c3568b8c86db0d2c9658b8f16220b2c0cd8a4c86974b2c1b6834b029e2c8c5588b2715fa095c27b93531472147458e436d801a2b7c5678ae115962b745558369062a459456c851d14650d2e106800d0a8a0fac1a5864b06da2acc57f8b39166e20ec3d480ac86db00341a5864b06da2c345578b0f0f7e4d4c18a8a37160e1474584436d8a8a0acc5c68ac10f520c543568b7316fa486c28e8a48869708340068b8f16760d7c1d98a4d0a3a0d2a1b4cadf155603e456b435f958a2e4c07c8b76869708345628b81172603e48708b7710b20cae85c87c5026d0c76526831514950c4e562831515850c3e1af8a3a8613150443043079cfa21ca172d0c9262a324a16ac7c51065094e1298dc880db17f4036429581aa1a442db86928007043400142698a7a1c8c99d80df04d1065e072819685271ac40d3427b971a06dc5b940d781ae1a420ecc229001a09ec1148067001a2acc09f8b3b02722cdc2a08345270a2cf432083e303b2128c34088b11fe6143213dc19b165908a611483150e56060411a42298df208a2135c0bf0c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c42940cd802a09fc01080f7006a150c04281730a560f0c2b2885710b21f14419905f025e04ac03d88630f360334114841f16aa1f9c00b40cd8bea2b4a03dcfef00f5024605f9040810b00d40488021006a021455d8277002a09ac557813903b22b0455580cd156e42541628aac819b04e4560801504d61b72042c0350a86008400a8527074e021442d8ab70f2a47845608ac30d5e1a6455690950073066c55540358042075c01c8035003a2e5c03b80938a56005400e81391b7e07645c8885915c61f147f988391066228c41d8b5f015218648208b12806b075c01a8020807300e401081d7006a007403bc333170500e60eb853d0a5636fc42c87c5106602a42324035802a033400e8b791706074420f8ae28043008401c80930a8601dc295856510b23fcc01a80e701b2206c07a8a4a81cf150c295856510ae22b45268b4d21e6398c0e68b10806b150c295856510b2218c3cd8857115a007401a80e70fa2005c07d821b0399039e5ae8b4d06ce005a048c543158a14a404840938042075c07380928073008453c803900ed036600a81cd079e1ef46df4039878614ac00a80d901ce150c01c85650c3221643e28ff31066206c0548a4b208203d68798b0e81cf08740e6801d149e2e549878b1281b314ac00a83f90126150c2b2885710b222b43e28833149a2e4c05480af16220734065885303fa1ed2049c01d172d01de03b852903ae150c048c56510b23fcc40d8ac280ef0084562406980d203cc09a406984aa0f3c25881fd11aa234c03b402181ce150c0108a79012214ac2b2885710b222b43e288330152024c8798069002a18f4820409181b202442a18ab5158639148f088b50e0e1732048c01507e615840048255233602440d240d9a4da248201aca3f10ea28f2010c0e70a86008453c80f50a560f0c2b288590f8a20cc82f80350256047c8f0854321e6158405c85cd090203641b88b0881b3040c06c411f8a86159442b801504fe056c0818a3281eb29e41e88015146203d41a08771155e4cf4161410399fa005207aca3101ce00545618ac1090215a442b88ad01ea2af49ac811881eb120400a813d10a60b445558641155a07bc07982a681cf075c07a8a7901ce00740e68dbf05d22d3c5ca885b06360dac23c40f583ae29e405c80e78a5600745278b1323c209b42408b90817300542b080798e4618f403bc0b9034900860108bd7002a01dc2a1856510b2218c3e2879b00f20f0c419905f262a02a408188eb00721f448ba86190a7e2c1c820859680f3008403b8079157502e60bb83f904aa0f3c82083b5018202e417380e706b200aa03ccbd70a86159442c87c5085a040a03bc02103ae03340d987cb115600744618b96804301e42a1814f0042073c2218079029e00842a181cf156a440c561402180ee03d408f8021168501de03b80211b7e215c4568e63168501de2a1807710ae22b47318ab480ef08145e68a5323c201da0a7c0790a86053c0c081cf839a14ac2b288590f8a417c98a88eb21e62c1a0c0c14f00f228c453c91e1039a06020a7c4dd029d02161f183b9002a16c40428be10da20d941b986410b4d053e26080790a86073c0108a4316a643cc0a78b06839f29e4260814f23c201e451881818a8617341658aae829f005400e856104aa0c6c87e926b0fd61ffc1c1893d216d033600e814e80f329e48f081810f8a21642b480cd00f2007455080f9154d033600e80cd14ad06060c081d70367073410b801d05ca293a0c0c01d158e053e0108b788263114c0ed41138ff6475c17f8bb8820f00341698b3681b32b2c09e8b0e814f0e0c908406785922c12023c333170100c613481ac802b00c400a817701b2011c0b28b1e808f005401880670982029c12b91e1008d03660238031002a019c09880d915622c749a991e1164d036601880d901ee073408940a7802a019c018801d0465011e0238543002a00c403381070336029c0a781cd001204c45918ab1090214ac2b38857115a398c58b828504ad053e57e8b230ad62ac2098c031002a019c55880211639029e00a819b014d041e018810716460b4c58c411395fa0b1c58c41078062005406c81d9147103660188015014e038c39c8b1e814f00c451c406b962211f45b5403180d603dc018804707da00540338177014e03640b281070226478420841138a5611148f0811710062e4a083cabd23c20c4a06cc0f701b2041c0e691e106be1acc9a9921b160d041e295844500422dd206ccabb158646d421690bb06bd029e035804707da0054033817701b2029c29585b3171a05942228b7c814f0054033804700d603640bb8ac1158618342408165116a029c55e40d981b2130c2d94103958a4c545bb40d981b22e32035c031008e0fb400a806702ee066c936806b02ca073c522406b94620f0c93682ef11d6290c0c193530f862934456860d23c22922018c56124ca011c1f6801500ce05dc018810304524e1432084a311623fcc7cc8107071a01ac0dd8aba820f2d540b28b5282070054033803114624d4c33c8a428063011c1f68543002a019c2b0810707720af40818229270a19042518cdd11620dd41b387c50062092c0dd931516e900c65be80311691040e15e8a4d14921e8c081410780ce28fc11480e30e722d5203cc01d10e215a42408d2717ca03e469f4047803a011c563801d002a) (ReplayFast.packedGroup 6 0x1c6304203800e0a3a0fbc00719f5076e003921283b3001c62541d7800e202a0e9c007182907460038ca8839f001c56d41cd800e2c2a0e2c007164106d60038d388367001c6744197800e301a0cac00716e106460038d208303001c691417f800e34920bec007181505d60038d0282d3001c5ce415b800e300a0aac0071821054e0038b5682a3001c683414f800e31da0a5c007166905160038ce08287001c671413d800e339209cc007123104de0038b7a8263001c5a3412f800e2e2a096c007170904ae0038abe823f001c5c44119800e2e1a08bc00716c904560038c9c8227001c5fe4107800e3202081c007191d03ee0038c9a81f3001c57940f5800e3192073c00717a503660038be2819f001c5d840cd800e314a05cc007148d02c60038cb0815b001c65e409f800e34ca049c007182502260038d08810b001c6604083878e05fa03dc3ef0a960dec45887cf1e92063c368846880ef152c2f7406b81ca068a023c6ef24a900e63938729007900d605f90ae80430f8429883bd21a605f40448810803f001c904401d800e0a4200bc54f0a45005627490d903f1003e0038194801b001c679400984aa0f4c194822f04e5001e0068009001e04e40038015032e2cca007c00f0012001c00a81d9072a2cca007c00f0a86005c00e852b001203dc0038015166e23fc56783ef003e2cec1e5812d237a02b43808afe803f0024003801d01ee00541358aff01620e540da8b32802f007c0038017165a2cdc0c88ace803f001c004801516762cb459b826b0501002600e80350042007c0048007002a158457f90fb1a961f1430c88590cbe1ebc94e8797166100d653c8009000e478459d401f94f2001c0e6801d003e036427386791661007e0038a79001200541a08b3a8013001c59b801f003a0024010800722ca2bfa00fc00f003a00240108a79003e126c0e6803501b10086003830e803f001c00a800f0a8600243958529003a011c01c8a8519ae007c0e98481004231d2023c01d001214a40078543000e159442c87c520d2011c06c88eb21e62bfa023c007061e041c5964039800e139c0e68b37061e15ac57f401f950a33241698cd680130074295800f0a86001c00a8b3716760c3c240856b05a62bfc5968009111204c4567401d800e2aca00bc01d1679003e00e8b3d000f001c00783050029003e01c800f0cf200e40079353000e00545b98017072a2dba00bc007003a00e4007935316f203dc00a81d902aa020c0a581910b2e46f4583400f8072001c007801700d6011c295806b003a2e5c0ec801f15c101ae00a83951ced00e600b8039000d00d633c84c10a56150c00a856116e60b4c24087e300430c2c2b3401f828a007c85c4007801e005c0108035000e01ac0e6841100ee19e45c94077802a234416c90fb0aaa1ce43e18c1f01e6471a035c52b09ca130467f8b930a72054408b4007804200d42a180f909da073420880770cf22934003806a80ef0d7c5218b070d66486a01ac021003a21c433c8b9680432b0c1188411019e13d4042400f802e003c03d8333002e003c00a802100ee0f0c03d803507e600745c18b7f01262d140cd932515b1024e007801709d600540108077078601ec01a801d170609ac7a7853d07a213940cd8ad9212a115c7fb8af101ca312201ac01509ca13b40ec803515be05143e180e5076e11ca03dc015072a33fa03bc00f002e00e6067823104ed003e010801700ee4784391807b0a5600e42a18093039a02e429e84e5002a00742aa8363253a1ce4478800f0cd603cc0b481528127007426084ed05d212b42bf8b4b090235ba01cc015003a21c47328035039a00e203dc231039a2abc1e082310556075c0678ab515860b74722836b09ea22c40898ab880ef00848f08723002e01dc2a1807b039a027c29e80b90126150c00a88d105b243ec2b59359049e1f0a05cca450afe15ac7a7409f80f61c8c00b80cf0a760aac049c48d023205dc4ae4085800e2ae203dc0770a86008400b80150ac2130427684ad0afe2b0c2b58079161d01de0108017002a00740eb88711cca02e401a80398072151467e8ae28073001c00e8a45192e15ac2bf4035803a13b45ca402194f214f439185610525007e3e18136802f00e429580770a86159442c87c5262a215c45683c302e61c8403d80350042005400b808507d20b745f082d70c820944381801e810b066c5684017807214ac03b85430aca218c3cd8035002e440c43a8b5a802f2cfc2cc8016807301ec0108039004200d403d8077010a150c04f83e9158a024c55b409f8a862f2c5e383e3012716fc0a140858a7a1c8c3588aaa80ef075c0428021003a2e5c9a9809300ee2de2042c02100f614f4391801d0d622b8a03dc035004203dc042807b013e03dc03d83ef0a8a005455a820d158a15945f09159078a215c46e8641018a0cd455b82511d3101ee2a28175002a09fc29583c3038a1594097812b10ae216403d82d4813f00840428035002a09ac55a8aaf0782027c55b83f31e962b0a04fd291157a00541358aaf0782151446e8333074e2aea042c0350042151407b801504fe00740eb852b078607142b2812f0256216449793670f8a4564871809f106500d6010801504fe03dc01a8543010a05cc29583c30aca215c42c87c510664c5482f812f025601ec45680cd0336007e56b8adf022a)) (q (ReplayFast.packedGroup 6 0x22c47f98f99004a036407386ad0063185c397402580021b447a488b11fe600c40fb40038092000c01282ad009a000c00086f10dd6197406b402587e6000c00086f10dd61c9419f80250cba103c2848294804b00041a3802500920132001c0010eaa1d4c3b586f30e4a012402a804307e6104c030800304aa40cc7c085d30699000e0ee80f9082a02ac001844d040a05142f4807d8cfa3e52030d2ad0b6e07840264045808a053a02cc0fb0c3a027a02ac0430092052c07c8377023101260cd81cf043e4254097402580020fcc09a90330216177c06540018342001c08f800100aa010c0cd8531023204e40a581cf03aa04ba000c001082a00041c188af009a09541e783f9005a20a40008725004a0a24111810b04f1000602481a10002162c782804c80ab06840954049834204ac024876b034204bc0cd81a1000e01540e78c99113e00c408f40558342013e021814a80930fe419b841680030004021865f0342080a022c1430c3a2cda000c0450092104c00040178a6a005a024c3f91e510006000804585320272000c0010026146c02280490fd6068408881e70d12013607c812d00970b140e640498002004c28d80450342001c021810d053e012423382470c320bcc04c804d01ea060c067404983ba09341798466808b0fe412a802d00fa20a4810827304f21f641fa400180020b9c05b802a800301240d08007033619041fc804306b60d740f7829f0532052436783b510521c94000841d009601549828045240602ac07c404b82b633e409e4045828e013c0e6404387f20bc41e682e106fe0c340d08007009604a402c82a908c203ac022829901aa1aa476b807f049202ac0878043219a42f463388290d860182022c059055207f4022846080b3012c09481a1000e0dfc17083cd05e20fe406681fb06ae016418181bb022a2abc07686a918f600ac0ed8f470205016606681ef03f6012c09481a1000e0c341bf83cd05e20fe43a9829901aa1aa476b869b00fe09240a387770156049c087804323320164027811501da2aba06ac1ef03f60b841918ff1069d033602581a1000e066c186837f05c20f3417883f92576035409d8753019a3b4483f87b306461ddc3a9868b0dee09342c381de819b1d4c1fc92bb000e13543bb868b019a043402182a304b6059a09dc2e106fe066c02580d5008b011418640d58bbe1bd47f1911c8097066c1bf83cd05e20fe402580d50bbe178c153810d0bb604ea06ac3cd05c2012c1bf83250d364bbc10e81a1000e0fe406a81e30462174c996413b85c21bd42f192bb049a08fa025c3cd06fe1eac10e830d055211840fd81fd0972080414c80458342001c170837f1fc60f34178804b043a1eac192823109720aa42c58201008a121414b81108097068400382e106fe3f8c0cd83cd07f20c0c094911d02ce34ac09d8c7b0096010c86686a9046a0aa42c5824901564a340888039052e0162124c0f501da033a11ac35709aa12a4066c45b019906ee18281ba84630b841fc821d0f560c94977903509721aec06a41bb86fe0b8478581a1025a0b1407c4181834207da0b1c0090125057e98a818082bb002c0ac40e3917e3c1a06dc56f0015021604280b107da0222042c3e307be0212018d01d0231002e005803102ee036c0b2819481b74d4c09540bb8c5a2452018c0bb0295002e095800b037600c41e78e0b01e609544a2815d02c6036c69b802a8063047c05d817700624ad418d832f21fa3b2c337929c8017073408f81770e4614f48f484870176038c0b28141029606542978eab02661f1c42181190e76113c12e813109ca002c07c815f011a115a018d1e1006106ee93280e3829a047c05c819b02a6038c6dd80bb029600240958131025a06ec1b382dd1dd206520a6c00701710476003822c81771b8c11640b58c6e167a04bc1ad001300240cd8230801307dc0bb8345046a157412487570cd604ac2988009023a01be0a593530329002670583ff04aa025c03780b502ee00240a683d301760d9418b802a8493073416482358336054a0fbc007023d002670583ff04aa025c03780b5029a002421580a903ee2fb20fcc64520e233e47768793116106360c6843b18bd063662f8431087a3a120c1c1291121008e11a812d00462e4436c8ef3018a43ba011c2351582060c09483bd004610bc26085030aa215241f0840716e609ec29a828d166e15dc4948b49171e3acc854889f06ca0de47f78af5031a229c047c0d11645008e560823516ce2dcc1de854907c20a3429781b716922cdc1fe8023171e3acc854889f11520de47f7879915ea463c9b9808f1179060e1de8b7304f60a34274852f166e2d240c183fd0f8e008c42181f9171d08d6289812c84671db4370423182a60af40e2422f838a0acc0e641c3833a045a03bc4fd00ed051607d81c3028908b600780b884530c7c3e142278b06284a10ec3ad00020c820edc1150d5603ea0ebc3cf248905ee0eb821702a60d9408c8375029604ac0ed81a7000e047c10d81cd043a04b43c288ad02f60abc0e2417b844e05ec20f812f1e4e04da113c3df07c607140bd812e843b001c08f821b0592073210dc0bf0bf5085e0a9811901720dd40ffc00f0295046e003877e819b046c1268e71019902ee1e983b5044e08bc05d81fe842b14c433941ff87324a82003c00703fd08360038592840b) (q (ReplayFast.packedGroup 6 0x2db40298b6b148245d458283cf084e1b441fb876d019a105c1b2889509ca44fa04ecab900524c545b08117157202743638b6a813b045c39187730b8a153c89f8067805a129a023c095008e00a408b80670ee62ae45b08a411a8a3aac5824067808e2b5455c802916d641a409483cd022e019c5a082e106fe1e2481a842716d9019e5b48ab916d60f2c0338f4d203e2d82033cb69157200a45b58d530152045c5b68b611482109c8588eab051a177c5828b630dd20272023cad5008e019c42a8b6b008e2b54033837f05c20f340148ab920d204a49778789040e2db2033c11715721db4033878916d9019e0518116808f00a408b8ab9008e04a4834806701471dcc5b54067957200a4023812920d221545b5404795aa2d041f380a301562db4023885500ce45fc3e988b5017a2db2023cb41022e1dcc94880468157028c56a811715723fd43608b6b00f62db2051c1170eda028c7fa86c30415028e213853323161aec3db409d91aa42ba014c117013a00a459781170146014c3e188ad0f8a2da45b68f490eb61b6c5a040a3822e2dac0cf87c3022e2b54051876d063e2db2051cad50f863fbc55c83cb00522cbc5b487cb1156045c0518b63227e13e47598b60814745fc1868b40813b067c56a4029822e00a45b4809d16d6014c5b687c3115a067c56a923b16c502763e588ab203a2ae2014c7cb1156045c55c80290ee62da480e8b6a8053045c55c802916822da439d858116c100a608b819f15aa045c177809d046600a43e18b6d16ce050408b81af16d2028c36480e2814722b483090450b8a43f42de86030cf63c0204ec581022d02560d0811680cf045c023c1a1082100a655c80290f9622ac80e8b68805347845b54019822e035c00c86850a6e011c49480510146140c24a80df03e9006600c82bd1572006402381c30052045c6008cb707c2019c1a1834910260d9407382cf194a086c61640478b36006601480ab16d2006465a8d1707be0abc15a83bf1912315404e8ab8803300a458d801907be0abc15a8b6b160a2da408b8ab9033214c45e88407008e30f405b8b410fae204c1c58094816f1da42a8860503ca3b6429280a9038e1bac3278bed0d2a00f41b28270808f045c55c8531008e2d0406c86051ffe1d62023c11715721da41b785f1085100665b48029003232e468e83df055e0ad41df8c8d18b62ae40cc804719a502ae0558029016e0abc58d40b7822e3c2458240ab8052006408b8cb51a320abc3b28d4519110276055804781b2072c2d48b408053045c06b840500520984801811701ae15443474029960a2ae405b8ad5022e035c2008735080a027407b840707c200a40ac804701ea20447f79195018a1742055cd1703323332023c3d3008e1f3c169902b1a2d011e1f0919522fe03145a080ab03722bb2014c11708021cd4014801b0aa2011c12a85350cda1e948a386e912460882014c11716d2101407a88130f8a3fcc01488bf0fd20bb207ac2d301ce2cda014c11716d208ac5a0802910260dec5b5409d81ae045c36b809c81cf239c5b4409d9572045c20280b701ce204c07a80ff14e6292412a82cf14d602745419017039602a428a8fe8813b21d404e40ff822e10147b480671911039e55c80e701eb2a647b48c8a81cf0d0c08b40b7816e419c06bc01916d902de00c923f1919006600c8b05058e035a00cc019016e2daa00ccab900322d045b4811700520d0c40940198032035c1668aec80332da406c80191ffe14fa00cc01907c6045c2038811102622b47f98f270fd205641bd8cca81b30e040b740d78032290205bc0d715722da485d80b70032045c54a8c050b5e0aec5a08cb5063e2044166935718aa1e1c59b40d7822e14dc06a86b5016e13243188cb5055e322205bc2cf016d035631e8462817b3c9c5b440b7803202dc1698a6a816f2ae405b8019022e0b4c53d86b514bd02de00c80b7017a1f0c408889f05a60b248698a9914e60d946a990690fd202a417b85fb150502f618f8116816f045c1dd80b700320b4c16490d314e60f5c31e903b04aa09d40e58cc2816f29ec00cc0d701aa070c08b853500322fe405f82bd18020bac8c24019822e153c29a80d715720ef406a801b07c60c7c36382bd102210241b282cf01b2039405b91470c8233e40a4801901be23c405e802a81b332dc4de8c708033036460d8c872422006206cc26b065a006468a40d7859203565b380d501ae2da408b876f16c607a44e08b2e81af2d9c06a81170ede160455c8b6116d2045c3b7842503d22cba06ac0d516d62ae4363811681ab045c0ce8ad4819f227c75740cd965e1ab45b540cb85b63aaa055cb410036460c10c40a5a2f64b8c8ca409f8256052c0998194813b2d0456a8ab9059214c400d8b05005a0af458d8219165e0c645b44069813207340e780f702ee01a40e2409981ee464a001c3cf03c23cb42db800280ff03c444d406182d2061c0cb4055826202e40ff812f07d202e40d2812b05ba1cec1b5800b07861c840b98195026e14e498f8f27001e047c45882cb039a18f4052404f842a0722026c53101fe07e2024c1b301121b6c0a8400f825a010c08f800f23c2054c098814b058e0aec0e681c5063606a435481c103d6405443a4043829a047a012c36f04262b02001d1810b1100060d0804f0336073c001812f03ee0f1400086d11e92) (ReplayFast.packedGroup 6 0x8c06284c90c3220c411386f71de63c645558a3315c204146a740138e8e008c0098411099220c411386f71e3e011e30586110db21b1c56f4013a1de411431b8723008e05e400980ab26c1011e2e28723227e153c29a802d002e1a7425384988047011c0d0819f0a6a0154436802302d6119202ad0ef008f0084023811d0a7a001c37e8203017204bc02a81c510da4a3c6e081ce80ab0464003919b023a052c1e8853d0dfa1c8c09b812b034a24f402a81b70aba037c19c8195012a0a2c0f681e2808f008408f8047009f038c05e4047826e05240b681cf0a920694000812b038a0fac0c781190f9e3fcc3f98eaf0329009654687cf204a0462011c023030a252a011c54f004a005c0918022804b153c0bc802386aa11ca010c0210e8e011c0118779025a14d401280d51619011e0238023004204b4066819d0d6a0242023cd45161a00960118b59004a170c079806a804b43bc0964021825a153c0118535005e00843b28685004a0a742b883970cce413403a888c804b04b40178023004200943928685002e24a427280470eca1b4426780e7014602d444740258eca14d476c868d08c5008e09680230ee6023c0cf80cc804704b489f812d0ada029456e802316fa04b4560802500b62dcc13d8b8d051a2cdc1868b48804b0294096808f019a04b401187230b8a019c2814023825a00940968ac10e8e013c0d080a50046292400c8add02522c341148082809f04b42bc812d15821dcc5c783cb171a247c03d804f16e62cdc7598789113e4a6c5a4402380462dcc047812d158214bc0d08a49014a2b740598b0d04524322052c19f0259023e0968025805e067c09681a114921db40598b0d05621e445914023825a13e4180402180422b74011923f0121008e0ce812c80432e3c5ac8b8d07c2030c5608199166e008c24d851d16fa1524012802116920d941bc8af501b22c34068878516463fbc052402396b22e340cc8b3716e6008c8548b7d06de0de45a48af50de60364075808e81872b045248b5907c22e340cc82c7166e2c341e9809102e6175c06c8704816b1544392853502ee148c2708d6b099e177c350819d0aa214d407480ef08ca02d427f903f08c6004c46a80c2816b100c8fe891b0d9a0272059c019034642c421385df0aa214d4264862b0c7602ca00cc0b5003244fc02d84fd034606144a5802d016e005c092882a816b006412a801b21de068c1e783f3005a0ed400b812501e203048274019805e35142a7913f01ca02d406680190be6040200cc09b14662b240ab80191d2104067768d3d0c8a1f3c59383431561039601784ff09fa104487780c501ca2b748378b8c81cb039456f8ae115ae183c028883c81cb3bb430a8ef2816b153c0178d4503460f3c99e80b50b02033408085f301c904062e58a3281cb3bb418f8645113e2c945938ab11d5e2c72066cadd171e1b1c56040b5805e009c0b686fb1e3e3f54863810102ae3bcc56e40b3805a035a051cb4915ba2df46578b72812307cc524889716b100d605c82cb025900be048803515c603cc02e8a4f005e21a45af4091806a2b8c097855308e5017601a8ae3033a04ba01ac02f16be04bc02e8b13012203dc01a8b91057a028a048c02f16be293c45d802f025e062402e80911625028e0728b28812300d40d1405d805e2d7c1d2802f16be17dc0178b5f00ba0abc594405d814604ba017c12f158e02cc1f9805d079e1b540d08255172e033404886191a9e00b444880a902ca04cc1398b3d04c600ba02ec12f0166205c5c8805d162502ce0978b290166293c05a8b910472060e29a81758c6a118a05acb290ab202ce0d0812e80bb04bc0ba812f0a9e2b1c29a9165172e41142e287730c4e061405a80b300ba1a7459e81410266367a066cb83019a2b8c2a4812f158e0f3c36a8b97030e0fcc12a818301220d0c062863b0f9e06c4016917f10522d3a0c3cb97149e2b8c0978b2909a62a320c1c12f019a2b8c5c18183030b19ac2b7418384aa0fcc09786d5172e0f3c5638091068623543e7802d10524d9c8ca41758342293a066c19f025d024609786d5172e2b1c1e79041205602a43e78d530f9622ac3f481750ae62d3c82080c10122234c097853522fe0d8c0664175825e1b545cb82f1172a1ab459e40e5a1de0394527413396f204cc563417382e60b341688b5882e7167457a40ab81e2005c055856e8163045c747401f803e04b415f80b082df1754303402785d2009a06ec52d01b905ae3d98e7d02d505a6970904e82cf08b40a54163a3c2047a01ac6350069056e0038163001d005600a8eb282a305440ba8f27011101d634e80b4803301d400c415989e600620abc47f0031053e2248018828f110400c4145887e00620a1c43d003104f621d8018827710e400c4135886e0062093c435003104862198018822f10c400c41118bce006206fc3a101bd011e02980468177155405d40ff823a39fa07ac10905c5039e26b884e81c7067400440df8622048206bc039058103362bd815920ee104205ec01d017102de12a83cf07e60ed2055c497044901f6055807d1f1502ae341867b1f1d028e2a78fe6801b00347cf409d88b2063400c4095881a104c1da40518a620f2c75988a90f320cc40c240478eca01440ab81a280530d0c458401980322d4408b819f16d2045c56a8047165e2ae40148095013a)))) (q (q (ReplayFast.packedGroup 6 0x4600f812e801b101c00683bf07c605ec20488111fde22b43538009039d003601480428017069c004c02901720044009819b029a05ec00680090015003601480b9033600441c580368013004c01480b901c202141b2800d002206240ad80ff02560f2c0238241001222c445b88ad07261e6c3c28409020d002601480b9002206240ad812b0a620f2c004801301c20214096803f0c321a44320804908122fb4409826707260732024c08900921d2a01fc12b0052004c05c80e1010a00440c4815b085200fa023c12b0052004c05c80e1010a002409680110312056c34986950c8218644518429113e0224024929e806f00a405c819b002600440a681d90015003601480b9033604ac0088029017203840a6815303a200da005c77b00160032014c099039e00a493240458142413a01ac609000a40c200ac035002900c697f8072804f1b240df402589fa2142008c031004a009c0088002804b0094018c029006100fe0058150806f046408f8199029500c60d6800b033605ec0958153025e04dc1ee8118804f00a40138097025900a60058002804f009c095806f006203dc0b18028806302e409f811e805308b40a58153045a007c014812f042e04ac04f82f8805306ac00f815d02fe27040c8401fa596009200ec037000a20d2003c23d054900162db84c90b76011c002804f0b7217f47c9817b02c2080a002c5b70992001405c85fd0039001602f804f0bfa019c00280470b6e16e42ff8071000e02fc1084007825a007c003812d00aa07dc3d7861d0206076c0ac8fc0803f3e347e48fbd0e2603ec15980ac800b019c02780470b6e17f4002811b0172085c7c6812d0cee007c3368f8e800b16ec02380050bfa04b4033804f0b6e16e4104803f005208f40188f911f523de402d86770faa3f3c40c87531fa2018c0404031807e019c3b385bb008e00142fe804f0b6e16e42ff850700620c9c17a8045079e09d428283af02c900c62db84af08c500a6023804f0bfe01642dd8047006217fc2dc80290b76011c002820911de1f6c84085bb008e0014033855b0bfe006c2db85a10a0e126c0298e031236421201fc5bb008e001402785b70b7217fc2d082091f1a3e947e4803f11de1f6c84085070936014a033c5b7099216dc2dc85fd0eee1df41e88350802b00547d5405b807e377c07e88ef04ca3f2202ccf85026a39ea02ac0590369014e01f8422809f013c02382450bfe01460288fa1028e3a02028c13502423a2a027c5b70f5e16dc2ff84c90a0d011e02385fd0041011e2db804f08ce02a4023812b0d02353a027c5ff02ae16dc02784c90171013e0c085ff02ae16ec2db80470172001c5ae938305920452023c5b7099100d608b81431d1100a60148e8f026a3ea2018c0051b0e00fc74040298052050c7434029829e02c2013c8ed0459009600981a6804700b40b24015826a3a42009c403247e004c01092cb100a196c0a981c5270a0aec05c40138ce2013c91f86710026000c0ce81f28027002c009913f0e72064c26f875301b5004e00587390aea02d2001c013079e000c09b81190046001c0cd812b023e073c1e58025032a0a340db8a97002a04c40a5802f0252000406c837f12d20b842ad92ef20a2031a012c0bf2171008e0018119026e08b40a58023039e009c0ca802525964784097812b042a047a013c1b7025500960018119045a052c09b8023039e0cec0988549002614e40958021045a02e413080250dfa01e4097928f038900960a5811f004a01a2011c003045a052c08c813702ee157409581b7032a0b7c05e40138006008c009802f259608bc0104013800604640098007023e04ac0e683c70336073c09b923b01ba22c43f981948047000c009819b039e04dc000834502624a4409740138006073409b80130232008c96591e1025e047c1e4845f039e48ec4588ff300621ab40b340238006008a009c00300260732011c0350399004e0018195017204dc09580af02320cf40b340038006068401184c90c3200a45618a4b161e02bc0098d4f1725004e0018013227e1c8c013402980060684011819f005205a4877402980060684011801300b613240cf913f0f22205c01780210222006c0138411008e20c411386f7128e3f82013c54f00ce1712009c0030046067c0d080130992009c0148a37155e2c245658b0715fa01440648b1120de014c0174029833e068402a802914660ac456640558f5a2912014c619034200a45188a43036e0a3451d830d147900a61588ab1163a352c7558b270f86014c18f802e804f2dfc56f8ac314962c945ba80cb161d008e0cf81a1030602ca009c8170006067c3c8802f034200640098023004243bc06280550052207486380271de6448202acadf1586292c5878b75063e4962014c02900aa0c7c779906f0f8618443178a451d562dba02ac021058a2b2a014cac915ee41bc57840038eda00bc0d0857b0a8e1dd4011819f00421dcc023800307de3bcc7a480c5116222d43e9818f00520d0c5188659251e2ac405382d1155900a60629291149a2d349478b27014e147a001c547033e1dd40108773155628cc56f8ae106a645944568acb1e4e391c42983cf046e2b44320839f05e216240018ac9159e00b4045837700f9004e00987730af6151c0238055228e190467c8749155600a4570405580261dcc2bd80470e8e) (q (ReplayFast.packedGroup 5 0x1c0eb9051060e01d41ec88e28047000c04d800509c614840114051802a013c04d80050036068c0bb8022809f014400a40238022005c0118079041d012e0258049009d01160308044801b0204023847300ca0032040c09d008e11c4343806a80a30434028802708e5014e104801100d63cb402e802908ca06f404e40138076004c035801100a6019407a91150cd60202029c01100d602742ec868700a6003a040c3f30076004c1e780c12182235434f80f080a7011c014806b117211c42db8f2d04761a1c2ec802d0e4e1a7406b852300a60164352863f016e034a003d29307e6197c003407d806a008c8e0407b87460e6a03cc493091e140a03acfb9022e3f4a006c00d00f1018603a806080f321cc004406180160182020c09d00520d84020846480eb002c08b807480c301840938fc680eb018409e8fb480a300240878050808b01d4022405180a204ec0288079022e3a0a03cc14300a101de4a78e9280eb01d409d81211f4501d60a28045808a3e8409e8fac808b045c0938fba800301140004025804a0002039c16f000101c60b4800080330064000406f8daa000200bc017000101ae264800080d301dc000406784660002031c6c7000101864f5800080bf1e44000405da1de000202dc58100010166213800080ab0d4c00040538b8a0002027cd970001013689f800080971534000404989fa0002023c54f0001010e3b98000807f1db4000403b833e000201bc537000100a629a8000804f15b400040238bb2003a00fc0010a6a43bc0858464803b0004008854f003a365a009c1a1000100462b78000801b000429a8465021243ba005c5750001002682780018052053408f812b001600040a5800301724d4c1998194800300240e781390052053408f812b000204b405c8003001a017402681c5002246f40e6400d825600a40a6811f017200341c2821b039a004c1a281c480270004159812c801b03e40068001025a00a405c8f690095003600680f8802300a40a6811f0a620f2c00481cf000204b405c861d056600ec38481c4801f18240028602801b071400082b90259000600f812f0012073c000800b0ce2003c01480b90006046419985550256065460f80ce800300a40a6811f001a0004095837f079a0b840048f0d006e0042000c001001a00a4016814d000602ec0b28026800300a405c801f00ba052c095801f001200a40a6800d017200040e281d3002600fc049815502261ab498f901d02fa22a43cc80230d92027c0a0806104ce3c0a01fc00d0006052c014814d00461554106812b0052053460f809f0f8603b40af40378eb6073a009c02904b202e2006c153001a) (ReplayFast.packedGroup 4 0x18c0078b2500be00ba007c01f002201547f7806301920fac90e818b08220524007803f005d005e011801715862e4c0089165161d005e56f801100861bfc3918037000600bc00a800f009a055c71591788023005c00f80010022101c5248cfd03e5005e00f86970023007c0088a3f002e019c001401780060074024801b00160014268802d002d0076026801f007600bc0218a31149a018c5194011802200cc017803f003a012c001401d807e01340018059007e13540024011803e28fc3a3803b0006001c0078011001601da003c01f227a004402e9363100200e424a8007003640a401a400f80960012006c047003e00a447880f1005a005c249846501820c1c00740018002002c01e4001808e0114239800d0062009c04e800100390116013806d001a00c43498007041d00f6006803108a900e60148220806b012482e400782f2001a019c01f147d00c630080268057007c404400f8092004404e85d900d6027405d800e804f009c32f8010804f009c0148174804f009c32b8010804f009c01680110ca200ac01c803d002e124c001402b805218b42314027803e299a011c01f034500760468087005500561f78068800f1c9c24b8016800b011400e8015009e026c12280050486006c01380510076000c03d805b006200cc011803523c2))) (q (ReplayFast.packedGroup 3 0x4402380028023017c00180490e7200fc033803300e50006015800100520f3c037803f00a6000c0178017002a018c008801b15f22c9c01a801d04aa49dc69b81f100fd000600c8029031201340b88023004a016400080050082220c84e8036804b0094001401983120062007c045001e00ec5ad4047802a00ba022c027002d0006000807c803f007c038403d803e05aa01cc01f0002024200cc001003e006201bc01f00ad00d602388f080234a3c0084033803e2202018c2cb0021009e169801080430afc008401d80023fe200bc0010041003e0008021003e00040118017001e1bfc0218018801f2b7c0118ac31726) (q (ReplayFast.packedGroup 2 0x17c0114005801e00340c4802f00a600545568023212a2ad400392a5000a031400584aa800706240018022801b0084558400180020624008802303120064392803f009a000c006805c8033062400c8017005e018c0188b10801b003400f4019803600a4021804d000a00640169178803300f400440118056) (ReplayFast.packedGroup 1 0x8003000900060008003002e009c569400599fa00e2001c00900260172000c017000206240068003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35081 : (runProg 6 (evenMask 217) (s35081,get4 s35081 0) p35081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h35 h64 h76 h78 h80 h88 h98 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s35081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,Z4666,Z984,Z984⟩,⟨(R u93 Z1594 93),Z5225,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2673,(R Z6532 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z167 u12 12),Z3823,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1149 24),Z4826,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨(R u24 Z2856 24),(R (R Z6840 u98 98) u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4070 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1331,(R (R Z4954 u12 12) u76 76),Z1331,Z1331⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5735 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3051,(R Z7282 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z693 u16 16),Z4266,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,(R (R Z5045 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6114,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),Z4718,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1736 u33 33),(R Z5324 u124 124),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2757 u38 38),(R Z6606 u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,Z4888,Z1194,Z1194⟩,⟨Z2152,(R Z5503 u124 124),Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z6912,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R (R Z4974 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z5844 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7490,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z823 80),Z4366,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1489 93),(R Z5071 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R Z6232 u64 64),Z2522,Z2522⟩,⟨Z3352,(R (R Z7741 u98 98) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z4741 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u35 Z1827 35),(R Z5349 u124 124),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨(R u102 Z292 102),Z3984,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1212 24),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨Z2991,Z7017,Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4136 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1391,(R (R Z4992 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u45 Z2383 45),(R Z5872 u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R Z7524 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z883,Z4448,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5110 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),(R Z6372 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3430,(R Z7800 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3763,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1095,(R Z4781 u124 124),Z1095,Z1095⟩,⟨(R u102 Z1970 102),Z5408,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2827 103),Z6761,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u99 99),(R Z5644 u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3012,(R Z7106 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z555,Z4190,Z555,Z555⟩,⟨Z1411,(R (R Z5014 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2435,Z6004,Z2435,Z2435⟩,⟨Z3263,(R Z7556 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z933,Z4510,Z933,Z933⟩,⟨(R u29 Z1556 29),(R Z5183 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R Z6420 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z7842 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R Z4682 u124 124),Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5296,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2679 u124 124),(R Z6544 u98 98),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨(R u24 Z1155 24),Z4836,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),Z5469,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R (R Z6847 u64 64) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z380,(R (R Z4081 u12 12) u76 76),Z380,Z380⟩,⟨Z1337,(R (R Z4960 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u45 Z2297 45),Z5746,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3060,Z7307,Z3060,Z3060⟩⟩,⟨⟨Z724,Z4306,Z724,Z724⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5049 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u113 Z2509 113),(R Z6132 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z7705 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1006 24),(R Z4726 u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5328,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨Z2769,(R Z6624 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R Z1198 u88 88),Z4903,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2166,Z5527,Z2166,Z2166⟩,⟨Z2946,(R Z6949 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z459,(R (R (R Z4112 u12 12) u76 76) u124 124),Z459,Z459⟩,⟨Z1358,(R (R Z4978 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u45 Z2332 45),Z5852,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7495,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4384,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1493 93),(R Z5075 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R Z6256 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R (R Z7745 u98 98) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),(R (R Z4747 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨Z2805,(R Z6688 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,⟨(R u24 Z1216 24),(R (R Z4921 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u35 Z2206 35),Z5601,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R Z2995 u124 124),Z7054,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R Z4152 u78 78),Z512,Z512⟩,⟨Z1396,(R (R Z4998 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u45 Z2395 45),Z5968,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),(R Z7540 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z907,(R Z4460 u124 124),Z907,Z907⟩,⟨(R u29 Z1509 29),(R (R Z5135 u78 78) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),Z6379,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,(R Z7809 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1120,Z4788,Z1120,Z1120⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z5415 u124 124),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2831,Z6795,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2245,Z5658,Z2245,Z2245⟩,⟨Z3037,Z7165,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u76 76),Z4228,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1415,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1415,Z1415⟩,⟨(R (R Z2460 u16 16) u64 64),Z6016,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3298,(R Z7566 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z959,Z4565,Z959,Z959⟩,⟨(R u29 Z1566 29),(R Z5192 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2646,Z6432,Z2646,Z2646⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),Z4692,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1645,(R Z5304 u124 124),Z1645,Z1645⟩,⟨(R u113 Z2708 113),(R Z6556 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3855,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1161,Z4847,Z1161,Z1161⟩,⟨(R u109 Z2116 109),Z5490,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6862 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4094 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1344,(R (R Z4964 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z5772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,Z7313,Z3067,Z3067⟩⟩,⟨⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R Z6168 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7709 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1013,(R (R (R Z4733 u12 12) u76 76) u78 78),Z1013,Z1013⟩,⟨(R u35 Z1819 35),Z5335,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u102 Z2774 102),Z6632,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨(R u24 Z1204 24),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2178,Z5537,Z2178,Z2178⟩,⟨Z2963,Z6954,Z2963,Z2963⟩⟩,⟨⟨Z477,(R (R Z4118 u12 12) u76 76),Z477,Z477⟩,⟨Z1369,(R (R Z4984 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u45 Z2339 45),(R Z5861 u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z7500 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4414,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5083 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z6288,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,(R Z7750 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z4756 u78 78),Z1042,Z1042⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨(R u103 Z2816 103),(R Z6708 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4006,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1220 24),(R (R Z4925 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2219,Z5615,Z2219,Z2219⟩,⟨Z2999,(R Z7087 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z530,(R Z4172 u78 78),Z530,Z530⟩,⟨Z1403,(R (R Z5002 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u109 Z2411 109),Z5980,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,(R Z7544 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z923,Z4474,Z923,Z923⟩,⟨(R u93 Z1530 93),(R Z5155 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6392,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3463,(R Z7815 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1140,Z4802,Z1140,Z1140⟩,⟨(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),Z5421,(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104)⟩,⟨Z2840,Z6807,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4058 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1310,(R (R Z4946 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2254,Z5671,Z2254,Z2254⟩,⟨Z3043,(R Z7207 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z563 u76 76),(R Z4244 u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1422,(R (R Z5037 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u80 Z2474 80),Z6024,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3305,(R (R Z7589 u98 98) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z968,(R Z4580 u124 124),Z968,Z968⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2653,(R Z6494 u98 98),Z2653,Z2653⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z4702,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5316,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R (R Z6566 u64 64) u98 98),Z2734,Z2734⟩⟩,⟨⟨(R Z192 u76 76),Z3863,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1187,Z4866,Z1187,Z1187⟩,⟨Z2133,Z5499,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6876,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4101 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z4968 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z5785,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3075 u64 64),(R Z7375 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z776,Z4354,Z776,Z776⟩,⟨(R u93 Z1485 93),(R Z5057 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R Z6196 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7725,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4737 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u35 Z1823 35),Z5340,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2778,(R Z6652 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z3973 u12 12) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1208 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2185,Z5550,Z2185,Z2185⟩,⟨Z2979,(R Z6996 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z495,(R Z4126 u78 78),Z495,Z495⟩,⟨Z1382,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1382,Z1382⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z5866 u124 124),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3196,Z7516,Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5097 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),Z6360,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,(R (R Z7767 u64 64) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4770,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),Z5380,(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2820,Z6724,Z2820,Z2820⟩⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,⟨(R u24 Z1227 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2236 u99 99),(R Z5635 u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3005,Z7091,Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),(R Z4182 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1407,(R (R Z5008 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2421 109),(R Z5992 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3258,Z7550,Z3258,Z3258⟩⟩,⟨⟨Z929,Z4498,Z929,Z929⟩,⟨(R Z1552 u78 78),(R Z5177 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2602 113),Z6408,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3811,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1145 u88 88),Z4815,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),Z5447,(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨Z2846,(R Z6817 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4065 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,(R (R Z4950 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2269,(R Z5699 u124 124),Z2269,Z2269⟩,⟨(R Z3047 u124 124),(R Z7240 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4252,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1431,(R (R Z5041 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u49 Z2490 49),(R Z6064 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3312 u124 124),(R Z7609 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z972,Z4652,Z972,Z972⟩,⟨(R u93 Z1590 93),Z5212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2664,Z6512,Z2664,Z2664⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨(R u93 Z1595 93),Z5242,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2675 u124 124),(R (R Z6538 u98 98) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z173,Z3824,Z173,Z173⟩,⟨(R u24 Z1151 24),Z4828,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5462,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u24 Z2859 24),(R Z6841 u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4073 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1333,(R (R Z4955 u12 12) u76 76),Z1333,Z1333⟩,⟨(R (R Z2292 u76 76) u124 124),Z5738,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3054,Z7284,Z3054,Z3054⟩⟩,⟨⟨(R Z694 u16 16),Z4274,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1444,(R (R Z5046 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u113 Z2506 113),Z6116,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R Z7629 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z4720,Z1003,Z1003⟩,⟨(R (R Z1737 u33 33) u38 38),Z5325,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u102 Z2763 102),(R Z6608 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R Z4898 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z5509,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6918,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4108 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z4975 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5845,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7491 u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4368,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1490 93),(R Z5072 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z6240,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R (R Z7742 u98 98) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4744 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u35 Z1828 35),Z5350,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2789,(R Z6672 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R Z294 u78 78),Z3988,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1213 24),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u35 Z2197 35),Z5588,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2992,(R Z7021 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z509 u76 76),(R Z4142 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,(R (R Z4995 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u45 Z2385 45),Z5960,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R Z7525 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u29 Z1506 29),(R Z5114 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2574 u98 98),Z6376,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3451,(R Z7801 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3764,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u24 Z1107 24),Z4782,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u102 (R (R Z1971 u98 98) u101 101) 102) u104 104),(R Z5409 u124 124),(R (R u102 (R (R Z1971 u98 98) u101 101) 102) u104 104),(R (R u102 (R (R Z1971 u98 98) u101 101) 102) u104 104)⟩,⟨Z2828,Z6766,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z335 103),Z4044,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2241 u99 99),Z5645,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3016,(R (R Z7136 u64 64) u98 98),Z3016,Z3016⟩⟩,⟨⟨Z556,Z4200,Z556,Z556⟩,⟨Z1412,(R (R Z5015 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2446,Z6006,Z2446,Z2446⟩,⟨Z3292,Z7559,Z3292,Z3292⟩⟩,⟨⟨Z934,Z4512,Z934,Z934⟩,⟨(R u29 Z1557 29),(R (R Z5184 u78 78) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),Z6424,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,Z7844,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z990 24),(R Z4684 u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u80 Z1638 80),Z5298,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2680 u124 124),(R Z6546 u98 98),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z180,Z3847,Z180,Z180⟩,⟨(R u24 Z1156 24),Z4837,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2107 u33 33),Z5471,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2871,(R Z6856 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4082 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1341,(R (R Z4961 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u45 Z2298 45),Z5768,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3061,Z7309,Z3061,Z3061⟩⟩,⟨⟨(R Z745 u16 16),Z4310,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5050 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),(R Z6140 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z7706 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1007 24),(R Z4728 u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5329,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u102 Z2770 102),(R (R Z6626 u64 64) u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R Z1199 u88 88),(R (R (R Z4904 u12 12) u76 76) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2172,(R Z5529 u124 124),Z2172,Z2172⟩,⟨Z2958,(R Z6951 u104 104),Z2958,Z2958⟩⟩,⟨⟨Z465,(R (R Z4114 u12 12) u76 76),Z465,Z465⟩,⟨Z1359,(R (R Z4979 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R Z5854 u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z7497,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4406,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5077 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),Z6268,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R (R (R Z7747 u64 64) u98 98) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4748 u12 12) u76 76) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1832,Z5358,Z1832,Z1832⟩,⟨Z2809,Z6696,Z2809,Z2809⟩⟩,⟨⟨Z314,Z3996,Z314,Z314⟩,⟨(R u24 Z1217 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u35 Z2209 35),Z5610,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R Z2996 u124 124),Z7082,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z524,(R Z4162 u78 78),Z524,Z524⟩,⟨Z1400,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2398 45),Z5974,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),(R Z7541 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z920,Z4462,Z920,Z920⟩,⟨(R u29 Z1510 29),(R Z5136 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6380,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3458,(R Z7810 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨(R u102 (R (R Z1975 u98 98) u101 101) 102),(R Z5416 u124 124),(R u102 (R (R Z1975 u98 98) u101 101) 102),(R u102 (R (R Z1975 u98 98) u101 101) 102)⟩,⟨(R u103 Z2832 103),(R Z6798 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4054 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z3038,(R Z7169 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u76 76),Z4232,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1417,(R (R Z5019 u12 12) u76 76),Z1417,Z1417⟩,⟨(R (R Z2461 u16 16) u64 64),Z6018,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3299,(R Z7580 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨(R u29 Z1567 29),Z5195,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2649,Z6436,Z2649,Z2649⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z4694,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1648 80),Z5305,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2714 113),(R Z6558 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3856,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1167,Z4849,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5493,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6863,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R Z4096 u12 12) u76 76),Z406,Z406⟩,⟨Z1345,(R (R Z4965 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2314 109),(R Z5776 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3068,Z7314,Z3068,Z3068⟩⟩,⟨⟨(R u80 Z755 80),Z4326,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1477 29),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z6180,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R (R Z7711 u64 64) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,(R (R Z4734 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u35 Z1820 35),(R Z5337 u124 124),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2775,Z6636,Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3883,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1205 24),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2181,Z5544,Z2181,Z2181⟩,⟨Z2965,Z6957,Z2965,Z2965⟩⟩,⟨⟨Z478,(R (R Z4120 u12 12) u76 76),Z478,Z478⟩,⟨Z1370,(R (R Z4985 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u109 Z2356 109),(R Z5863 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3182 u64 64),(R Z7512 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5085 u78 78) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R Z6292 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R (R Z7753 u64 64) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4761 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5377,Z1864,Z1864⟩,⟨Z2817,(R Z6712 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z324 u39 39),Z4012,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1221 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2222,Z5616,Z2222,Z2222⟩,⟨Z3000,Z7088,Z3000,Z3000⟩⟩,⟨⟨Z531,(R Z4176 u78 78),Z531,Z531⟩,⟨Z1404,(R (R Z5005 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u109 Z2412 109),Z5986,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3242,(R (R Z7545 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z924,Z4476,Z924,Z924⟩,⟨(R u93 Z1531 93),(R Z5173 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6396,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3465,(R (R Z7816 u64 64) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z147,Z3795,Z147,Z147⟩,⟨(R Z1142 u88 88),Z4803,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),Z5433,(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104)⟩,⟨Z2841,(R Z6810 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4060 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,(R (R Z4947 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2256,Z5693,Z2256,Z2256⟩,⟨Z3044,Z7209,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4246,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1424,(R (R Z5038 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u80 Z2477 80),(R Z6026 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3306,(R Z7590 u98 98),Z3306,Z3306⟩⟩,⟨⟨Z969,Z4584,Z969,Z969⟩,⟨(R u93 Z1581 93),(R Z5205 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2654,(R Z6496 u98 98),Z2654,Z2654⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨(R (R Z1733 u33 33) u38 38),Z5317,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2743,(R (R Z6568 u64 64) u98 98),Z2743,Z2743⟩⟩,⟨⟨(R Z193 u76 76),Z3866,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1190,Z4885,Z1190,Z1190⟩,⟨Z2136,(R Z5500 u124 124),Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6887,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4102 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z4969 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u109 Z2320 109),(R Z5787 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),(R Z7382 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4358 u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1486 93),(R Z5067 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z7726 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R (R Z4738 u12 12) u76 76),Z1024,Z1024⟩,⟨(R u35 Z1824 35),Z5341,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u102 Z2779 102),Z6656,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z285,(R (R Z3974 u12 12) u76 76),Z285,Z285⟩,⟨(R u24 Z1209 24),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2186 u98 98),Z5577,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2982,(R (R Z7000 u64 64) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z505,(R Z4130 u78 78),Z505,Z505⟩,⟨Z1383,(R (R Z4989 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u109 Z2361 109),(R Z5867 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3197,Z7520,Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5100 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),(R Z6362 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,(R Z7797 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4771,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1868 u98 98) u99 99),Z5381,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u103 Z2821 103),(R Z6730 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4034,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,(R (R Z4932 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2237 u99 99),Z5636,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3006,Z7092,Z3006,Z3006⟩⟩,⟨⟨Z550,(R Z4184 u78 78),Z550,Z550⟩,⟨Z1408,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1408,Z1408⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5998 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3259,(R Z7551 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z930,(R Z4502 u124 124),Z930,Z930⟩,⟨Z1553,(R (R Z5180 u78 78) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2603 113),(R Z6410 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7831 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3813,Z164,Z164⟩,⟨Z1146,Z4816,Z1146,Z1146⟩,⟨Z2047,Z5449,Z2047,Z2047⟩,⟨(R u24 Z2847 24),(R Z6831 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z357,(R (R Z4066 u12 12) u76 76),Z357,Z357⟩,⟨Z1328,(R (R Z4951 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2270,Z5701,Z2270,Z2270⟩,⟨(R Z3048 u124 124),Z7245,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1434 u12 12),(R (R Z5042 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2491 49),Z6080,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3313 u124 124),(R (R Z7611 u64 64) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z979,Z4660,Z979,Z979⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2666,Z6520,Z2666,Z2666⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,Z4672,Z986,Z986⟩,⟨Z1604,Z5273,Z1604,Z1604⟩,⟨(R Z2676 u124 124),(R (R Z6540 u98 98) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z174,Z3825,Z174,Z174⟩,⟨(R u24 Z1152 24),Z4831,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2055 u39 39),Z5466,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2861 u64 64),(R Z6842 u98 98),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4074 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1335,(R (R Z4956 u12 12) u76 76),Z1335,Z1335⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5740 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3055,Z7285,Z3055,Z3055⟩⟩,⟨⟨(R Z695 u16 16),Z4296,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1450,(R (R Z5047 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u113 Z2507 113),Z6120,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R (R Z7689 u98 98) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z4722 u124 124),Z1004,Z1004⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5326,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨Z2764,(R Z6616 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R Z4901 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2159,Z5511,Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z6946,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1356,Z1356⟩,⟨Z2329,Z5846,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4374,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1491 93),(R Z5073 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7743 u98 98) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R (R Z4745 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1829,Z5351,Z1829,Z1829⟩,⟨Z2796,Z6682,Z2796,Z2796⟩⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,⟨(R u24 Z1214 24),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u35 Z2198 35),Z5593,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R Z2993 u124 124),Z7029,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4148 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,(R (R Z4996 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u45 Z2386 45),Z5962,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R Z7529 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z904,Z4452,Z904,Z904⟩,⟨(R u29 Z1507 29),(R Z5123 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z6377,Z2575,Z2575⟩,⟨Z3452,(R (R Z7802 u64 64) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),Z4783,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104),Z5410,(R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104),(R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104)⟩,⟨(R u103 Z2829 103),Z6772,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4046,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z5646,Z2242,Z2242⟩,⟨Z3018,(R Z7145 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4206,Z557,Z557⟩,⟨Z1413,(R (R Z5016 u12 12) u76 76),Z1413,Z1413⟩,⟨(R (R Z2458 u16 16) u64 64),Z6008,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,Z7564,Z3293,Z3293⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R u29 Z1564 29),(R Z5189 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,Z6426,Z2628,Z2628⟩,⟨Z3503,Z7846,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3596,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z991,Z4686,Z991,Z991⟩,⟨(R u80 Z1642 80),Z5302,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2681,(R Z6548 u98 98),Z2681,Z2681⟩⟩,⟨⟨Z183,Z3849,Z183,Z183⟩,⟨(R u24 Z1158 24),Z4839,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z5472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R Z6857 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4084 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1342,(R (R Z4962 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u45 Z2302 45),Z5770,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3062,(R Z7310 u98 98),Z3062,Z3062⟩⟩,⟨⟨(R Z746 u16 16),Z4314,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5051 u12 12) u76 76) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7707 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u24 Z1008 24),Z4730,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5330,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u102 Z2772 102),(R (R Z6628 u64 64) u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z255,Z3880,Z255,Z255⟩,⟨(R u24 Z1202 24),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2174,Z5530,Z2174,Z2174⟩,⟨Z2959,Z6952,Z2959,Z2959⟩⟩,⟨⟨Z466,(R (R Z4116 u12 12) u76 76),Z466,Z466⟩,⟨Z1360,(R (R Z4980 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u45 Z2335 45),Z5856,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),Z7498,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R Z4410 u124 124),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1495 93),(R Z5078 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z6272,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z7748 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3726,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1040 u88 88),(R (R Z4749 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z5371,Z1833,Z1833⟩,⟨(R Z2810 u39 39),(R Z6700 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z321,Z3998,Z321,Z321⟩,⟨(R u24 Z1218 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2212,Z5613,Z2212,Z2212⟩,⟨Z2997,Z7084,Z2997,Z2997⟩⟩,⟨⟨Z525,(R Z4164 u78 78),Z525,Z525⟩,⟨Z1401,(R (R Z5000 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u109 Z2409 109),Z5976,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),(R Z7542 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,Z4466,Z921,Z921⟩,⟨(R u93 Z1527 93),(R Z5141 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R (R Z7811 u64 64) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z4792,Z1131,Z1131⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5417,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u103 Z2833 103),Z6800,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z343,(R (R Z4056 u12 12) u76 76),Z343,Z343⟩,⟨Z1304,(R (R Z4942 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2248,(R Z5669 u124 124),Z2248,Z2248⟩,⟨Z3041,Z7202,Z3041,Z3041⟩⟩,⟨⟨(R Z561 u76 76),Z4238,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1418,(R (R Z5020 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u80 Z2468 80),Z6020,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3300,Z7582,Z3300,Z3300⟩⟩,⟨⟨Z962,Z4576,Z962,Z962⟩,⟨(R u29 Z1568 29),Z5196,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2651,Z6444,Z2651,Z2651⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),Z4696,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1651 80),Z5306,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2720 113),(R Z6560 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨Z1174,Z4864,Z1174,Z1174⟩,⟨(R u109 Z2122 109),Z5495,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6868 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4098 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R (R Z4966 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u109 Z2316 109),Z5777,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3072,(R Z7319 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z757 80),Z4346,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2515 113),Z6192,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z7719,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R (R Z4735 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u35 Z1821 35),Z5338,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u102 Z2776 102),Z6644,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z276,Z3885,Z276,Z276⟩,⟨(R u24 Z1206 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2183 u98 98),Z5547,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2970,(R Z6958 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R Z481 u12 12),(R Z4122 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1376,(R (R Z4986 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5864,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3183,(R Z7514 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4418,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5086 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3390,(R (R Z7758 u64 64) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z4765 u78 78) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u104 104),Z5378,(R (R (R Z1865 u98 98) u99 99) u104 104),(R (R (R Z1865 u98 98) u99 99) u104 104)⟩,⟨Z2818,Z6713,Z2818,Z2818⟩⟩,⟨⟨(R Z325 u39 39),Z4026,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1224 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2225,Z5633,Z2225,Z2225⟩,⟨Z3002,Z7089,Z3002,Z3002⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4178 u78 78) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1405,(R (R Z5006 u12 12) u76 76),Z1405,Z1405⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5988,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3243,Z7546,Z3243,Z3243⟩⟩,⟨⟨Z926,Z4490,Z926,Z926⟩,⟨(R u93 Z1533 93),(R Z5174 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),(R Z6398 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R (R Z7817 u64 64) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨(R Z1143 u88 88),Z4813,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),Z5436,(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104)⟩,⟨Z2843,Z6811,Z2843,Z2843⟩⟩,⟨⟨Z347,(R (R Z4062 u12 12) u76 76),Z347,Z347⟩,⟨Z1322,(R (R Z4948 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2259,Z5694,Z2259,Z2259⟩,⟨Z3045,Z7213,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4248,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1426,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1426,Z1426⟩,⟨(R u80 Z2480 80),(R Z6028 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3310,(R (R Z7596 u64 64) u98 98),Z3310,Z3310⟩⟩,⟨⟨Z970,Z4586,Z970,Z970⟩,⟨(R u93 Z1582 93),Z5206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2660,(R Z6504 u104 104),Z2660,Z2660⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R Z4712 u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1734 u33 33) u38 38),Z5320,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2749,(R Z6602 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1192,(R Z4886 u124 124),Z1192,Z1192⟩,⟨Z2150,Z5501,Z2150,Z2150⟩,⟨(R u113 Z2927 113),(R Z6893 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4104 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R (R Z4972 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u109 Z2321 109),Z5788,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),Z7390,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z812 80),Z4362,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1487 93),(R Z5068 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),Z6224,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z4739 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u35 Z1825 35),Z5342,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u102 Z2780 102),Z6660,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z3976 u12 12) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1210 24),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2187 u98 98),(R Z5578 u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2989,(R Z7009 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4132 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1388,(R (R Z4990 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5868,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3205,(R Z7521 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4444,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5101 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),(R Z6364 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,(R Z7798 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3761,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u93 Z1083 93),Z4772,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5398,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2822,(R Z6740 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z332,Z4036,Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z5638,Z2238,Z2238⟩,⟨Z3009,Z7093,Z3009,Z3009⟩⟩,⟨⟨Z551,(R Z4186 u78 78),Z551,Z551⟩,⟨Z1409,(R (R Z5010 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6000 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩,⟨⟨Z931,(R Z4504 u124 124),Z931,Z931⟩,⟨(R u29 Z1554 29),(R Z5181 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),(R Z6412 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R Z7832 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3816,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1147 u88 88),(R Z4823 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2048,Z5452,Z2048,Z2048⟩,⟨(R u24 Z2850 24),Z6832,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4068 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1329,(R (R Z4952 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2273,Z5716,Z2273,Z2273⟩,⟨(R Z3049 u124 124),Z7275,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z688,Z4258,Z688,Z688⟩,⟨(R Z1437 u12 12),(R (R Z5043 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2492 49),Z6084,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3315 u124 124),(R Z7617 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z980,(R Z4662 u124 124),Z980,Z980⟩,⟨(R u93 Z1592 93),Z5217,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2667,Z6524,Z2667,Z2667⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z4680,Z988,Z988⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R Z2678 u124 124),(R Z6542 u98 98),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z177,Z3829,Z177,Z177⟩,⟨(R u24 Z1154 24),(R Z4835 u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨Z2867,(R Z6845 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4078 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1336,(R (R Z4959 u12 12) u76 76),Z1336,Z1336⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5744 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3056,(R Z7291 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z696,(R Z4302 u124 124),Z696,Z696⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5048 u12 12) u76 76) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2508 113),(R Z6130 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R Z7690 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R Z4724 u124 124),Z1005,Z1005⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5327,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u102 Z2768 102),(R Z6620 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z244 u101 101),Z3877,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1197 u88 88),(R Z4902 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2165,Z5526,Z2165,Z2165⟩,⟨Z2942,Z6948,Z2942,Z2942⟩⟩,⟨⟨Z455,(R (R (R Z4110 u12 12) u76 76) u124 124),Z455,Z455⟩,⟨Z1357,(R (R Z4977 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2330 45),Z5849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7494,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4378,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1492 93),(R Z5074 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),Z6252,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R (R Z7744 u98 98) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),(R (R Z4746 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,Z5353,Z1830,Z1830⟩,⟨Z2802,Z6684,Z2802,Z2802⟩⟩,⟨⟨Z302,Z3992,Z302,Z302⟩,⟨(R u24 Z1215 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2199,(R Z5595 u124 124),Z2199,Z2199⟩,⟨(R Z2994 u124 124),Z7039,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4149 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1395,(R (R Z4997 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u45 Z2394 45),Z5966,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R Z7539 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z906,(R Z4458 u124 124),Z906,Z906⟩,⟨(R u29 Z1508 29),(R Z5127 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2576 49),Z6378,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R (R Z7807 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),Z4784,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u102 (R (R Z1973 u98 98) u101 101) 102) u104 104),Z5411,(R (R u102 (R (R Z1973 u98 98) u101 101) 102) u104 104),(R (R u102 (R (R Z1973 u98 98) u101 101) 102) u104 104)⟩,⟨(R u103 Z2830 103),Z6793,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z340,(R (R (R Z4050 u12 12) u76 76) u78 78),Z340,Z340⟩,⟨(R u93 Z1292 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2243,(R Z5647 u124 124),Z2243,Z2243⟩,⟨Z3023,(R (R Z7151 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨Z558,Z4216,Z558,Z558⟩,⟨Z1414,(R (R Z5017 u12 12) u76 76),Z1414,Z1414⟩,⟨(R (R Z2459 u16 16) u64 64),Z6014,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z7565 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z941,Z4548,Z941,Z941⟩,⟨(R u29 Z1565 29),(R (R Z5191 u78 78) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,⟨Z3505,(R Z7848 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z4690,Z992,Z992⟩,⟨(R u80 Z1644 80),Z5303,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2682 49),(R Z6552 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1160,(R Z4846 u124 124),Z1160,Z1160⟩,⟨(R u109 Z2115 109),Z5489,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6860 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4093 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1343,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1343,Z1343⟩,⟨(R u45 Z2312 45),(R Z5771 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3066,(R Z7312 u104 104),Z3066,Z3066⟩⟩,⟨⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),Z6148,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7708 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,Z4732,Z1009,Z1009⟩,⟨Z1818,Z5333,Z1818,Z1818⟩,⟨Z2773,Z6630,Z2773,Z2773⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨(R u24 Z1203 24),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2175,Z5531,Z2175,Z2175⟩,⟨Z2962,Z6953,Z2962,Z2962⟩⟩,⟨⟨Z476,(R (R Z4117 u12 12) u76 76),Z476,Z476⟩,⟨Z1368,(R (R Z4981 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u45 Z2336 45),Z5859,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3180 u64 64),Z7499,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z830,(R Z4412 u124 124),Z830,Z830⟩,⟨(R u93 Z1496 93),(R Z5082 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z6280,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R Z7749 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z88,Z88⟩,⟨(R Z1041 u88 88),(R (R Z4750 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5372,Z1834,Z1834⟩,⟨Z2815,(R Z6706 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z322 u39 39),Z4002,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1219 24),(R (R Z4924 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2218,(R Z5614 u124 124),Z2218,Z2218⟩,⟨(R Z2998 u124 124),(R Z7085 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z529,(R Z4166 u78 78),Z529,Z529⟩,⟨Z1402,(R (R Z5001 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5978,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u64 64),(R Z7543 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z922,Z4468,Z922,Z922⟩,⟨(R u93 Z1528 93),(R Z5146 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2586 49),Z6388,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,(R Z7812 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,Z4794,Z1139,Z1139⟩,⟨(R u103 Z2023 103),Z5420,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2835,(R Z6805 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4057 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R (R Z4945 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2253,Z5670,Z2253,Z2253⟩,⟨Z3042,Z7204,Z3042,Z3042⟩⟩,⟨⟨(R Z562 u76 76),Z4240,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1420,(R (R Z5036 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u80 Z2471 80),Z6022,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3304,Z7586,Z3304,Z3304⟩⟩,⟨⟨Z967,(R Z4578 u124 124),Z967,Z967⟩,⟨(R u29 Z1569 29),Z5197,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2652,(R Z6448 u64 64),Z2652,Z2652⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R Z4700 u124 124),Z997,Z997⟩,⟨(R Z1654 u88 88),(R Z5311 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2731 u101 101),(R Z6564 u98 98),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1186,(R Z4865 u124 124),Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z5498,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z6873 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4100 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1347,(R (R Z4967 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z5784,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R Z7370 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4352,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1484 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R Z6194 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,(R (R Z4736 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u35 Z1822 35),Z5339,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u102 Z2777 102),Z6648,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3886,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1207 24),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2184 u98 98),Z5549,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2978,Z6987,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R Z4124 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1380,(R (R Z4987 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z5865,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z7515,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4420,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R Z5087 u78 78),Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,(R Z7761 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3758,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u93 Z1076 93),(R Z4767 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),(R Z5379 u124 124),(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6723 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,⟨(R u24 Z1225 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2231,Z5634,Z2231,Z2231⟩,⟨Z3003,Z7090,Z3003,Z3003⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4180 u78 78) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1406,(R (R Z5007 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R Z5990 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3245,Z7549,Z3245,Z3245⟩⟩,⟨⟨Z927,Z4492,Z927,Z927⟩,⟨(R u93 Z1535 93),(R Z5176 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6400 u64 64),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3489,(R Z7822 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3800,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1144 u88 88),Z4814,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5438,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u24 Z2844 24),Z6812,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z353,(R (R Z4064 u12 12) u76 76),Z353,Z353⟩,⟨Z1323,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1323,Z1323⟩,⟨(R Z2266 u12 12),Z5697,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3046 u124 124),Z7224,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4250,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1428,(R (R Z5040 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2482 u104 104),Z6048,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3311 u124 124),(R Z7605 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z971,Z4588,Z971,Z971⟩,⟨(R u93 Z1583 93),Z5207,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2661,Z6508,Z2661,Z2661⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z4716,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5322,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2752,(R Z6604 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z4887,Z1193,Z1193⟩,⟨Z2151,Z5502,Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z6900 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4105 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z4973 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z5842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7397 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z813 80),Z4364,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1488 93),(R (R Z5070 u78 78) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),(R Z6230 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R Z7732 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R (R Z4740 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u35 Z1826 35),Z5345,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2782,Z6664,Z2782,Z2782⟩⟩,⟨⟨(R u102 Z289 102),(R Z3980 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1211 24),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2188 u98 98),Z5579,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2990,(R (R Z7015 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4134 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1390,(R (R Z4991 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2382,(R Z5870 u124 124),Z2382,Z2382⟩,⟨Z3206,(R (R Z7523 u98 98) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5103 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),(R Z6370 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3427,(R Z7799 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,Z4774,Z1091,Z1091⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z5403,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R u103 Z2823 103),(R Z6747 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4038 u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1278,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1278,Z1278⟩,⟨(R Z2239 u99 99),Z5643,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3011,(R Z7094 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z554,(R Z4188 u78 78),Z554,Z554⟩,⟨Z1410,(R (R Z5011 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2424 109),Z6002,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3261,Z7555,Z3261,Z3261⟩⟩,⟨⟨Z932,Z4506,Z932,Z932⟩,⟨(R u29 Z1555 29),(R Z5182 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),(R Z6418 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,Z7835,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3821,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1148,Z4824,Z1148,Z1148⟩,⟨Z2049,Z5457,Z2049,Z2049⟩,⟨(R u24 Z2853 24),Z6833,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z360,(R (R Z4069 u12 12) u76 76),Z360,Z360⟩,⟨Z1330,(R (R Z4953 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2279,Z5732,Z2279,Z2279⟩,⟨(R Z3050 u124 124),Z7280,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4261,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1440,Z1440⟩,⟨(R u49 Z2498 49),(R Z6100 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3316 u124 124),(R Z7622 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z983,(R Z4664 u124 124),Z983,Z983⟩,⟨(R u93 Z1593 93),Z5223,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2670,Z6528,Z2670,Z2670⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35081 ok35081)
