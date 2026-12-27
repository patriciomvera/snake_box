import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 8264925058224903012382) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 9932767252) (lf 57729796874311) (lf 57729796874311)) (lf 129758144315562)) (node (node (lf 9740061023700435124228) (lf 774708756708950046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 7527136368864564609070) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 134151425392676) (lf 62127843418185) (lf 62127843418185)) (lf 7852564533)) (node (node (lf 11745222791) (lf 6715425569931664982032) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 85221681070094) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 16509747280) (lf 6510288983) (lf 6510288983)) (lf 17249050865)) (node (node (lf 118209782145159) (lf 105564793733166) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564855) (lf 1098953083654373384) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1044943972181082182) (lf 1892515) (lf 1892515)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 9298167906335885885470) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1062930883168305172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 130307900154029)) (node (node (lf 13490266249) (lf 900818892459933748) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 9298023803242437673012) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 127554489745446) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 79724123619464) (lf 7822320286348798918672) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 13154607172) (lf 516157) (lf 516157)) (node (lf 680011) (lf 2097262) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 86441664369572064459407374) (lf 138550545711156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 108861046964236) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1099005860212703312) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 954842291477438480) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 7896107275837910876200) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 108861718052886) (lf 1663115) (lf 1663115)) (lf 9298240007367613317292)) (node (node (lf 42334217707533) (lf 94567664025616) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 7527172407557188288576) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1044926379995103270) (lf 134705007206597) (lf 134705007206597)) (lf 7852597305)) (node (node (lf 14295408787) (lf 105563719991326) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 1044942876092203076) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 129749620490296) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 1351717) (lf 112163608428616) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 140746884317196) (lf 112713432342661) (lf 112713432342661)) (lf 7986798663) (lf 3490125))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 8855220876281263800364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 1107967979624726550) (lf 130306960629957) (lf 130306960629957)) (lf 17181843692)) (node (node (lf 17043571204107) (lf 6641584550441164013584) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 9298167929425630068808) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 13153992772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 10256777044239291965458) (lf 123156577386536) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685058221) (lf 9127460872) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 891820484265033796) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 140747018272782) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132506789404873) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 127005338427527) (lf 9297969747952281223198) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 134150351650836) (lf 57729259986953) (lf 57729259986953)) (lf 62129722662957)) (node (node (lf 9740205152083120300038) (lf 864780749256523806) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142112669538808283150) (lf 7527172397661583638574) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843418129) (lf 1044925280483213348) (lf 62127843418129) (lf 62127843418129)) (lf 139104664576181)) (node (node (lf 9346855575561) (lf 8264952072126085890064) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 10403102742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 901208) (lf 5973385289) (lf 5973385289)) (lf 17248952513)) (node (node (lf 1237129) (lf 117659421818926) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 1153049057083326472) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1044943972181147718) (lf 1990851) (lf 1990851)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 9297933724652820332584) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 81371243151380) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091597)) (node (node (lf 9597722763) (lf 963877534855512118) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 9298113875234985246772) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 882796790993584166) (lf 16309182611) (lf 16309182611)) (lf 135805995245751)) (node (node (lf 10134659219) (lf 8855355968876922372112) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 15570526312) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 107757508788280) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 1581215) (lf 116560447045686) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 129751768203276) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1108013059601662040) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 9298077839840896450600) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 10067230742) (lf 59928551710789) (lf 59928551710789)) (lf 13503521126143666995246)) (node (node (lf 112711552835723) (lf 105562780467216) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 7896125303430559924288) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 9003056034351061729318) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693418338862825528)) (node (node (lf 14295670933) (lf 117658348077086) (lf 14295670933) (lf 14295670933)) (node (lf 1400987) (lf 127553751547984) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 127550328864824) (lf 14832804045) (lf 14832804045)) (lf 3162391)) (node (node (lf 88255274378863047984037892) (lf 131954818023496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 9076473702282449567758) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 3244369))) (node (node (node (lf 10134560903) (lf 13691805772) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 7896071249239915102252) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 82470754779158) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577896691)) (node (node (lf 9961448974183116652550) (lf 6420241635954756255760) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 30239992635415) (lf 9298239993616737894484) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 17181474884) (lf 135804116164807) (lf 135804116164807)) (lf 141304224653501)) (node (node (lf 12282159251) (lf 98967589650476) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 134149546344456) (lf 1564735) (lf 1564735)) (node (lf 17181712604) (lf 107758045757508) (lf 17181712604) (lf 17181712604)) (lf 3260711)) (node (node (lf 8412526040113556504708) (lf 138554572243056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1153055654555844622) (lf 15503794375) (lf 15503794375)) (lf 132506789388457) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 7896071241543333707806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745221) (lf 81369766494228) (lf 57730333745221) (lf 57730333745221)) (lf 68726792233005)) (node (node (lf 13490004103) (lf 810740302842593320) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 8265105211006091182126) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 891802892078989348) (lf 62128917192721) (lf 62128917192721)) (lf 139104664330421)) (node (node (lf 1224988445433233416) (lf 7822239221555506102288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655861) (lf 11141341222) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 129757942218856) (lf 761939) (lf 761939)) (lf 141303419248833)) (node (node (lf 1302683) (lf 100067638165556) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 666609716570521612) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 9003056051943247773766) (lf 7315726437) (lf 7315726437)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 7822230227550390878248) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 1153051256911921172) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573)) (node (node (lf 13624270987) (lf 1135017068199903304) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 7896071254737473241142) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1044926379994841126) (lf 48933972254741) (lf 48933972254741)) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 9298113855443775946768) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 16510050422) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1098986069003108408) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 1843393) (lf 138550679928886) (lf 1843393) (lf 1843393)) (node (lf 42336097181701) (lf 882782497342423052) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 140753326932056) (lf 16443547813) (lf 16443547813)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 11677491246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 9298167911833444024360) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 82469278122006) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 117657408552976) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 8855392024062220468288) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653250196) (lf 720952) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1024123)) (node (node (lf 30238650327059) (lf 94569274638376) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575917) (lf 78074452492296) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 127550731649080) (lf 6510338135) (lf 6510338135)) (lf 3359007)) (node (node (lf 95119098552453) (lf 123158993305676) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 9530114062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108013067185733798) (lf 3359063))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 9298113870836938735660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 11006312484) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577880243)) (node (node (lf 9731956871) (lf 7527046280379342618640) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 85221278679048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254360342726) (lf 13288456262) (lf 135254360342726) (lf 135254360342726)) (lf 1153060608667254972)) (node (node (lf 14429708439) (lf 112161729380396) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 8560172030501967134728) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1044942872669519940) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 56628540203047) (lf 8264898036627138740254) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 738671708655091732) (lf 14430036103) (lf 14430036103)) (lf 1080992019110461608) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 7896161313535881281566) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 882786896731209748) (lf 48933703852041) (lf 48933703852041)) (lf 132507057873101)) (node (node (lf 13490004101) (lf 918841537910636588) (lf 13490004101) (lf 13490004101)) (node (lf 104465350082702) (lf 9297978767246163886132) (lf 104465350082702) (lf 104465350082702)) (node (lf 1728595) (lf 11140530214) (lf 1728595) (lf 1728595)) (lf 1135041812513849524)) (node (node (lf 79724190736521) (lf 7527136352371890192400) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 91269867700262) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 17181769832) (lf 778323) (lf 778323)) (lf 3219847)) (node (node (lf 10551816850382935736334) (lf 116560312827956) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248559293) (lf 738667310608580620) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 134148203937872) (lf 7315693605) (lf 7315693605)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 774708755769425936) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 7822239234749645635624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 747680007421476886) (lf 1679563) (lf 1679563)) (lf 9298240007368016167084)) (node (node (lf 42332338626571) (lf 1135030262339436640) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412517) (lf 7822338321638029361206) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 891803991590617126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986815065)) (node (node (lf 46732801122309) (lf 94568603549726) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548467) (lf 10402529336) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1044943972181000248) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 1351843) (lf 117660629778496) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 8560172032700990390284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1153055660595642472) (lf 7047274567) (lf 7047274567)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 7379481350381815316524) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 891795194960723990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792527921232)) (node (node (lf 918828891648401546) (lf 7084261372214724771856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675319574676) (lf 8855355999663247949896) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254295) (lf 16375513144) (lf 65426915254295) (lf 65426915254295)) (lf 14020088513050675347516)) (node (node (lf 47830836371463) (lf 105564391079976) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107757) (lf 91268592222216) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 1099008059235991608) (lf 53332555800657) (lf 53332555800657)) (lf 3490079)) (node (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 135249460641806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584161865) (lf 3277145))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 7379517380278345973806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1654926) (lf 11006574628) (lf 1654926) (lf 1654926)) (lf 7852679221)) (node (node (lf 10671480971) (lf 7084333429808762830864) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418983) (lf 9396248588) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 15570108496) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17181884606)) (node (node (lf 118208171532435) (lf 131952938975276) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 8560181037701221892104) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 140750642413636) (lf 1876131) (lf 1876131)) (lf 3522861)) (node (node (lf 88859811120685952352403462) (lf 7379472335485979164702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8560036929110215540756) (lf 48933166964805) (lf 48933166964805)) (lf 1080992018976014504) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 7084360459103108497438) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 9932832788) (lf 44535120453641) (lf 44535120453641)) (lf 1941613)) (node (node (lf 9740205138888510980100) (lf 783715955963707422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 7822284274044454305838) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388905489) (lf 135250937036836) (lf 44535388905489) (lf 44535388905489)) (lf 7852433461)) (node (node (lf 11745353871) (lf 7084360451406527102992) (lf 11745353871) (lf 11745353871)) (node (lf 855784546461073558) (lf 747682760227078164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401673) (lf 2097232) (lf 5973401673) (lf 5973401673)) (lf 17249050849)) (node (node (lf 7896026205551422750854) (lf 109962840309806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 140746615816200) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1098987168514834502) (lf 1990891) (lf 1990891)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 7527046293573482151976) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 140747421122580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104396091621)) (node (node (lf 7379454313395251101828) (lf 1008905283517022260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3691405331) (lf 7527172400960118521908) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 134151559610406) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 1204243) (lf 7896107262643771342864) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 13288824902) (lf 499763) (lf 499763)) (node (lf 1007691) (lf 135256305746036) (lf 1007691) (lf 1007691)) (lf 3350935)) (node (node (lf 10671546511) (lf 105565330604086) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 9395896332) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1108019656671526992) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 1134996725959720976) (lf 13221568645) (lf 13221568645)) (node (lf 3154468875) (lf 8855337967672552390696) (lf 3154468875) (lf 3154468875)) (node (lf 15772246155) (lf 10066984982) (lf 15772246155) (lf 15772246155)) (lf 62129856929839)) (node (node (lf 42334217674757) (lf 95667175669776) (lf 42334217674757) (lf 42334217674757)) (node (lf 93089501971846011145191444) (lf 7822320312737077985344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1062940778773020710) (lf 121510330671253) (lf 121510330671253)) (lf 7852466233)) (node (node (lf 117110136283283) (lf 109961766567966) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 108862053744710) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 7382630456) (lf 15101305045) (lf 15101305045)) (lf 3522833)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 82472901722126) (lf 125908377215173) (lf 125908377215173)) (lf 6912794663) (lf 3539277))) (node (node (node (lf 4764917767) (lf 13422362691) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 7084360466799689891884) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 140747555340310) (lf 121509793800333) (lf 121509793800333)) (lf 17181843688)) (node (node (lf 25840603766799) (lf 6715371526736136437776) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 9298113888429124780108) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 13154058308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304224719069)) (node (node (lf 10256777044238822162438) (lf 131952670539816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 9127526408) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 8560181070686570725444) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 138552827412566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 882783598196326414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789404841) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 7084369466302363254814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 17181081620) (lf 48933703852101) (lf 48933703852101)) (lf 68727060930637)) (node (node (lf 9740205152083120300036) (lf 1008913529518686238) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594852390) (lf 7822320302841473335342) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192777) (lf 1098968476816965668) (lf 62128917192777) (lf 62128917192777)) (lf 134706483601589)) (node (node (lf 44531361898509) (lf 9297969740255699828752) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220062870) (lf 85222217941014) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288969) (lf 16375513176) (lf 6510288969) (lf 6510288969)) (lf 17248821441)) (node (node (lf 1220745) (lf 123156980039726) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 78074720927756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 108859033845830) (lf 1990819) (lf 1990819)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7379481348182792060968) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1098959680724205588) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091565)) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 9298167918430513791028) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 891803990382542886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781975)) (node (node (lf 12013707411) (lf 9298077826646756917264) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 15838961772) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 107758045659192) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 1843359) (lf 117659958689846) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 9396142092) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 140753058463832) (lf 15906676933) (lf 15906676933)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 8265096200508301541416) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 135249997512726) (lf 59928551710733) (lf 59928551710733)) (lf 1974385)) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573477) (lf 8855355995265201438784) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 13153894456) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1693418338862694456)) (node (node (lf 117110136283269) (lf 123155906297886) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295240175770) (lf 127553751547992) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 134148203937848) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 88255274414891845003001860) (lf 138551887888456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 90169483231246) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 3375445))) (node (node (node (lf 11208302727) (lf 14228414548) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1098960780235833366) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662547)) (node (node (lf 96216999387275) (lf 6641602564839673528336) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 9298240000213807661152) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 13288210502) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609204256988)) (node (node (lf 14429642899) (lf 100067101294636) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 17180983304) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1044942872669454404) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 1368103) (lf 6715371534432717832222) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 82473304375316) (lf 13490512007) (lf 13490512007)) (lf 128108474212521) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7896107270340352737310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1044916484390191124) (lf 48933166948361) (lf 48933166948361)) (lf 110016382146554406048989228)) (node (node (lf 9731907717) (lf 918826693899681832) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 7379517383576880857140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 8560181053094384680996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 134705544077493)) (node (node (lf 1225023080250851340) (lf 7896026197850478526480) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558569) (lf 91269867438118) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 15570157672) (lf 761931) (lf 761931)) (lf 1157563658807279808)) (node (node (lf 1269907) (lf 105565196386356) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 82472767504396) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 127550328864848) (lf 7047258181) (lf 7047258181)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 2483134469) (lf 2483134469)) (node (lf 92919873962120) (lf 8264952085320225423400) (lf 92919873962120) (lf 92919873962120)) (node (lf 127556839325832) (lf 90170020102166) (lf 127556839325832) (lf 127556839325832)) (lf 130307497500845)) (node (node (lf 7453250302387237781643) (lf 963886879429279828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 1062940778772758566) (lf 64327403610133) (lf 64327403610133)) (lf 7986913385)) (node (node (lf 7748434236364146507923) (lf 9298167898639304491024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 2097307) (lf 417835) (lf 417835)) (node (lf 120960373571738) (lf 1107993268392067128) (lf 120960373571738) (lf 120960373571738)) (lf 3227913)) (node (node (lf 123158188507280) (lf 109964048269376) (lf 123158188507280) (lf 123158188507280)) (node (lf 46734412128261) (lf 76971183112204) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1108019656671527000) (lf 15369543845) (lf 15369543845)) (lf 3211591))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 9298239969427482083368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1044917583901818902) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695761)) (node (node (lf 774698310208405636) (lf 123154966773776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 9298113881832055013440) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 15570108472) (lf 1761367) (lf 1761367)) (lf 1007731)) (node (node (lf 47830836371475) (lf 95668786282536) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 81372987424776) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1099005860212703288) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 125905692598437) (lf 131955086458956) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9530179598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 3408215))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 9298167914032467279916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 107763145932836) (lf 13624729743) (lf 13624729743)) (lf 16309182643)) (node (node (lf 10671497359) (lf 8855211853688846254096) (lf 10671497359) (lf 10671497359)) (node (lf 93696104703966975552176150) (lf 1044920334828765192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211594469526) (lf 134153707094086) (lf 118211594469526) (lf 118211594469526)) (lf 1139544861982818492)) (node (node (lf 12282159239) (lf 116559775957036) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 1153029265873731592) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1062957271447437380) (lf 1925349) (lf 1925349)) (lf 3440941)) (node (node (lf 88858040197222780681601030) (lf 8855193846986918133790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 91269397528596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8855486620552901755048) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 9298113863140357341214) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 891794095985967124) (lf 57729796874249) (lf 57729796874249)) (lf 132507057873069)) (node (node (lf 11342585993) (lf 810743601377476654) (lf 11342585993) (lf 11342585993)) (node (lf 104465350049934) (lf 7379562419573154644020) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839167571) (lf 107763280150566) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292)) (node (node (lf 9731956877) (lf 7822284257551779889168) (lf 9731956877) (lf 9731956877)) (node (lf 4362543157) (lf 458779) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 15838593132) (lf 778315) (lf 778315)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 117659824472116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 91268860657676) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 135247849783376) (lf 7852564549) (lf 7852564549)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 810737552788455440) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580040) (lf 8264961092519480180776) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772262603) (lf 8560036930209727168534) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356)) (node (node (lf 42334217674763) (lf 1135030264486920288) (lf 42334217674763) (lf 42334217674763)) (node (lf 31339638464533) (lf 8855392018564662329398) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8560181054193896308774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815033)) (node (node (lf 1243039678052057092) (lf 95668115193886) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548459) (lf 10402594872) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1098987168514752568) (lf 8389402717) (lf 8389402717)) (lf 3244303)) (node (node (lf 1368227) (lf 123158187999296) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 76971720179724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1153055660864077932) (lf 7047274535) (lf 7047274535)) (lf 3457353))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 7527055302971760164908) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 891795195497594902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 141303419347177)) (node (node (lf 918828891447050372) (lf 7379409277394614468624) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 9298077857433082495048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 16509747256) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050675216444)) (node (node (lf 47832447049751) (lf 109962437656616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 9127264264) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 140753326932024) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 17181032462) (lf 1630279) (lf 1630279)) (lf 7584161833) (lf 3359067))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 7822239238048180518958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1622158) (lf 127554355527716) (lf 1622158) (lf 1622158)) (lf 68727329415221)) (node (node (lf 11745222795) (lf 7527055287578597376016) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 85221546852364) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 15838576720) (lf 53332287348821) (lf 53332287348821)) (lf 17181884606)) (node (node (lf 118209782145171) (lf 138550008840236) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581247) (lf 1153030365385375752) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 8707908145663846449220) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 100617059377319) (lf 7527046288075924013086) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 9932570644) (lf 57729259987013) (lf 57729259987013)) (lf 7449976939) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 7822230222052832739358) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (lf 62129722712109)) (node (node (lf 79791760605864921497911300) (lf 783713201077731358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 8265006131814288850990) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 17181212708) (lf 62128917192781) (lf 62128917192781)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 7527082309176361648144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220161190) (lf 10403086356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287332425) (lf 15570108504) (lf 53332287332425) (lf 53332287332425)) (lf 17249050817)) (node (node (lf 1237141) (lf 112161863598126) (lf 1237141) (lf 1237141)) (node (lf 1564847) (lf 1044909887320686600) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1107994367903793222) (lf 1925315) (lf 1925315)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 8264916056523206393896) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 1044916484390453268) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823949)) (node (node (lf 1138699) (lf 900819985864613942) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 9298077846437966217268) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 135251071254566) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 1543675923) (lf 8855337954478412857360) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1269840) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 17181868148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3449251)) (node (node (lf 855771350710796430) (lf 109963377180726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 9395961868) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 140753863868496) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 1134986279256612880) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 7822338313941447966760) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 10067050518) (lf 1679437) (lf 1679437)) (lf 62129856897071)) (node (node (lf 95117487743115) (lf 98965710602256) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 7896107289032050409536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1098969576328855590) (lf 134704470204565) (lf 134704470204565)) (lf 7047159865)) (node (node (lf 12147925125) (lf 112160789856286) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 1044943975603830854) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 134148203872312) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 29140078338053) (lf 117661166649416) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853765) (lf 7305586271203111387150) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 3178833))) (node (node (node (lf 4765048839) (lf 13691543628) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 9297969755648862617644) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 1044917583902081046) (lf 130305886822541) (lf 130305886822541)) (lf 140753663525096)) (node (node (lf 25840603750411) (lf 7822176171160722800656) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 9298167931624653324364) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 127556503011396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719037)) (node (node (lf 10256777044239291965446) (lf 138549740404776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 127552476479496) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 9002902928456405270596) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 131956428636256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 78072708268046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 128108608430249) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 7896026205547059920926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 882786895388934164) (lf 57729796874309) (lf 57729796874309)) (lf 68727060930605)) (node (node (lf 9731907719) (lf 1134996726899245086) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 7822338317239982850094) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750363153) (lf 140748494667812) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461525)) (node (node (lf 44531361898505) (lf 7379517363785671557136) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 747687708499165220) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 16509747288) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 141304224686305)) (node (node (lf 10067542152) (lf 131953073193006) (lf 10067542152) (lf 10067542152)) (node (lf 1441187619047702584) (lf 81373255860236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1098987168514900038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8264925063722461151272) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325892) (lf 140747421188116) (lf 127556839325892) (lf 127556839325892)) (lf 132507057627309)) (node (node (lf 13624254603) (lf 954873083104755784) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 91264834273318) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 14161191059) (lf 7896161305839299887120) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 1269870) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1062957271447273528) (lf 1728715) (lf 1728715)) (lf 3383707)) (node (node (lf 1581201) (lf 123157516910646) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 134149814779916) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 129749754937432) (lf 15906676901) (lf 15906676901)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 8855392010868080934952) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 882787994900561942) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281)) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996881045) (lf 9298077853035035983936) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 13288128568) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1693418338057388088)) (node (node (lf 954862087049461892) (lf 131951999451166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 17180876888) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 135247849783352) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 88255274414894044026257412) (lf 116561923440716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 91268994875406) (lf 125907840311429) (lf 125907840311429)) (lf 16577781927) (lf 3391829))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 91270471270436) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443662515)) (node (node (lf 9731956875) (lf 7084324422609508073488) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 10402988040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 13288276038) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609204256956)) (node (node (lf 10671546503) (lf 105564659515436) (lf 10671546503) (lf 10671546503)) (node (lf 4362592303) (lf 882780299124572168) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 1098986069003206724) (lf 843811) (lf 843811)) (lf 3326247)) (node (node (lf 30239724216359) (lf 7084306415907579953182) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 675621313334919188) (lf 118210990497927) (lf 118210990497927)) (lf 132506789159081) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 7822338308443889827870) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1098959680723943444) (lf 57729259970569) (lf 57729259970569)) (lf 110016824868412175078228012)) (node (node (lf 92918464454789) (lf 1134999476013858856) (lf 92918464454789) (lf 92918464454789)) (node (lf 104465350082726) (lf 7527091336166825705524) (lf 104465350082726) (lf 104465350082726)) (node (lf 12396644407632368042000) (lf 1098968476817227812) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1135041812513980628)) (node (node (lf 1225023080250851336) (lf 9297978747454954586128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362543159) (lf 882796796832153638) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 134155988795496) (lf 1007709) (lf 1007709)) (lf 3162371)) (node (node (lf 1269899) (lf 109963242962996) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 90169349013516) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 129749620555856) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580068) (lf 9297969753449839362088) (lf 127554691580068) (lf 127554691580068)) (node (lf 127556839309448) (lf 91269531746326) (lf 127556839309448) (lf 127556839309448)) (lf 139104127393965)) (node (node (lf 1155085) (lf 963886881576763476) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8855301946572114755638) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1098969576328593446) (lf 64327135043605) (lf 64327135043605)) (lf 7986913369)) (node (node (lf 1220629) (lf 9298239956233342550032) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 107762541953080) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 140750642249784) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 303139) (lf 112163071557696) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 1062926485121597452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 140753863868504) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 6715398563727063498796) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1098960780235571222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657386792662171728)) (node (node (lf 918813498284261508) (lf 131951059927056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846776247694688404) (lf 8855401031261475225664) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254343) (lf 15838576696) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 47832446984211) (lf 98967321215016) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074925) (lf 1153002877594271752) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1108013059601662008) (lf 6376054815) (lf 6376054815)) (lf 3440927)) (node (node (lf 99517145063557) (lf 138552156323916) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 127552879132686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584161895) (lf 3424599))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 8264952088618760306734) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1654982) (lf 108862657576996) (lf 1654982) (lf 1654982)) (lf 1108019665060905138)) (node (node (lf 11745239183) (lf 9297933711458680799248) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 9395462156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254360342678) (lf 135253218738246) (lf 135254360342678) (lf 135254360342678)) (lf 17249001663)) (node (node (lf 14429642887) (lf 117659287601196) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 891787498379329544) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 107759522218052) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 88859811084653856798556166) (lf 6715389548831227346974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 747678907372978196) (lf 1646665) (lf 1646665)) (lf 1049465172316979368) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 8265105202209998159902) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 8560181044298291658772) (lf 57730333745161) (lf 57730333745161)) (lf 139104127639757)) (node (node (lf 13490069641) (lf 864786790262095907) (lf 13490069641) (lf 13490069641)) (node (lf 855780147877691534) (lf 7822284277342989189172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933395) (lf 11140726822) (lf 5704933395) (lf 5704933395)) (lf 9298262528114529304756)) (node (node (lf 9731956873) (lf 9298023783451228373008) (lf 9731956873) (lf 9731956873)) (node (lf 3825639465) (lf 1269816) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 134156257230956) (lf 1007711) (lf 1007711)) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 123157382692916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 747674509326467084) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 17180590160) (lf 7852564517) (lf 7852564517)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 819744752043212816) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 7822284270745919422504) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758980235) (lf 10066788374) (lf 13758980235) (lf 13758980235)) (lf 9298240007368015970476)) (node (node (lf 24740152582149) (lf 86871082516496) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864357) (lf 9298113876334496874550) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 91265371340838) (lf 134704470319301) (lf 134704470319301)) (lf 7986683961)) (node (node (lf 10182981059645083369476) (lf 98966650126366) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 891820488761327684) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 5906235448) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 1400995) (lf 131954281152576) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 1062926485121794060) (lf 117111747322053) (lf 117111747322053)) (lf 7449927751) (lf 3391821))) (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 7822203208151649861676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871749) (lf 8560181045397803286550) (lf 130305886871749) (lf 130305886871749)) (lf 140753663525096)) (node (node (lf 918828891648401540) (lf 7822131135164449013776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 7896161336625625464904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 2097208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050138345532)) (node (node (lf 47832446984199) (lf 116559507521576) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953559213) (lf 107761266884616) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1108019656671526968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 125905692565637) (lf 138552693194836) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 882783596854050830) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7047028777) (lf 3391835))) (node (node (node (lf 40133315338247) (lf 16912769148) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062952877763625100) (lf 7896026214343152943150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13557612686) (lf 129753378816036) (lf 13557612686) (lf 13557612686)) (lf 8389566549)) (node (node (lf 96217938911367) (lf 7822203192758487072784) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015642742935) (lf 747682759824424974) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 901200) (lf 5973401685) (lf 5973401685)) (lf 2097342)) (node (node (lf 100615985488007) (lf 98967723868206) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 74772696924168) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9003056050843736145988) (lf 1990887) (lf 1990887)) (lf 3408175)) (node (node (lf 96218610196615) (lf 7895981169550786134046) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 107762072190996) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 8264952079822667284510) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 129752305074196) (lf 48933166964745) (lf 48933166964745)) (lf 62129722662989)) (node (node (lf 9740205152082650513412) (lf 810737553727979550) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 8855301942174068244526) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 882795691481956388) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576213)) (node (node (lf 1187857) (lf 7822230214356251344912) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 85222083723284) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 15838576728) (lf 6510288981) (lf 6510288981)) (lf 17248952545)) (node (node (lf 10134659209) (lf 116559910174766) (lf 10134659209) (lf 10134659209)) (node (lf 1564831) (lf 140746615881736) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 140750776565830) (lf 1925283) (lf 1925283)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 8855211866882985787432) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 1062930883168370708) (lf 110514274869385) (lf 110514274869385)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 963870386754863158) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 17181229094) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 3422740499) (lf 9298059812248247402512) (lf 3422740499) (lf 3422740499)) (node (lf 499739) (lf 1269848) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 891820483057057848) (lf 1810643) (lf 1810643)) (lf 3482023)) (node (node (lf 1302673) (lf 112162400469046) (lf 1302673) (lf 1302673)) (node (lf 1630403) (lf 127552744914956) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1099005860212703320) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8265060171711282511912) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 127553416003606) (lf 44535388921925) (lf 44535388921925)) (lf 1648379043718709350)) (node (node (lf 112709673787531) (lf 100065222246416) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 7822338327135587500096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 1044926380397887526) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1693418338862825560)) (node (node (lf 14295408773) (lf 116558836432926) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 10402594896) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 17180524600) (lf 16980386013) (lf 16980386013)) (lf 3277077)) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 675618015336906766) (lf 125907571875973) (lf 125907571875973)) (lf 15638257863) (lf 3211601))) (node (node (node (lf 9597689991) (lf 13690830915) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 1062931982679998486) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 111830139851395719213236274)) (node (node (lf 25840603750407) (lf 9297915697060171284496) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508503) (lf 9298167936022699835476) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 134153572876356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224653533)) (node (node (lf 10671546515) (lf 95669054717996) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898681516) (lf 9127706632) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 1153030369411907652) (lf 17248821469) (lf 17248821469)) (lf 3162407)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 140747018534926) (lf 14430052551) (lf 14430052551)) (lf 132506789388489) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 8264961087021922041886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 81369229623316) (lf 44535120437257) (lf 44535120437257)) (lf 62129722466349)) (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 7896161322331974303790) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 882795692824231972) (lf 62127843385361) (lf 62127843385361)) (lf 139104664461493)) (node (node (lf 44531361882121) (lf 7527091316375616405520) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 11007123492) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 2097240) (lf 778333) (lf 778333)) (lf 141304224686273)) (node (node (lf 253979) (lf 138550143057966) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 666609716033650700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 140750776631366) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 8855220874082240544808) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514207752328) (lf 1153049057888632852) (lf 110514207752328) (lf 110514207752328)) (lf 139104127590605)) (node (node (lf 11476787339) (lf 954873077803057219) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 7822284278442500816950) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 91265371144230) (lf 64327403610181) (lf 64327403610181)) (lf 16577650871)) (node (node (lf 12013723795) (lf 8265096187314162008080) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 16375832692) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 107759522054200) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 1843345) (lf 131953610063926) (lf 1843345) (lf 1843345)) (node (lf 46734412161093) (lf 17181016076) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1099008059235991640) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 9298113868637915480104) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 82468741251094) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257)) (node (node (lf 112711552868493) (lf 116557896908816) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 7896161332227578953792) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 655416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693417238545760312)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 76974940848136) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 1062977062656868408) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293463)) (node (node (lf 99517413531813) (lf 117661435084876) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 9529917454) (lf 125908377182341) (lf 125908377182341)) (lf 15503777959) (lf 3424597))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 9298077842039919706156) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 9002758795676143108132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275)) (node (node (lf 96216999387271) (lf 7379472327789397770256) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855654) (lf 85221278613512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 127556637229126) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609204125884)) (node (node (lf 12282224791) (lf 109962706092076) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 882780299661443080) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 140750642348100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 30239724199943) (lf 7379454321087469649950) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503909063) (lf 90169885884436) (lf 15503909063) (lf 15503909063)) (lf 1080992019110461640) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 9298077834343338311710) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333810761) (lf 882786896194338836) (lf 57730333810761) (lf 57730333810761)) (lf 139104396091627)) (node (node (lf 11342520453) (lf 918828892922937388) (lf 11342520453) (lf 11342520453)) (node (lf 96218677297294) (lf 8264961099116549947444) (lf 96218677297294) (lf 96218677297294)) (node (lf 12396716473473078722576) (lf 9003056033251550101540) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1135041812513980596)) (node (node (lf 1225023080250834952) (lf 7379562399781945344016) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3825655849) (lf 891803996086911014) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 135255500439656) (lf 761883) (lf 761883)) (lf 3195139)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 738667308461096972) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 7382696016) (lf 7315693637) (lf 7315693637)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 756694357259911184) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7527091329569755938856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 747680005273993238) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116)) (node (node (lf 24740152582155) (lf 1008922877850550356) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 9298023804341949300790) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 882796792335859750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913337)) (node (node (lf 46732801122323) (lf 92369580261406) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564861) (lf 108862053597240) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 108857557303352) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 319523) (lf 116561118134336) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 882782498684698636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 9076897090125446414440) (lf 7449944167) (lf 7449944167)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 7084333445201925619756) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 882787996242837526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662138960)) (node (node (lf 7527046280383705464964) (lf 138548129792016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 9298122889031309770816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106488855) (lf 901176) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347548)) (node (node (lf 30238650327047) (lf 100066832859176) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107765) (lf 90169080578056) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 129749754937400) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 134149948997646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584161893) (lf 3539287))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 7084369475098456277038) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13557612686) (lf 11006509092) (lf 13557612686) (lf 13557612686)) (lf 2007157)) (node (node (lf 96217938911371) (lf 6715398548333900709904) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 10403020812) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360244374) (lf 720976) (lf 135254360244374) (lf 135254360244374)) (lf 2097398)) (node (node (lf 14429905047) (lf 123156845821996) (lf 14429905047) (lf 14429905047)) (node (lf 12953575607) (lf 891787498916200456) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1098986069003272260) (lf 1876163) (lf 1876163)) (lf 3506477)) (node (node (lf 88859811120682653817520134) (lf 7084324430306089467934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 747678907909849108) (lf 44535120453701) (lf 44535120453701)) (lf 1080992019110232232) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 9298122870339612098590) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 81369766690836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127639725)) (node (node (lf 110512261177481) (lf 864790088998453300) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 11140792358) (lf 14430150867) (lf 14430150867)) (lf 1135041811574325428)) (node (node (lf 9731940489) (lf 7527172381168909221904) (lf 9731940489) (lf 9731940489)) (node (lf 4362543145) (lf 1007672) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 17181802604) (lf 778267) (lf 778267)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 131953475846196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 9395699724) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1062977062656868432) (lf 6778560549) (lf 6778560549)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 900799095143686160) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 107762206408726) (lf 1925323) (lf 1925323)) (lf 9298226494919463764140)) (node (node (lf 42332338626565) (lf 92368640737296) (lf 42332338626565) (lf 42332338626565)) (node (lf 64325255864341) (lf 9298167919530025418806) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 1062940778772955174) (lf 117112149942421) (lf 117112149942421)) (lf 7852597337)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 107762542116932) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 127550328799288) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1062926485121859596) (lf 125907840344261) (lf 125907840344261)) (lf 7449927719) (lf 3457357))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 7895990184446622285868) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713566560397) (lf 82469278318614) (lf 112713566560397) (lf 112713566560397)) (lf 16175169768)) (node (node (lf 1171471) (lf 9297870661063897497616) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 8265096218100487585864) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103366625961301253300994070) (lf 108864805060676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852565098911132447113276)) (node (node (lf 10256777031044682629126) (lf 117659019165736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 108860778528776) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 891820483728162884) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664485213765386246) (lf 78070694739982) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 108807456308923179341512744) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 8264961095818015064110) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 11006754852) (lf 53331750395977) (lf 53331750395977)) (lf 8389566517)) (node (node (lf 10671480967) (lf 9297942718657935556624) (lf 10671480967) (lf 10671480967)) (node (lf 135802505322663) (lf 10403037198) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 16375513168) (lf 53332287348809) (lf 53332287348809)) (lf 2015422)) (node (node (lf 118209782210711) (lf 100067235512366) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1044909887320621064) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 108857557385286) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 127005338443943) (lf 7895990176750040891422) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 108861583835156) (lf 48933703852103) (lf 48933703852103)) (lf 15906726059) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p32291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b9e231845f0a653b962d28ee4903f13a42994737808a0352323c2f905fe0d2a044c7370112191a2b5c56b1b651ffe21285f28fe3207c3f8856e842306ec108408b8b8e10942d285f481131f843ff4001811200040454ee5884a17ba76bced70c6d3b8e33486e10d293a4e127834a8f4f3a4c3d34ee1805e3b5276fc1b70b8607da76ec8250fca157276dc7e10ed53b6631c8ed78b061a5276ac39d0b3612bc1dc4ed38e721e543dc83e087bf0e7c1ef4e8d874e109c7464ed1893e13d2767c6690b5e1632766c4b107713b2676481628f430e943d04ecb808a3a6a764c74d0f693b1e3f087368617172c03683f286130c2419f830a8ffb1a5415586408e77203c39d4769836e049417181f702c61da43a6c7fd0e990b7e0ea814b05b70b7c19c82da9d8b0f9c2784e0980f23822761c17109e929961c286fc94c72994550835914c529961a9834f06a229925d3c36f0aa6144a34fc43908ed1a665d38ba30ca22eaa320c69f0aea1a6231ec6410ae618f2760c6d10a820304733861104c63afe414877590121dd275ec67f0d062b4a75dc47b08ea02c408247798f461de275cc5b303d13ade25f85329d6b02a40694eb38cd21a5a758c37d06053ab62c580249d573aac7588ead1b253ac67558d3e9d5f16ac23286409d5b1b0c6d04d439a7e350c3268d40839306d4019825b03913aae7558d990d8234f2755c6c50d7e3512754c0a902093a9e05480d69d4b33ec67e864d19f13a8e0dd82138b9a084a750c3791c393a7e1d285430a8a0f623c5c8170f153a7613a827d0492035274dc0a901a93a660ca80d49ca7128433a4d179ca6345a748c1bd049200922e0c5c100b60f843d880889b67016c7484d5d803216321f0c39f07c135366ae86c10d7e35326aecd5d0d8a36ca74bc2a706951ad635b86b51a913a563b3872e9263019c73949079262242c33e8906926319fc34189309d27207c39847c59cfe1f12748c39f07c202143d8c7b1103a1cba747c4b70f9f209c40b87ce9d1b010c1eb4e8b8b1a19bc2994e89836a38040e64e879b9e0e3a742c36d0719205641386cb0e4b1c9440a4e8386a61b62740c53b0dad0ede1ce83b687bb0e7c1ee4e7f903a1ec273ec52b0a6211a273dc1b503911b6636886d88daf1b4436b4e798da20d5c36c4e77873a164c20683b69ceb19ac2994e73848e02bc0824e718d221bba737c171034903761c386fc81b3036400780dc8a27144c2af4e6d8a920ef42344e6b8d5e1bea71ac36d1c6939a634686870b19399e1ac86110db939962b085138722116e3f587ed0f3d115e22b851308b5398e29b85050ab5371e2a0860b1b8d39861bd86fc9cbf138472ec7d50ea9396e2a686f09cb31bbc37886690b52163272bc04d07a51c66398871780161c6438b4e5589de392a68bcd0519a61af468b4e539ca6334435d8d0c9ca71b1435c8cda9ca30e1437f4e418b4a0f422cac59503911be61c086f8800f001c0878e40800f043c02d800719d5393e25e84c10a6539362ab81b29c970c043b24e49815e0a3c0824e47855e0d2a722c54908d938ee1538304800f001c71d4e3586a60e42003c10f000e38d2721ccf7199e34063628cf8800f043c0038301199e340435e8cf69c83015c6214e3f874a06e402780249c7b0b2c167834a9c77043c02c8c9c9c7316ac23083d89c6f15242994e3580a6173c1d38ce1199e33dc71a8cf9084a0fcc27786bd1a011d1640f87449c6b1b146674e3386b606ca702c5b3009e0f523d6c7e10f591d7e40f875e8ecb19a4358472382560d2a38fc7230ec902ce0ca80b280fb041c0d94007821e01f40c2805900b6014c0038005000233ac38f8c9c8277207c3a2813a8fb31ff43ec47519c0a1d42718c5451c4710e423447ab803a060a3a3ce230ea11c7e0dd85cf180233dc10884b102761d1c38f87ab0772164c2cf8cf9045a31da396c7510e5a1f8c2b04e2f8a76272a716c2130b9a1bfa715c5cd042138a60dd82129c4f06ac4a04e2582060a62711c82f0fc538860a081470049387e2c186969c3b091c14c4e1b8a92132270cce070ac1385e0dd85cf042538562a284689c271eac3fe87468ff7203c3fd4e118a8e2752707c6690d29383632d8cf89c17207c3d34e098b9e08423e8c82f0fa11dc641287709c0f208c3f24e05905e20823eac7250fa9380e317858c9c031eb43f087629bff15342374dfd86ba37b26fdc7a7103e1fda6fcc67f06ae1b6a6fbc247052937d62e285ee8bf3091c31981d304e917de2fb85710bf137ce139834b03820a7c162480782960f2c26847278e4e201a6f8c345053937be0de81bf069537b612382789bd710f42994de986ca18d43794dcd86d637326f3c7270e7e044a3a0cdd107191ca639487409bcb073c1b082729bc71e643c1c8250f0537861d483ab0a65377e27e849b0975377624d84e0900b201432c4ddb8c1a098a6ecc2a71ba9375e1a989ca9bab091c1b0834a9ba71b4418d867f071a1b646e8c8230f31373e1b6836b14f1373615082f08f4316bc1eb4767903a1d9a395c72b0f411dfe404877e8ef720bc3bd4dcb893e132a6e4c1d50471371e32a86dd100b2014411c825104537160c7836f0722067c6e1c7971b8320bc3a847598fda1d621cac36104e90e4e1ca8321072515960c7855306de06722b1c5650a1e158a6dfc601069214ca6dec43f08e9) (ReplayFast.packedGroup 6 0x14fc33e86da9f9718444f44fc986f20a627e3c2590e393f16150878e9f8717241064fc18f2a20aa7dfc5b103c53ef641487bf08b13eee26584c71f7301346fc4fb78b521a5c2c186369f6b012c0f04fb383f60a4a7d8c5a703c53ebe0f181e10ae2003410747b180b2101c2e180870f620f8a7d6c5a71f3701040f24f1588523c523ffc5a50ffd3c4634d8695054e3c42095c12b05653c0e7cd80869dab3c0c76a4ecd80563c343d38ecc9c7b003c0578e3d03cd3eae3c7876f04c53dbe01584131edd3e662d98f989f530d2c336c66d05653e9e2d9804f1ed13e9602585b105a6079a7d1c5b3009e0f627d0c0291b653e7e129834a9f3b160c2b9869a9f37001c0004f99809e0f5a7b5c59f076e39ec22282551d4d08b61168f6a9f1316947c44f9788e614ca7cac11b1d69072e15e81ca9f27168c2f7459d8b3e0eda0e5c59d03953b062cf8ec09f2316f4014810f1b653e3e0a482d89f1b10ec3004f8b854e0c1a74ac5bf00b2043414380851d2a07d27c4c42507a93e1e2e7820e9f0b16f402d8029021e0f843d880829f07018417181f69f0316c40f34f7f854e0df41834f7d86c237b27bdc0cf08d53de60a48dca9eef05ac0994f75846201040358f6a9ee7169c0f24f71893e14ca38fc03b0b3e3dbc15d87af0e3e072a7b7c4b107713db626b83ff07c53dae2e485a71ed3084410781e71bb207927b3c5b303cd3d962d981e49e3f04940538031073e3c7c784478980820782238c78905e111ae235852908e13d1e01c8f469ec7173c07a820e9bf718b432f40359bf600d27b0c4a90ce204ca784c0631e113d7e2af87910fc93d761ed847a9eb70a9c16a4f598b9a083a7abc24f0b193d5614c8345049a00940998f538a5a11e27a8c53108ed3d3e26283d89e9b15ec31b4f4b8d8a31c27a4c5a10be13d1e25883b49e8b168c2e285f09e8710e42334f4187020d2a375c5470dd53bde0308ef69e7f150c2644e0982a61c5a38dc143026500d601a8e0881d31c6c0744f3d80863cee2d283d49e731ed43a68ef09e6f11e479ac4391e6702b406a4f31845e01ac0514f27868a0c0a6e6c2ad02651cee6e68c708e371cec38d4f258b563c8278ac06d105d3b3e21e80b29d83113c1db4e6782162e526fdcdfb1c4d38b622084789c4f164c2ef4e09889e39da6fcc5ab07a9376e29684769b9b31ec10f8c6c9b8f173c1f9482f8b8e0fca412c52908ed20766f08f14902f109c793480f8da2371a406c0651c11202e1ac8ec0901306ec716480786b2376a3fac3a51d9d1ad635986b48b2b06d42ca47f38da2399a3f6c1b11c4d1fae2a488068333063c0cc419f831e067a36fc6d10dbd07360da81cc839706d40e543b5873a0ed21ddc39d07751f861868dcc8343063c0d0419d831e06720cdc18f033507e60db81f883e706dc0f943e3873e0f8a0fac1b703e91f7e3688df88db71b4436d43e5873e0f9236ec6d10db91e8e2088f248f1b1e8c3c6475b8f461d6a3a1c7a30e851e4e3f687928f831fb43f547958fda1f0239cc7950e711c863f087208f6f1f843db474f8fc21d3a3dfc8090f7d1eee40487ba8e7f202439f4785902e1e123eec8250fb91e4641287908e3b209438e47bd904a1ef2333c82f0ccd149641785248f0f20bc3c347c9901e1f2238ac81d0e29199e40586668fbb2034333456f8fea15ba3edc7f30add14963ed85248f271f7c29247918fba149219ac79306691c763c8833480171c74005471b8e36002a38ac71500151c86390800a9db31b842d48ed89dbf160c31c4eb980ca3b7a185c3a7061539be0dc8eb8839316640e44e57832239ba724c3a51cad38e61d28e389c830e947204e1180e23922255c5451c2104ce0c9813284a706f4129420f8376083a106c1bb041907a60dc81e883cf06e40f341e38372078a0f2c1b903c9082e0dd820a87a70e941e943d9874a0f621f9c3a707e50ace0df82b287570eac25541e1837207820d2c19103490f561d283d487a30e941e84e2b80ea38aa780c5cb1e0139ae1c08e6a9c2f01e470b4e05874a38126f4c54d1bd13cbe1a2834106093cb624f84f09e57059c012427d888214ca13bc277067609f2794c52908f13c9e02183a70b5e3a341ea84c1097a2002766c4111d993c9601c8ecc9dd316ac7744dd986fa37623b6c7950ed93bde10f8ef69e4710f42364f21887211b2715c1bb060238aa78fc7170f653c7629684f89e3710e423a4f19896e3c5e3f287cd904a1f32766c39d0b263b32784c39f1e113c5673a8533026212aa75bc01d0299130e2618eb69e2706dc14381f487730e741dc41f7836e07da77bc1b70b763bda788c3630695084e03a81bb0602084a771c5a91dc53c3e2dc83e09e1b00ac0434f0b81f60092784c4d707c53c1e05685329dbb3b743e64f058bfa14ca781c7a7010d3c061d3807709de0fca3b4c0610ed13bfe2a484ca9dfb130c0c64801887214ca324c6490eda1e54400478f905e1e3c19a4ee58b8e3b9209ec125096200e409e4e0989ae382277dc2bf096a04f2704c39f1c113b6e1b182d49c1308742e18edb05c63b7a268c1bb1c111336266852709a10f5e1d283d69db73b6c1f14ef98a5a13c23a4c81d0e913bde17181f69dd30e940248ee89deb10e423c4ef38b4a17c2778c12502c53bbe2bf8eed8b02009276dcedb0f6d3bae1d385a100921094774c46507a9)) (q (ReplayFast.packedGroup 6 0x244a56ecb0115ba3cc4035811f00652b765898add160f047c046803296032cec5838b0b032614ac2978195085610a42648b3509e62cdc459c4b109ae22d4459809100492b765858061036e2cec583852f0146019c0368b0109e62cdc26b85c315ba3ba459c8afb07fe3c7a56ecb3b160e14ac29784c9166a12c41fc8adca16742cc85ac00d007a00ca859cb29042a42cc588821f163942ce0c98195037601ac1d2802500660e9c08f842d014542c608c80329ddf064c0ca8eee8b0b064c0ca85850b0e0092786c5311683019c5a047a78f4e3c323d8c4c50f6142be1a4833d032a035406c804704e9429e01e80a2a147064c0ca81bb00f20092844c2751f0f14c4295819501b2034c02484669e1301c47844f478452000201ac5bf0ca2103410d80349e1301e423b4f0380f23e1a760c7750f392d160c881b2968301b423b4b3f871206ca2f9c5a10be529f62e183e4901b00cc1a483430a5e2bdc4068aff02122bb4034806b00da2c241498b23164e13cc26b8a0d96222c241a1834703222c7418182e3141a038c53e480d8a5e019c039807100de2bb45918b111612203459384f3080e135c4e2480d964e0fd44068b1c967b2cf45a283fb08222d0a59ecb3d1682101459f4b459d822d12777c5770af20092760c3f916953ab61d38474874b064c0ca83a50086009270fc17703192cc670f8638965f012c8444a458e62020244bc53108e921a60148f028f630b4c0a6403380662ca459386c5163916260ec8272812b064c0ca85891d5900ce29881930a56065404a8033004a0e94592846915ee0e94590844f10d100ce5938af703722c3c019833d069209cc2c381bb012a1ebc44b85a1148a085459783f50bda18ec5928e7d213a10ac5918aed00b61ec4087872f01092cbe2d090a30bdd29160dc8b0f03762c44425821716391ec60dd8b1100ca170c0dc8b0f032606443b38e7f1e120f8c58484d303060b8458e82171d711ebe0c981951ddd025604a8215112e1ebc2d090a30be11ebe29885c708e9072e2bd863e812b2c9c0e58b21004e2bdc04a8aed08262c9422787b1160a1ebc7a347b18826009c0258b0f1d821ebe3d787391e0502560e58b21164e00fc58284b10a5e14ac264804115ee2c9473e844f148a2c3c5828349067a0d0c1a38195032202541178295163a0b5408282bb15fe042c48241cb912e2bdc0278043161e2bb4855804315da009c5938b2f039617242e385c516222c8c59884d50f612cbe0218aed07ea10945928b231f0a2cb20e5c04315da013c5878b27004e2c94087841900021cc43af8b330cb63e4c59781cb1639428e32d8b32912f225c5958af7214e2c840218aed164e428c856c4191649428e0218aed009e2c3c01390a32157088c58e50a3a1460722853caf71656225c298852b0a5e0eb4229846f214e096c587804b160a2c9c26490a989622732853c52b0a620eb42378af71656114c19e834904f225c2852c0570101428e3b18ec71e0542862a9907aa13f0e9c23e4897867a0d2413c85310a562cac57b909f08da2c3c12d889708a22c9284fcaf7165614c40c9852b032a06e471f802508de2c84229886891330dbc1c748978326065444b8899004942762138425046d39c62a583631ce1426e2e780791f4d42660fd823aa12f05240c650958c3218942c650938b5616a42634fff8a763ffa848c38f0f171e2c3cd508f837a06ec149508d878210d2845c49f09914226169906ea10f093414c50858c46185c2c650838d121a3c2c650818afa15c434d507f8ac6044c3a1c7430fdd41f629684f4a0f7067c132c7470abd0986132832504c13c7678e847ca0f307ec14b507781e20fc423d50758ae215ec31f865ea0e7174c11b507186a240aa837c5b103d10a6e1008232852f0a6c1a08296a0db05ac27a506b81ea0a62834c07307e5419e0fd8308a0cb1c1c53250498d5e4122549c31b062a2a4a831c6411a493cbe0fd8f2f052941863ed80249fc70c6c7f1505f8ba61b1a82eccd91f7e31c282dc77b051141662e6820ca0af14ec3ef50558482202a829c4a7026541460e1831d0bb63222827c3f10d3d4136038820aa0973c046e38304a09305dc18350478bb63462822ccd50dc23362821c441016541062a086dca07f19bc1d5503d8ce204aa81dc78f0ede097a81cc1ed051140de22c851b0ab540d619982c4a0671a8436650319e0211ea817c5370a0e156a0f1c1e30b6216b4379502d8a0e12ea815c24104c51fce2a087f2a05307f4012502781ea11e2812c49b09fa1382811c6a305e1408622080ed01651f6e1028eb08e431c843ed501f8d4e1ab480ec6270c36163280dc3570d0a1b6a80cc1cf05520b52807c0cb201d405e12380f5202b0e1414c5013839e0b52808c5c90bdd403e0628024a01b073c119500b854e0b62804c447096d401e2d583d6a00b1e4c41550038e821b6a800c20106053ffe1c68ffd9ba21b727e0cfc108a93fee0f582ee83430dcc2aa815b0d4606841788ff98f161d527fbc5af07a93fd670b847a9fe7128c0994ff1843232827f7c72b10353fb62ed86589fd7073c7f38fe98dc209d27f3c1cf05ad3f9624f84f29fc71a0c3654fe187de16327efc1ed05dd3f760388024901f12244074fdb8c561bc27ecc82b0f82156a7ebc62d1fab033c13c4fd38a02158a7e8c34504e93f3e24f84c69f9b) (ReplayFast.packedGroup 6 0x16d61e186930b6943462ba85710d61433e3fd8760a19b0d2c6f7824b0b193ab61d48eaca197076c13b50c980920f62863c06b04154316199828aa1870ef423350c1815e094a85fc6a70b1940b62a4902ca17b128426350bb814210d285cc24b1f1942de1b58740a16b15540cf50b386de067a858c3530fe6202c41690ad865a42ae3958390a1470dfc1a55049839e2c5416a50418496180281ac5ed1ed5408e0a79022a05b0ef47a1501b82b615540ce48058c1612244028fe69fff14b42334fe78c1641027eec3bd1f6705242664fad854e05bc1834fa79dd6079402084349f430ef42664f9187d611ea7c2c34504f53db63bd87969ed702847b2c1cf04793d8e1b081db1e9f091c13a4f4787ce13da71ec1951c79225e11588969e7b0d4c7ff4f358a6e40b26d9c4391b652c862a88b209e630e048244f25894e41b214dc08f05353c7e1b08fe69e1b100c7c24f09808a3cd2770c0631ed91b4e03c8f628ccf1b4c33347dd8da61f726e9c5451e41167601d859c9a9b14fc80d47ff8b8e1ffa35dc4131dc11ae61a98dd28d67353435986bb0d72352a576c5ad15d928362d78a0c874f0e9c8514eeb809e3d9276bc2311f593b4e2158f3c9b8f01e46e34e6f809e39ba5e3c385178d3b3629c84850ac13b2e81a825c9d8f381477482729d6320b43958e349cef0d8c0a4869105b1397e0fd8eb09c4f0d441c54e098706040c0d24e0188ea14cc6eec5cb09d20fca6d9cf2508d135765e3858d055637525e4c2a916252f1e0ff8df689c3154c280815b09c215942888264967b1c4c5324b3b8a8a15a259cce5f03392cde1a0833704e92cb61c386fe965711e429485689653037c0cf4b238872153431a846c964313ec6ee4b1986fa3eca58bc16f06fe0c0a58ac3450672073c13a4b13852a0a640548fdc961b0d847e882d696170d840e78fd11fcd2c261a98fcc960f2f2426a8bc6960b12240894b0380e23a8a57dcafb08f12c0631a8e5a95fb1cb40cf4afb9d5201cc23a4af7870e0692576c04704e207a256ec45d08c214ca17ac11b1d950bce17a832b05e528360268f4e9247173410849139e2a10a42d28e8d1e7a236e2a484391ee1225e03585cd1f4d16560c981950b2902162d48ed680a7014c0428aec8ad7019c8584085960e42d4595856b07ea236c0198e99112e119404248db812215ae2b58f0d006515ae85a856b1e1a1eba2b5cb2b216a3ba444b856b1e1a028c46d83a7214608d246dcb2b112e2cf4042456b965642d42b58e99032a034c31985ee914f062427a4897832a09c40694085961e2c8401d8084907f00ec2cf8e7a8ad7065406983e18c5a03520fac0710209006e00d8d5c80a7014c5964085914e2cac0ca80d501a6111412a8271161e167c2b54053965620fc0428b25112e014c59181f500b6229c0ca85bd1f2236cc1f08af7020e04343d98ee901a62bfc705875f164209c47b58b0e907f00a456e8af68ad70edc7008e7a810b2c940298b2303ea01ec453842f010a2bdc7c88b2c810b2cac44b8053164607d402d88a7032a2b7423280db1d3209541388107161e0214398875f0ad639ea0fac4031649014e02990ad164d014e029807315fe0e9c44b90a300ee2c245888059036e01ec453819103ea203457b80010052029c398812107e20fac49188db107e38220fac053074e225c85180731622016459588a715ba021c397876703ea2cb2029c3a7112e428c588805900a6229c5958193032a00cc0128add1dd606e45908b0f0b3e244c04387311c161d7c2ce8e7b088a2bea44bc00d0066012459088971227104c5934897801a00cc0228b05008e2c3c0248b21114e2c7438f8b2680a72cac489805307ea3ba4506405380a62ca22cac1b9008e0092029cb2512262c2c0298049008a229c5908b050b2a2bfc02a8ecd164d165608d88a716562cb42db86511c4e1fdc705875f16062c0406c40539616225c1d38913114e2cac8518595162e2bf40298b130109014e0c9819500a6016401281b916192bf64898b0b0b2a2c5c44b83a7214601ec45381c1046e2c54042805515f92c5e5958195020e034c5808e0116052bf657e8084962b2cac589c7311c162c0a57ec193032a014c02c802515fa046c41b4595912e0e9c8518b0b1226229c0ca80db1d3209540838b130b2a1d8c763808500b2015408d8afc96272cac0ca80db04e22c3a585c91315ba2caa581c44508ca2c9473b8b209603229c595825504e216545874add832a2b7257dc25501b52b76013802f005a2c84587846504e2036a489c913164600cc029880d114e2ca420485b91f4216e42048ed31e8e2bea506cb29082a2c820fac5bf03ea0a1c57f4913806601cc03c88a716222bfc5948af7164a00a420d8e95165922d670c86dc9167381c36e48a79656229c10a8531116622a40198aed1e122c4410e8b1c9153011c45448b3914e2bb48558b0e827b384c09e48a98b5a09c40f248a78312062c85990b5042a14bc56e8913085610a427988a716462c24297852b09922c9c0ca819300d606ec01284d7116a2c142588b20914f14bc2798343068e0c0c58488b305c62c9c59184d70122064c0ca88a711520092459c52f0a5613240c9819516062c6458b88b31629244e10a90b515ba2c1c79880a300ce01b45888b090a5e13cc1a3834306060d241718293164e2c8c57f84d7141a))) (q (q (ReplayFast.packedGroup 6 0xa542e68b2c8c13440c57b8de11e5518161b183851bde378484181ff165a0a742e29113012e08e2152d18f017a29941c2914f0e26041c43c8875135a0dac18a8393168a1e5c3cd8dd50f0e1c9415582a512c22f1c58a861f0c621632152c87510f2279408385db03660e1459686a121ce1b24889867722950a8e3508e50817b463c6a380bd22c226b205ec71306c6041c86b89e510e621dc4d6898b12ee0c541a8824123222c6c58f8b1d0f2e1e640d9878f0ee20e1c14f82a3054a408c1a58c99233607c40f781c104ba097c05b80bd0c0a18243905023a23a2cb27e1c6911f41351e8c783610aee3f0c4f389e5135a2c0418a89d10912351a7e1d0d7020e1c4c4f289ad062a0e4c3cb879d0f0e1cfc7e1902303650a3612286430519408e0e7836103220e1c8cd834b053e0aa48ce89d10912466413d80b50226037c72b8af72046277a8ccc87510f21b848cc519d870e21d443c8635233a09ea8cdc38710ea21e48cd4fc3931626b44f28fc312c1467e37082daa333073c1c3914b1e3e0b6c1549198a33b03240688025223e440a8cdc34505aa04fc0a29199a23e44027e1c1ed0bb632647e18cd2a32f022c23551958e0229928c9c14505a9464671389769cb718a472d518f820e43e42bb870113cd46363508b2ca317012426449f1945a038c4f851898306063286ec0df17930f9c23d4457875e115a512c33f068a2f222bbc577020e289486e82a703f62c5c0d95187a10e00928bcc1490552458a86ec577020e43740d950e183820b6a86ecb2d0d420d4c4d6836b07221e5c3c38315020643847044a25a2f215dc86e82a71e6244d41a9894b06de0e443cb8dc113be15540cf80df1dea28928c2c7990721437608381b3227643748c1c1031de946060c48af7036545fe0df9104a2fb05c4704517b88a634a28bcc107036644242bb5177867e0b528bac37f162e05bc0f5828922e7037c0d2517184960d2a87ec18f1b821dec87e878ea2df180c32f47298e5204528b6c353226545ae0b68f2aa2d30f9c219516780ce028a8b2c60d0482097a8b0c31519b9456e8ad898aa2ab1c4c06e505b83160b6a2dac36106960b540ec8e908aef16d42bb82a71e62416c50083530722262c874c7971b82456a82dc2a7162e05bc0f58af701be416a2bbc5b50daa01f41b08381054e0644596816f1bde1ab43538af72236073c78f82d5027e05140a4911f0aee1a526f3cde70ead16d608386d5056a16d40d98387165a43a406f81a51e02037c23d50e9935a262c59690d706a60e443cb86a1228e435c1a983910f32208c3cb8787165a0c5487489610292455436d867705be0b6c0dc8149165a1a841c38ead22c2458c88f90310349458e0b38ff2a2c30a7c15482f1029e2bdc88fc0ff223d457e1c58dc30339451e3c3877b03da0c4c8a3515d839e08d28adc94b227e277a8acd1591315205e40b84c8a2b3038c4a551578a1e067c4a55155832214d486c8e019dea10e407f8e0085070ccc14182eea2a70dd40cf515190461b72785c1011e15453e0c982a91ba9453615586691e3d444e07e9112a29707640a282daa2932f3c8268c98a27f038c1ba90b4a2372c5c0b7911b041d291e8268ff48b6b44fc4ce91290b6a06cc52390d706a640d41c887970f0e1dec89d8b2d0d4225844c589ad03da3f7c1798333029e0a248a0c0df15ed291e86b835307221e644118a47228144ee18f913aa28f3f7c1998288a28b0c544d650f5a03a44bc2c64f6b8cee1b6a2dac3531ed628048a285b507221e644118a47161227444ec843915f639b22dac3811d5a1bfc153835306c237bc1a5901f04960e4485f87990bce076c2da90f49ed70e041538b1702de07ac57b830701be01c4356820f0bda3dac82dc97713160db471a824120b61e5a8a2c1950a6211d423c83eb0209450e34a82d8a27f44a44ce913703660e141a98b2d227e25dc85889ad06d60e443cc8823228343a44e881491fba0ef42a48e1b0cee14b436c860308cd44fe1238df70b9a40d486f513d9bee37542e682ab0d6144ee18a8a3aa2730d1414a5137836644d60b78e08a187152486151339b860e42512d0dd063e2892898c3bd08d544be2f3865ea25b0b6c77584cca257370c0cf51298e2643e2893c14f031928061b6836f140144960b881b2a2470d841a282c904e544862a48de0a23f03e4012511d8426202488dc07115ed446659681b2a22f0e0437f4f57868a0cec1a48f56a22b0d1419d82d6a22703dc012511183ae028411e509f827e00921d4c3a9213d443e1558674a21b0b5c16c804b03c9442e36e90aba15620b2884c38502063872883c43f0c0144161548024a20705b40d25101830a069287fc549077a3ffc26350fd85120ba40cc50fb88722bea87cc0dd036542fe35690be8e531ca43cf50f78cde1ac287ac82321d143ce2968474a1bf0a5486f829884a710ec21e8252a1e3172c35850ef9ca214cc2e5866f09d21ac27c3c24d053914ae29585311f0e11b2876c3850d5a1a9c7ab50eb809210d2874cb0913b13d5e6f78f570695439e14f834505de07ac14e50e586de0dac50750e3808e3ad286bc36d21ad438614b814f03d60bca86fc071042143761c9879913a2291e41187f312ed289651290b1148d407e1c0901f0dfd436e7398ea91bc943662a089d0a1af0dac53f50d5870a3872869c2ab0695) (ReplayFast.packedGroup 6 0x182c36f51d185ae16b4886516586b23f32874c235047a01ac714425384a60d2a390d1d30e421c14390836321c30dec1cd47218e42474a701c391237643a23b7c1eb06091c860d490db06b6262c03a897713ce47544a58721054e3cc416c91dd029219f44ec472186ea279403a897706b209044d691d11cb219f43b789d922ca052487041f1828a380a0f7c1f103de1c828fbc14305b147d6120825ca3e73c8423391f180923ad28ead1d523a547be754800d1d6905fe153817ea3db176432c51d5a3aa47a63828e60a3ab06a48ea47198e32021a8ead1cf0cee47541538f31237e279c8eec35913ca456c306875310461b628eac6771316252c8df89e723a309041ba89ad06b239644f288210c1a1b628e7c35b238b0dec384839aa37f01d44bb5149844a328286dc37b21b544f6860834a9f3f02c421f8f9e8cbb16a42d1865ca1b71c2437e50c78d46126c59cc55516714166754800d1d353fc6268847c978b2f1463d8ff116c92f165e28221044e31b23edc1730fb540061a282cb04e901d603a91d29abb19346694bd996d6329c10c8c84978b2d5c10d8b5897170f647d1804904e52d461b081d923a101d61bd80750e0a0d841cd4b298b9217c2491c4f700d6248a03ac07506f60e1c03e4b1187d211ea57fd01d1523441c2c640bd8872478a03ac0bd00ea26ea3fec555165101d6548807513ce06a457f81ff03f606ec43c894b16221ff258ac18b04792c461238361039e09d430180531ab91ff61b089ad06e621e412381cf04ea180c0298de51ca2453c6ea8ea1162644f415580df012e452c3fe823d0cee16a434a90d90bde1b5c1f38a1d1042053c6e0819895ff2a4403a8b11040a06ec43c8afe96232a4403a8247160f39442e690de952337dc03a49f1854e0c0a2dace7306950f861f0827280eb01d48e9420ba23e069203ac361073616d410581cf035201d415382011e3e0d8415382d510f206140a28149027e0c1c7488ee304e901d60e78e17152208f42e48e2900e201d44f84a1d9fca1ac24f8c1cf06c2041c8ac894b135a2c1c78f82d513e2052434a866914392c1e0068015068a0aac58a8de50b420354310801a9523385c083900100d6436c8ac894b135a062450ec4f713be056c5838bc4841716d40d4820a841b2d445c5810f17a1082e863820b054e083418385cd041e01c4781847a93e30d848ee420d854e0d8403a818502d2083c16a857f03b23a443d7834a84173c0c0f5820d20b2082c82685c900ea27c45168a7f062e336c3518f1d152127c64f88b1101c6283c78e8317143a2f0e3518cda93e328ec4f88bc322920b9c5ec50c7a18e01ac15391d49c7b2d445a7810b16c12f3634a82d696232d448a4822917a916d61b0839b0b6a073c1198235237e073c1b0808f0142062c16a82db037e0d141548b150b46379432d85ef0afe15ec8e2488b8bc616322dac98b23d206a408382a7060606241b08173030a05a416a82d912c216d464c8cd7050e473a2dac1db020e38f48f68b11179a16d4071888aa3db08745a8828716cd38f671e8104a3d347a44c551eb8b8a1bfa8f4d1e51359479e7398ea904f147964b081ed062e32628f1c3e708e9478616a91df868a09ca8dfc1cf06c200fc01e91bea3bb076c2d182d6a3b7019c051800f020947662ec8656a3af0eac29947fd868a0d840ec81452296034413d80510b520f2c3fe42c985920d2a8eac20f0b9a062418351d3817a26ea8e8c03d04e52bfe0838dd9229e0654029880d004a180c06890ae83eb06540fa8afea39f2c748e78bce8b6b0d841a585b5028a3a428e7c34b239b01bc73951cb81be0a628e4c06b1eb1471e0358210a38b009406486369ec72e945b1810917a535767b1861b1ab940060358ea2817b0e2405e417d82fa40028e1c29f05b947061c18dd49ec7189c7b1417f82fe0c1a8dfcde5237b0d1416a51bb870246aa8dcc3810df946de6ed84f2a36b416470b820b00ea13da8d9c387204504a6154812905a946c613991af868a0b728d6c3530db546ae35786fea3531e5c1c951a786a225da8d2c1851c11468e30c8f8ca343052416d4f8586c23e1416a519d839e09da8c2c62d04ed41c683883510ee246128cdc3e9085d46661279106a32343cc279518f8c1e3fb28b0c5d90d9d447603d818ca2070f9c2174f6d9c4e1e5c72ccdc101c615de87e851d033d02f68c780bd0aee2cf41538363020e06cc1be819102de2c5c1a5828f15ed15de05e85771cb2041c87c4f2b8aaa371272cc1071cb206cc1c082a706c606440b78b1706962bdc0f5823f01be262c4bb836d06a20a247b683909cb3041c0d9838106c60a9c0c8816f162e37bc1a583070b9a092c88d8f1f0dc6378484145778aee279a302cde11cb10a9637986770d9102f68c780bd054a29948a286049c07075416d46058e260d8c1c28107168a0e4c6f787990f3a1dc439f89e510f225dc1a88e030a9a06cc7958605069608fc127910306c63354379908319ae2cb432685c519a53cae2a6887906c60e146f789611e56176c1a58cd3049e4474379862f2219447684185c51659440e30186e104be070416b4e0392ee041c06c89d10912183c0608bb504c2044c0d986e10382037c88082da8c0b37841b183851bde0d141558d470c0a1874701460585520d141b186f31f1a0b2c3024f2b870a0d1486f8d47870a)) (q (ReplayFast.packedGroup 6 0xa6c8f392470c822f5a93bc35d06f60d2c156802502e6080414d830903a62bb430090bea2430d741bd82790c66188493c48b78496203493b8c8103a649e489088b6a4f342fc37f52778c8210e42a485331cea12f434b85a908dd49d63578ed0a4e7034413952718ce6129c1594ab3861a485a54bcab3153e0c5454b4ab386360c44559526f855e0c12936c2a1058949ae0fd837d1bed49a62548674a4cf12a40994f4f85620d2a0b2c01d002203520b0c60303823d3a002c165000a0582932c31b19b9498e2a5849f24c33e5c279523585420c3491a525f86ae3f9a92ec1d1012e08f292dc1b9037608d292cc1d101a209da925c03d01a9483615683068cab180c32a4e0386360e3a0e2c107038a06cc0e289bb00ea2674701831b07261e5c3c3920d249626b292acaf71cae053c4ef924f8d461f82925ce091ca2053c35087e0a47f02840c6520da26a380a8f9c16f15ed455e30186770de5380e7018107038a06ca8a0c377073507168f481c48adf19e4340856e9c07380c4bb503b8cee48fa7e3c54d0c523c827d5c54d0c5210e48f94e03835201d44ce898b13760c6c7014f6d89fa3f8a701c9bb06da090403a899d06aa2c6c58f8e270f2e1e643bd878f054226b40b7914124a9202e0b78775a282044a36fc107241907164f38fc712c201d4368894b133a25dc0c78357038a436c4dd836f0eea0e1436f89ad05420c3471387970f3237043c78823047e472c3fed1570fbd1b7e1b78075133a0d5c0fd91330dbd1dd64a589bb06de25dc03a899d06ae262c1208775135a0c347b6477592960dbc03a899d06ae380a0e2c9611f8e07141c28075133a252c3ba89ad05420dcc4bb89e50c1a0d5c0c786d10cfe0c4436c88210f0e1e3c11f924b1ca11dd64bb89e503f6183403a899d06ae19fc36c8821105237043ba86df065a202c12f89d1038208cc11a8e51087211d43578f148dbf394435782970cf71ff44ef41c7a49e2c620e2c97713ca183403a899d06ae252c0c7887710e61b444c5915904820dd492b89ad0542396419a871d20763eac41087590efa071c0e280b722ae066414682890dbe054433d51519c6a37143cc850f22a1495e1c0837506ae063c368867f1cf220843c7829f240d49460cd814f2272397a927c3451cbd3f1e7e389e6a497492c14a4fc78352258403a86d124a226744bb89bb06ae0c6c33f83930f321e0c41187df1cf2145c92789ad05420dac7e382c4a49f26ec03a899d06360e4c3cb877b0f3205bc57b80df24aa262c0fd9067249e336292ac24106da0a2438e81eb053e2c5a929c2ad1cbd49460d4923312ee26ec4f2860d063619fc1c98dd11cf1493e33486970bd216c411a524d99b22cc466a42b786660adc12e467b8cf607ba925c6a11ff52cc62d48b30a48716b49214205840a0a4a924c5a703cd491e06880c9004a388415681691fe549160c58132a48701040f352418e12299291fc1c1058948f62d185f10afa1a5a91dc5a704ed48e68ff852d1cd9424684887e09ff30de41238ff8a0370dcc80d52378ae21a5a7fccb071bed3d9e0278f6685e3056c2aa82f11ff2067291ac38b1bc60b12919c075133948c611f878ea45f48bc54b8319156548be1878313153d48b600f801301a948ae023804505a948a638080dca44f0d4412f51d38bfa11f203ac07523a548961b191d10de51c8616c804b05ad01d6390807524471c1453252218a9a3c828c9c1d52325487e1bc839aa43b0d8c348854b0de5486e0c58ff0a4331524237852d099d3fc6830804105a916761fa859c9f0f3fc414e457f8afe3e1c012521786d60e2a12cc2590db148562d385a305b53b5e76b82daa4270f9c8db52118b0615ec3585203893e47fe1de8e1a8f1b1e3440d51fb83be0b6a8eec5cd0d61410e1269042a05306f40dd82949d7f3c2c814480786b218344038ebf0db146fe66a8c7104b62e7a113c22716b5418616a91f903c93b660ff829680eb474c4f391cf00ea0a9c1ad8ed90cee19f416c814913b13b668df835900ea0a9c390837906b62794306887510f2014c36c834b105208fc126877504be070416a8145030a04fc8304075835201d258ace3d1d6922ee24f8549077a131a03ac9e700ea1c841bc835b239e252c4d68373237e0d644f2860d00a6484458a81f11176037c76c823f068a47fc75f91dc9db3014c43c88750e420d2c1548f0a917708541bc82991176093c88a92031a392c5603a872106f20d6c1cd91bf13ca1834908805310f221d41b983590cee1b6441088291b821cfc3ba8e510cd22c5406f819f23f615544e889df11b63b6434a85a3222234442ec89c6962b0a6414b823f068a093c0ff825f0b1a07048fc85a3162948464f28961062e176c66a8cd30b4217c4907c57b0c7140a614b9087040a009245dc35b06f2423c14c8297210e0d1416c8145027e052490788bb20522942907d20f03fa21e4012520f8cfa292a71ec045008e0b6a106ce3d041a04240868ba2a0e70704839520d81b22eba700ce011659482e2538532a4130d441c852079b821dec0cc8289029e48160f58302a407075c31c52019cea1a528ffc18f06b21b4436e86d90a1e19dc0cf87530ee21c7414f91dca3fb208c39e51fb81822c127f0c47908f610fc7f051f985aa16c416c417d86fe05f2851c2a72145477616b834b038208fc12f51d58a82) (q (ReplayFast.packedGroup 6 0x4a36037807113e1446e08183810dfe1ab415391bb1d5a068c88d89f103764a346e38dbd217e17a40eb865f047a3b8c82d528d8702040c37f86ad054e446c050888d8bda4a3411e4889911242ac44652ab8a7614e450b52a98a7646b2566c53b0a722b32953c47321de2bea952c6ff21a643c2948c48d15b54416882834a9d2b2f4c9488c031a122d8c64f8cf700563a5294ac3851ca24a5414c52a39ba20e4a490c5070a162482496c5010a0e24b2950c57d0ae21a525e6c1b9037e2f3294fc52908e94a7618f8392a53719dc85552998a0e286a855c353215646b294bc06f00ce063294ac34524ed4a4e850907b06ea0dcc53b4bcd8b1615e45e6529199ee2d8c2078ce2a51f2c241a98740a51b3e8c21a528b8f2e1e646e08823143e154c0cf4a1f8a02287a944cd07174a096c63c52878aa60dbc57e528581324a1250fca191612287a942d27f08e610ca505c375214127b64f6831714154a0e2a9819a93eb0c544fa52818b7e1da2561c50b0a0e2b0a93fd1e321e211d27efc3711fbd49f63f7872b07252b8e29d85390a6e2b8a509c5530aa2284c2848a18a3530dbc0cf8dc1235127f628089fc94231404508527b86a2097c12e845308a2338283dc55306de41ea93bc2d90cd2450a939c1a3223e0aa47f95143a3f2450a932c7c10ac51ca63948392948314042858a4095932b5c53487f31591495e2a884dca4ab005c006814c85030dd40c78280a46710e40678e44a3db12048f646fb866e1bea176c54b1cd21bba140cdc10f0e1e3c0cc828105d948be1b791aaa07b40f41a54be986a63712573c37b0df52aae1ea84cc954f2a9c5738aaa954f19fc5534be79c22191a5f0cbe717c21b0c5f4401b8cae006c2c64a3b9cde07a42d68466946748bc51d8a33061a28fa745c2fb24651a061b5868082c3041c0b090f8866b0d74870416186f60cd40b04de1803a005c08240219bc23a2a00dc01b00420412929c2b30695491e11a8233014217ba604c2bd05763022919c12f240d48c60ea80970465481e33882b285e30dcc17850c583da0c5c8628fdea40b063c4a551fd85763212890c16924a5411e6e88e849d6f3adc39b4161a466448403a89e502c225dc0e18c851f62411a553c67d154d448610a912090f3183443c4e59850e329a3c0c34f0f0239628eac34f058d46ae30686b8a2b70d3c1c8515986a61b72874c4a50a6542462e58e8aa0e7126c1d784b6960309041aa871c90f319fc36c480b8ae216b4874478b90461b6415cc7710e3a0ae412f476f8ea61d5c38e877f053e1dbc144417d86ca2c020b0c161020e05f40d9478183d60716150836b242e1e2c177417d838a44240be464583a249ca122cdc3242d05f64b08161020e06cc0e2864506ca279c36881611376262c1b68075133a21d443c834d066e0ce412a8e350f2e1e643c188231a9a2764839864b06361ae433f87df0c06145c2a090d9048a05f44d6424586da0a8491a878f058e166412280370c26433c73d417d82fa491c3c0880aa0e707140b0864506ca35763899072901705bc0fa83068f03074c13b4681861a4242322c161020e06cc89081c502c2456438089e50c8a274424489bb00ea267418d838713160d3c1b683910f3a1cfc3cb878710ea21dc43988790f0246cc4d6925501be2c1408a80b5017e02e4003807b069e0db41c887970ef6037c146879d0e4e1a0430186590ba6176411b871903a2048c88f468181be0d3c1b6827904ee08fc0e081d1051248d488f86810cf2048c0f74781870e0d3c1b683910f3a1cfc3cb877b02de202c58f8b1b15ee2cb405a80df0ffa09e43c092308c8b45644c58de90cee153431a870113ca26ec03a899d06360e1c0c8834f06da0e443cb878710ea21e421c85331cea19144d69255246a070413b80d1223e128c23385af0d3519166f486770c6a19142d18d5ca2b326ec4c58075133a0d3c1b683910f32208c4f3915921b21f7a8acc075133a26ec4c5834f06da0e443cc882313ce35344ec85490e2618b40c8865f0bda3802890c16120e701d44ce926513753fee0e982349f8b17a44454e5986360e443cd8725246a41cc3644d5da08a357466b4df38b5e3c4232bc01f00320412322c1f5222d175632285d50cad2f5e35184fd0d951ff630f8631217d1e06199829f240a0a220fad0b9217d05860fa9223038a07d43fe896106f60d7403a926b133a279c4d6894b0cfe0a84188837317ae0d5c3c08821058a058473c4bd78f0e39443508ffb1bed1ff60e2910903eb0dec0e281f50eb31c1419ac35d073507d64b0837b038a0d7403a81f5133a262c4f389ad0cfe1b441ab837105420c440d4894b22b2063c0d089df238a27945eb80b5101a37cc11f8e59066a20843ac87fc97af01d44ce89e706ae19fc7e289d117ae47527e2c075133a279c33f8cd9163a236c3204df386ae37cc13c87850c06209c73c4ae78d062b9a45bc3711f8907d60e2837b06ba01d48a08709133a279c4f28357035207d44e88fe7104237048d5915a83eb07d44c581a912960dd48ac837b00ea26744f383570cfe21d443c9121047e0d1492b92070c06208413b8fcd038222da0fac1a922b20d740838075133a279c1ab867f22821c244f2887510f202d40fa89d11fce2f5e8fe8b0483eb0d741bd80d1019210e45eb9277068e064c0fa802502e60c0a5ebc26704d6) (ReplayFast.packedGroup 6 0xd0c07880f50a9e3e5c70b8a130cb608ea509c341066e197c88385e30bd220bc2528bcd0b19202637a888d03ea083c07680f10aae1c042a78ead0e122024301865b00a629046de8e95023a08f2404c11d0cbe17a42f180f101ea155c2a78ead259a20249678dbd14261a942c681b90465284e23a853101ea03c440480ed01e63ab4358823313da453406f8f0d15864b445098ae3143e20ac3e090f70ac14b461b78088a59f046c8d752cd8bd2383c2f18ead054e3b5c3538f1f08ea36f495b85311f3e42fc16692cb837608ca446c1f5041e027c44644099afe364c2048b7ca1ef250c23f8944948f291c7ac91169d2b06e42d691050c7d290676b85d093db162c02380db004a0d841338f4e8ba33e5c2e592b521ed083e0fa820f0cbe3a54864860300a603b407880f51d5a1c0408d811d13da36f4520863f06c24b1c52385d0948315e42d685a91ee6009409f82da8ba307d438080f301ea03c4076820f1d2a046c08e89ed08ea14b46de865f0c06014c06f8ead0c7e0d849638a410afa16042e886950dea441488a8272a20b0d8413481d92209290630180530e022b8c38492c90dea13c452092caa5334a644f58f3c9483328452052cba52627ac66852c986c21bfc6f78e0f203a434c1349114a58f0e046f7901e93db155c32f90c90c06014c2a78ead1f2e46bc37f833f066e0d044f650c98b560f424f6d2c707e6129c86485790b5a27b2864d0c90372161c139863ea58f15f41f783ab258b04b4098818ca1930fcc252901d0d2a4742110c22113dd3a560fa820f0aae3a52848c5ab21913a5607a87010a9e0474219865f0c06014c38084731e060f9c7cb90910dfe0cdc1a084350b560f645c580110c7e160c1d5420f83ea1c0432d820f1d294ab601f909ea51738f458680da9d2b390407680f11d5a046c08e8e950af2169c7b98025027e485274ac5f50afa47ac34a833f066e0d0413c910c93db3dcc012420f83ea17842f38e95041d27ae4f6831f062a27aa107c0f501e203cc08e84750a5a36f41078ead085e0f64009858d24de4a2c3528ec4a51710bc1ec801103064ab2937c3810d4e49ba74ac42907ce022c23981f501ea03c42f0820f0bce0fd432d80f301be155c380854f1d5a041c384864b023600cc7cb8e9504ee424437f83690106022695e8e250111424637a866f24fe0eac0b489f09ee705140284e958116155c2a781b91ee6020c74a92bc9ee70d8413c83410496424437f4e959ee6389400883ab0cde1bfc1b48089a5160e42041cd091a0e327c6718b630bf616fc01780590112020a70cc5531c3138961a8835312f51d1e0368041014518263a3819c83eb07d42ab87011dea153c3848609036524b68dd8dc684cb154c132819c8c1311e4220853108f60e1c596910115ee172c0c4816f09de1ac42c582ab0cd2182493b8e3d05b6013c0f8833b1c4a3c0c106892d16c6334464f821d1d294b0e0608944a58301048b34f41854e3d0295fd0d11c1d4aee0d1818ca177051409f911e91f7246449588fb06da42aa0fac70903ea393200dc0730dea172c00d86a507e53b5e8dd838107e61ab437f4b15868a0cec16e41f59dae10e423a8701165a172c0fa83e70d4a2c546fd862d20461a5458585f4a047076c2d18b0c962b0e1c76b843908ea2cb40fa81032376408c35283e70b9603e47568b152462034c82d865f24b6425282dc65b0bd20f5c2354b15870e3b5c21c8475165a07d408191bb20461a942e58ead162a197c77190950372416c5e2884a962b3b5c21c8475165a07d41f385cb0cb617d404585a3162a11aa0faced7087211d459685cb070e06440398ead07e644bc85d83610c5a37bc95981f501a21ac4952911f055619a4133813f05b942ee76b843908ea01cc59685cb07e644bc0c88ead0e024aec358866f0cd24afc32d8add2176172c358866900e64b041f94ca1a5863264650822916b14b0e9618b65043e2d6a961c221043a334a960c4351f4e416a95fcb1525654af62808507159d4aee8978b2d0b961a9c95d512f8c4a44ba95dc2a70d2a2c54959909503762c5a959c65f08d617b40454ed78e123b5c726528587e615f41d551af80e6172c01992b507e5006e2c690290035446e09f81451e153b5e2ab87010a9e3ab40c88387165a4a141b08def1dae1aac35292b5203a36f432f858d0b4e168c74e827704ea01148d74ed7870e064494283611bde3b5c88d80ff01f22cb42ab87010a9e3ab490890d1256611d4296838703220d846f78b2d0346453432f8ee32296009487ac2a921e9453686891eb0d6245342fa52859dae446c0818b2d01fe03e40c885570e02153c7569285257305c495a9190a56f163434a81b905b54ad62748f96a50b0e1c8118b2d2422434431f865f23d617d4358858b055619bc918802522d643d609f81329daf2cb41c3819122363ab42ab8ed706c237bc94283e70d561a946de90f4a50b0e1c0c883611bde2cb4380854f1d5a484486892b306c21c0459690d1070e068c95a86b123d64a141ec842ca56b0aac956818b24ed4ace23990909daf3b5c958c3e723c614b4957c17109e53b5e88d8b2d0322155c380854f2422434431f865f0bc21ac43378f97165a484438090d10c7e197c2f086b10cd2068c956818b1dad4ab6217818d028a0f62786cced1a1233dc5d28f0d16c5446e384911b1c99))))) (q (q (q (ReplayFast.packedGroup 6 0x8c04487090aae06cc0d180a1212d00d62858ac4804700d401184790a6214a4296847b0112077c135865f0292205c2648ee9024109ae2e382d10be9077e3808089006a008c23c8441087e14a4296847b1dea3ab458883eb1106197c849863f03be11e4298847b0a5a14a41f388830cbe10fc77a90930c7e3ab43128361013a0524090826b22ee4a92441c08b11590336066802491030a9c38dc38106050d36154871a83cb14ec4b240238e0200d41a6847508720224011852d0a5236f40f2865f212618fc1698361023609cc0a491bc869b022401a802303ca0d322f0c54911b6388c7cb83f30796128c776434d823a0d322e8c5790b0e18fa260c5ad1f350da61548f76869b05240c68f011a2d072e2b881ca83cb008c01a80ed01e23ab404481e508ea14b4294843905a217d48f5833f066e0b4c0a482d483cb171c04585f50af21a4c266814b11f5008e01a802303ca027421941e5806a04742f08089006a008c23a82d10cb61c0421c8a410a6214a42968dbd01ea284c07980df1d5a1c2408d8149099619dc345858d037206fc13b8f0d03ca46ec76284f30dea053c7cf834d06d2154c0cd87531b82208c3cb86db112a4a744554369837209dc4f591bf1101079621c81e50d621bfc1b48a411112154c564819e83cb06fc1c08303029e290470688831421008e01a811d0045077e0dc84c10d164072011c3e908e600d407680f11d5a0224011843507860f1432f860300a6130c0ef811b0ba2079416d45d186c246c4260c60300a606e4882901d067e1bd472941df8982020e25e8f968047022401a865b0e021c242f3808b07d20f9c23983f501ea284c07680f101e6037c75681070c96046c2e88149099a1a2c0c6802303be020a011c6b103061bfc01183411521077e0a78149099a1a2c33b8a4100660a9c1c08169060a383450881df1ee60094441c88906da220a0efc1c103be27f411f86009c1b4a0c564c7531b82208c3cb8e0d0a022b22706cae3142f0dbc1c849fd948228444fe8ae3142e1e641c8836d0a0227fa50bc771104649ec8d68a16806b1c242ab803503653006715829685a738141694817902e132a56dc69305ad291e18a8f3c948314ec29c89d4943b1a2c7294a1380e2291a4f6ceeb05a7132416984c683bf06e4775858d0d26077c26688fb8286009238fc435077a0f0c31f42d18a5214b434985a5098d0886007800d020900d65968387011200d423c847b22022bdc296852903eb172c277816f09961a2c35840359d5a0e1c044822103ea459c021803505a211d201ac089044207d4960916702960b6c34586930cee010c01e80130e1227b407f8103148e3ab459681910e02172c76b8a410b1a14d42a4871f067600d238fc2db0cee1c0438482d5068a00d688380350ab21c7c67084111c191c7e23f848d11f515662ac8c77199e33846008c9d042e1c7a01acd05174a31e464f8cf71a1200d467142d18a5214b40c884c9098e052c0a182d11bde447a0fac1f5011115662ac8a13143a245c560c487158128766e790aa9427249c2438ada93db0e1c8f585f50d2616947d9422184420222456c14909911b4e16d82d906c20792312c361258d186634591f6860b0d84866422181fe040c5238ead165a0e1c0d1814903ea026493989f10b16160493f8473143907d60a492ba811307d40448ef501e210e48138475060a202408d811d044248c482d823a844307d40448ef5023a046c078843908ea0c1476b902710121c0444680f301be3ab438485d10c06196c316862504422b0c4568e250c320fcc84a84a50d4a1bfc27a8369029e4a6489981988c3315f42e586950dfe0cfc19b91d084434a4c6828c9f19ee2d8c20d82208ba3465c32f430583ea022421c847507d21c0477a80ed01e2409c756811b023a44bc959865b0c320c1411e823b24b6075470b80250b1a0a9c09f816924cd0c1677a843908ea046c95986190c5a03c4019912f023a0fa475686d3060a10d47d3908d1c72174437f833f066e480416b488d8a7614dc4ee4305854e0e0418286a713e2061495b408983ea1c0404489ed142611e4220847b1d5a026c090820f037601e44468809070a41ac19d9294979b45ec6a048ad8a16141c4564a1383ea27b40448479088210fc298852d08f63ab43808a1300da427c32f80931c7a0d8403687010312062c74a8bcd0dfe009419f81329c7b18fc2bc85ad0b5238f284fc06d0b8e17d42bc85a70b4638f695682da942702244f681f508f611e4220843f0a623ab438081211426197c71e8d171d2b189c38086f50b964b2271ec65f0c7e036c2d48e3c9427196c2e385f50b4e168c94549ed83ea02244f6809f0bda284c09049ed83ea0274044812113da284e32f9091086927b60fa809d011227b423d83eb1ca2291c1f383f5020e196c0458a1f14252b8e1a9850113c5284e325808293db1bd40fa809d01121c04090847b07ce0fac5888479088210fc2988ead14261ac42c5866913da223416d4a1f8a02141c4eb4a139426061444681bb13e1284e15386a724ee4adc1b085e721d6036a446c045213d202676b8e16841f48c480680da811307d408e88090dfe0e041b4888d03ea083c07680f101ea03cc06f8ead0e021c242ab8a1308ea36f429684f10112196c405823d039e18fa044c65f0bc638a4806823303aa036c0448f0c9427) (ReplayFast.packedGroup 6 0x4b8606f90a0a5bf070c5ca52dd823600ca96dc36d07214b661a98fe6a5af0d4c2894245861a0d3c122901aa5ab14ec1a991f6a5a714ec492c353174d247e4928485123d4b4622d838ea59f006c37e52cd8e0246e2965c31507253eb61bf8fac9bbf1a0c6ef4fdb86ca3f6a964c31b07254b1e6e88898a5830d6c80552b785420c4435182f0a0070d4c801474186ae1d046a652b386ee0c0a956c7e510463532953c31907254a960a78564a53306ac08252958a8e1c0c2b44d0d9a1a33b2949c3791bed4a2e2a38568a4cb49944154d678076359a809c2a706c2404a8dfc375237d4a0e25a83baa1d700f48754d0d9a1a136c62252818bfe0a62084c5710af618ea040c109010149fe3489186a4f70d64306853b0db949ce2d486e11d6527ce2ee85d913e53fde2648ff7099549a61128ccca4cf172c3fa509b809e0e9c84d4aad95262ab41888a9a8f63013c3d852178b8e08ea900c5af1b9524d6242860b116924a690089350c2224a2900c60f0c1a24aa309c64f0bf6096c309428186de0d3c150838b05021e5a8dfc49101c646fa8fbc36f0aa639928e8c3590c1a22d28dfc5530a762bf28dec37d24f13a2618a92169c6f10e471b4d678b3e3a225bdd1bd1ace2dea6c7c04d008606326b3cd670826363a8ded1bd170e0ff46bc51bd87f2101c5b94ca7842e329a8d8ccd9095e332a56cc53f0d0a42aa263c52d0a52131a492cad9124a11fc4944ad9891a121c56c50a7a04e429a8d7c549098d3a2674483ba923f122c248891ea32f033c13b509389163672514c60f1451372e2a18dca9e0b424c78286368d6f46b435b838ea30f0a9c7c750bd902a46b2224c5070cfa1504368849b0aa240bc3f187e50f9a208c25b86db0dae0c9c22485249ffb0d4c3068ffd24113a5639387e89c7b0c6c8bb483586be1c3c72d46259d2a18948f488c88c4b38f485e86250a6e233c74a8535106a23046f486350d223d0c46283bd069e0c6c465838d0a1649943cf50bd86da0dbc4619183117920d63128537119e38f4904879f0f82158c7e9850b11a2232c343c49f07ce13cc1de8189085d18963128f1b1c79189674a8e3d0c4a171c1f488cb09162354314865e8c4b14dc4678831106a3a5471e8535217a232c24588d50c523d0c1e486251bd21a1c57f46258872189423c50bd906220d41de8f430c5e18742c68e69217945ee30e8f8ca2ef49f47e9516f8aa214042af4fc382923f0a8b1c14122c5436629d90d8a2a703ec821514d856249a2897c34900a6180c19e8278a11f00b463b4f55a11e3d52589d02916253b2e1aa8eca9fd70d847f544e18d46138245ac53b1169412e03b904aa20b0f141a68024a203273c27d89cc9e9f064c7a74b6f96de10345c250fb86b21b6a87bc337060d437e3f9896ca19b076416a50a383b23dca84fc015001a036a84ecf3d08e94246283894686d304fc1b4412d825a0632846cb6104323272444c5c511112b262d28ac8a0d72d7464d821d1995416e2d783d89417038c505504d81c6454a813c015001a034a800c36f24113ece02483d49f4f11948484f9f9c5613c27bbc2510c012bfe2c6824b15fd3d662b883f29e7b14b429484ca9e1b0d8c3794eeda4fa158a562c1b91589225603888949d2b14ec46b4e53868a0a9c86f4e4980220aa40a19060869b128c1a64e3d8a72233250ec2ab143938e620a8d689c1b06448514e018c564872564c04907ad2b160de8274952314e429b8ac6951b14e429b8a8c94333e642354a118c06014a1b4c4a706d127f61b6920891f7142c4e048ad8a16260a455c7f3131d22568268f591f15222e285895a911343cc27c4883891a121c4e048179c0a0f4472485af05b52026864865e8e3f333c5b0821d193918fe2f18e288c4b153404491f108d917862d283d68ad714ec29b8ad28ab3067c1d4cdc324110b4629c8537139909ae28085071431083e1b09000813f0d8c84186f281131534233402385520aac8eb401b8112008c00d809f013611e4220843f08f60ea477a812104d618fc10781df05a109ae23c843f08f60ea438085ed0cbe10d438f901704d50b460a483a900f2371c404849f06d20e148c341f5842613c204fc01b01121c242ab847908f614b429481b3070e2cb488081f515ed006e0118089003603d407880ed1d5a0b4421c8475013e156408c856b0bc1156621c8475013e202475681492462077c2ac86250049027e21c84750a923ab404f85ed07d2197c30180530a66128484a81b9037608da31fc1df03aa07c411e86930d16222a2acc809105e08ea169c33f05b90b4600d80ed01e203d408e87010112008c2ac8ead029218fc23a8dbd0a5a14a416984cb099208f4349868b0bc60b4231fc1df02922024918823b004a20bc312c4a306d11566756809f0bda10d4219865f078a09ac2e88025212e08ec0b48e1684d7180c02981cf0c4a385c84e41df83724b2a00dc02301123ab40ef826b0872152423a80731dae156431f90fb254e39441a48053003645ba31fc1911c011566135843908ea077c04485490e12155c8d7911884d7077c01180890e021c24135401b8cb617a4883801a85a30f54009858c84d73ab410a85570366068c59681030292425c04b9273037206fc2c581bb0af2160416d8b170d620f5433b84d3037606e4135850b0ab109ae6848c9f188a300c9408cd083bf)) (q (ReplayFast.packedGroup 6 0x21ba68fc53f0cfa13f485e4843862a21f41b583531d12210c3cc8dcb10463daa66dc3532552329e416872b1d111c6e38d886f037e3cc264cc53b191b0d4c18d92c70fbd1c6e0dd81bf0e362c5c4234c358e0e2cea5f0c53b25522ebe703916e8e37155443e83530e36053c5d74bd98c0645625d7c36f2266067212bc19104ad2d3e0ad90c6916b141c98248879046415a426c53b0abd210e435928f10f920e61438c9c85d31b2c7f7839284af0e1c6f741df83be0624421871b109a0d440c481bb037220e442c836b062a30f47138b1b163e31c464c8b9f05d21e5c12b878e9087006442f483d871e3fbc36642e5907a210c1728c3c90870bac61a8c98907b336c61a8c4a906f06ec0dc8c85194e33722c3cc8318e21af463c429386b2183424588b480330dec0de81bf00320d7c2c34019909a20dc14981bd003206fc1a5883900650a4e1cc8837052620e45d781b904b6321241cc013003e047c0694837852620e40ef81bb037220dc5ec888e906f077c009801f109620dc10c81ad01a520de0dd81b904b620da10cc1bb03722e6c5a78219172920e60de81bf0732161e1a581ad233d0a4e0298def0526161a2e8c67f10f9161e1ad85870732174442181ad037220e40c481c31ca620f41878c8c90870d6c2c385d1037206ec0d68839038620de5ab869d98e20874636465798e22d6c10c8c988ba306b441d45878ba2161c1ad85790b160e6434b809b108634922e8c1bb037208cc2c3c1ad106d0a4e0298def1a3e004c00f810701a606ec0dc829303be161c5ca8b9b173e085c425458783be06ec0dc884b211a043c5ad8b57042e2d62149c5d10b0e041c00980190146007c069835b0af206ec0de858b0732062c0d492390d3a0a4c5f082950cad0a4e0dd81bd0372037c7338293110d161e2c385790026007c08380d306b600642c581b924b640a498086970352062c0828be1110e399e7338c771812333a733ce67021630245cf4d1f8732347a8cfc0130032007c0698032917306f40df835d158a28441a548a3914619fc45c4843908619fc41d51498c6a0d9456243e186ba004c0de81b9003e0f8456251238136077a7c9c30d07253de60d588469ca706ec0df92b29bb3150c2b448b1909a030443248a18362217a38dc1bb037e1c6a44dc8a10cfe22c2443c88701c6226a512c6af1ca124a619b83028c2f185c37e833706821bc4294860091eb1aac37b48f3812e074411948f18d223de2388c1fb1c7515ee49488f111e6182c47a420f841e44bc1bc914f048e0d6c1a3922b1625083e1bc824706b637bc6ea9149144a083c1bc835b0736006c1bc835b0736448c8a4827105b61b8412385a91baa453c58980d116a2376431b857b0bfa394c7b28f931ca2478c908420fa292448c1bc835b07361c441078271233d083e1bc8711229237541238395041e011c6f481ad25011c468a483791baa0d6c6f782470e2228961ca804714494a0674d82988e2345241bc8247229e1c440688b128e23448c8a4827105b616a438883790c6e4a0408d9327036201d2993c1b111a51c468a4837906b60e6c38880751d42046c469514986f23754123835b04e607648a4917f01f60a623a1c1150e8615828a4cea100e24a4a891c24706b60de48a49123225e0d2a8a4c379229e091c0228b12844f45249938225044d4c9e5ab822918e14c9600a800d01a94c8e1f3869ea18f13f486353218292372a5ffc36f226641325f5cc0317d6135c5ff517b849e45ea98fc4ff091a158a98ec53906de4c6e308910aa633168c70753178e86045298ac551260905e6253817909e94c4e35586a50b194c4627a930f8a4e15a2986c5532099442e1a9910a9e2f0f9c279455d89f6126c2ae8f1709754c2e1d78454a61319fc18d90bc84d309a4137834a994b1714338858c986b0b9c1718ca485cb312c1728c34a60f026404880249e1f376c76247c58802124c3e28f0e89833bac260846a810301540148080a60b14dc2af46098aa618242ae5303887e11e2136c04704da0b3c8374ead9e821ac2512cead144946f675691bca20b3ab488243059d5a0c1257fcead15fd027e756809ea2ff3ab48bf50bb9d5a42ea88dcead22350bb675682ec8ffb3ab43fe516b9d5a45aa93ccead24f13afe7568ebe9fc33ab47f0420b9d5a082a785cead1e15447e756911ea2273ab48894f579d5a3d5a85fcead217d43b675690eca03f3ab480f4b139d5a2c4a80ecead203938867568e20a10b3ab484250959d5a4252841cead2105403e756900e9eab3ab47aa4e919d5a3a42734cead1cd11636756858c804b3ab40124f6f808601b421383f31d1a236c1ea47a78f4e3dba7cac0451f291da602183d28b7716ec3b44fc59d5a077c7e253018cb618e297fcb010f314bf62ca8274840b3ab41be8247054e37648a78195225e48ac012928d04094bee1a2833b05a94be631e85ab08d135ce0e18260819b3ab406380cc8b2b3ab42ca8032977f2efc6b98bbb089a2eda6b9c45108a635a25dfcd95177e113c6b952f792ee183c4f252f586de0992979c31f24f94bc62488eeca5df1a8459052d78a764b5a976c4910ac54b8e1bb8f8a9cb30dec37f4d2197b63964690514998f62d941118cd28e771cec971821722914bae3ef85011fb14ba67ec927aa5cf096c67d52e58e1e487a846d08d18ed4b8e64c821b19a5) (ReplayFast.packedGroup 6 0xdbc442484190823a3c4224fc1888a3f0494a887ea12b187c6924fc1a12a0d4c35b839d0742218c4338fe70c1612047e046b783561adc42451499c4645247a14f31854e3cc28fec315251d46f61f39190a2d70f9c95750ff8cee1b7430190fea2931b8431a84cd1f2a3bd235bd2950d6d44ce0d78832a23f0d4c44c511b8c16442a35bc6b710fe42ec1a9911f1b8a446c06f85411dea219a88fc50f21760dbc88f91231bb221b288fc50f21760dbc88f886d224719f4855511f8ace1554438849f07ce3b148f18fe5087e061469284cb0b5e422a88dc3530da2063c1d183a10a4a1e5c41088990d8646b2889c6af09ed1ade43f90bb1d1e1adc4364b43813a063235bc6b70a860f0e1ce839f10e2441424f8b431ac213c429983c3087e3492882c3e710e142fe21e858aa12b15044334e8f873a0e8c59cc67d0a7e3a3c584489f87460e7c0ad84df0fae1d6c80d46b787461adc3e9c6a306e6056c59c46b790b615540c783a3073e0e8484a887f0da21e443c987990fa620ac26f84dd029e06c435087df0d6e227c1c08f8aa12b21fc2a09095217706c4430509590ce394c5f446b786a60dbc35b48938702224a842c35b1d2d420e2e58f6ea073074c2f4823ca03f1a2c012483190620692572d29115c94076899893ca01f0dc481c4fe180e620ba64ec21719393cbe021842b0b4a3b4c46d83d69e170df4797447d886e11f276dc62b0cc137c619f8df09cd30e146fb4de78c164b9a009c0131bcd37be0098dee9c43004c9834d2580264c4a102c0130409033600980cc9817004c9334aff802646f2562c0132209228e0098afe813f004c04f402180260082450c0132175226e009911a85db004c17647fd80261ff242fc01322d521660098eda8aff004c2bf484b80263f82105c013041520ee0098f0a906f004c88f48318026444a3fac013217d181600986048d2f004c80f458d802640721d2c0130749162e0098e208b03004c842457980264252163c013210506f6009900e8377004c3fa41b9802639a2012c0130b190066012801380260b1c00c4013803206ec00981b90e7608542c085790bea027418f9278803306f400c885e87c3430c29691fe83bf070c76541bd906e004e1f0884b03be06ec0dc82332246062c42c81bd002620c441d41bd9096077c0dd81b90466062c42c80a107c206f42bc858b0d2e349468788a30a16226a1f0c3e11096077c45083652565228642581df158a212c2c08579037606e411a865b248d0f8642581df0b0215e40dd81b9035a0f849234019872e0062418c1b919ba47f460541bd837206f442581df11420d941399149035e48b2163c831058d4c9e00d80dca6030d0c37e52e78a82442a968c55323a14b1e88481b291430b1c45052b3858e217a941c55317fd4a0633f90aaa3a312448e8527f8a76442a93cc1bb0372195a418c013106149d6775804b80961332777c4c3079e3bba92dc1fd02020a5a7cfc4d11f3d48e62a686f2a46b01ac02085b11ed148ae17e82f706954756092805d0e2903a602e80a701d147063708084a33f0ab482951858b4e171c21485f4845b01e4116514791b6371a867c04f084a20bc7c488db1f313b562508e36902b14ec33f88150fbd184e01784131da9072622885990392433c3095133929e35344a351119ece11aa87ec37d1c39439e93e855ea18f0c6c45850c5a5ce2e8a0e2c34f03893d461a78f509d7f0df475f50bd86e2451a5a7c373169d42e60c891c0a16f00e49414e4b8b9a392a846c17724e932962f591108c2f1c0430b41bf837e32927e7c5431f9d41c61b1927ea053168c7594f5786823d5a811c62121711e0618a878085730d5415c41ef836e07ba7eac37121f93de61b890c48aff17342bf4f6b867e439a0e2c30d03893d461b592349d7f40a475f4b07870a2c1a787c36d20e1008e1a3802290f30d5443c4681869e1a0276dc38124f1202e2d0880a856f0c8c15b428386e20a0a30cc2ab0c3139f62d090229ccf067c729c0df1de937be46d8f51032a064c1f880cd004a0f2c73e4de79ca245ec9894bc3855e19d2521c48d0922290a5cdc49f1e2d2e362ab81b323d207925a2c7011cb522e625184c891634b442af48938e061bf2448c3650c6a3f52447c0cf23091d661c2834a803322e400c4257861a0a848ea401f81c64a1a009c013003e08661bd8758803f004c1b28257111d004e0838013003e034c10c4875803601d210ccbc310ea041c94a8b45112237bc3749221043122461c38875111f4a5403e421983be08640c58de7111e22c40dd81b9172a2e6c10b8b9e911f06e44478893112203045ca8b8d05762e7a6f3c1bf03723b6a10cc1df116208644254cdb87ce3c3a5e1c1df106e212a43ec5d9107921d60de81b906be09cc00c486f862a49f4766486ba61a038c6f3486581c646a242cc1bf03720d8416a485586260e3a423c5db1079210e38380dc8e370c342e8c353216e1b6a163c71b10b20c5443e836b058e4a3c43542c790fa1c6c42c835303720b1c0cb8f791d1221d43cc853b10464aa43ef867723422152163c86f0e36216418a887d06a615e42c5884710861a5c42a85d10542326443a8dcb026a0b1c3c187991d11210e437871b10b221f40df81b902920b6c16a8677067a336c43a849f10fa210c2a08e3710c921be38d8859062a16042c586b11786))) (q (q (ReplayFast.packedGroup 6 0x380e8c686c893ff26e44ff887f11a226241b683531d1e210c19f8337070225244d58bff062a143c94790ab2502275c33b8f8f133527fe43f89b913c2380c1a988d1035627fc1c887990f3a208c39f85451312252458480e3211610e44eb860308da430c05a89c5091e044a701c1ab13fe379c4e7487f9c060e2443f4e039c0606ca84cc5e907864262869c31b1335380e4dc8e0311a244a48c190d2a2534424701c9df10fe44a40d9925106a6380c1c8525186da2622916c8a123f1475626f84cc83df07bc17750eb830a082a70cc6330d2921fe87589b921b6277c43f88d1035247542a9894890ff23440d4820f23b214ec4a48e1910fd476624889e0a3ab27848e88974a37f0e149674e078a76158470387f2a2d71b6c4e2515186ba4712882c5db063a1b3a1e4c3c91e8543ae87590db137143fe1ac886c8e5b154c396930ca1d7278446889b90352277c4c491bf1291108e1d6842290ef21dc1eb40f381e64752074c0f301d11c6607987188adf03cc2b741ef81e607ba005c0f300151c5607987148fe303cc3f8471781e61c5a869c9cf216225d2845c35301c645424ffc36f06da27fa826c5d90d99411e6e990071c613f1e6e98fc71c613f6e0608ba89f8f08848034ea787023a3e38386fc9c5b3d4c251883a81af43ac06b8ea71c5939b631691309cd7208c36891591d06145c15c4d47848e0e0c0c88e511a8e0d2c6fb86710c8e1ac272bc7f51659380e1c3853b0f32208c967887e9bdf0a847ef4de38d8e19347404b4da1a63ab2573c35712691b6e87f86da913f0d4c941487f8fbe266a43dc1fb20f2037c928487780220eaa438c48b23b121b67e68e071169219e1b68e64811318ac0c88de90a9a3f1c21c80891cea16bc72780d111460f5c431c3e91e3521860ed82d6909b1e5c3f18821071e213436192a890b71c2c53241e183c23efc93a4857829e4b8a428c7011fb5213e24f916a909310e4736483387021a9c37f47d7894a443a3c8c6fd26020cdc30285330df717f437846b7887e187c6df44df879644cc77a44c38a923a3a079c6b701e621da197c32f23510f0e04b9121011e006212bcde304ad03ce079850b0a0e1404431886d10e2441424f818789e605ac0ba818723c614a4220908b078a00620c3c49f09e605d40c3858b2206065422084c2874741f423c43a187e213ca1cecf9709f105fe1c386af02fd0cbe06f932285db411c3f940f38d6e21dc1d183a101e621240c7855305da2184959832f10fe1c145a68f5e865f0bb443092b30d6e21dc07988490aa649e2176c6b710ee03cc4248553073a21c41e1887b09be21fc3808e6b10b61bf419b861711ea0c545a282ed05a20cba26fc5530f210f0e079884906de1adc43b85530786158c3f187ef1b821cac0cf900101be213c26f8833209a435442844df81e6212435b887706de154c1ce887107220ca493385390a6e219c6f7886c878703cc424839d10e21adc43b84850916219c431932301be41ec29a8537078621b2079c39d10e21adc43b81a910c21bec26f887b09221214245883310ce218c07991050d3d137e1c386b710ee137c91492cf0f3221fc44388568df706a4430839d10e21adc43b85630fde1cac1c991bb062a216a26fd229237621fc42d83531d110e7e1c38e56873b137c430839d035221221cec18f09be21841ce86b710ee15441d1839f0742157c7af87e30da21f4443f92570e0a1a8426f8ae710c1137e35b88770aa2137c44f885b073a0e041b783a3073e09942af832f029e1f8c3e892570d421bea26fc849073a1adc43b83870aa20e8c1cf832f0abe1f8c3e8925709be1a840a782e710b61bee7c592ae873b4a4441986b710ee0e8c1cf839d24ae1f5c395922d25ce380c430439d8df64b9c430929110661adc43b853b10fe14dc43686a310b641c442b831b073a48b60d38848873b1adc43b92e710c214e429b887b10da219c29d887f245a0e7444c879f0f82158c2458863077a34aa973d291035a20ca948d29110c24ace35b88770a7647a443f52918d6e21dc1cf83a325221f4492b855109be1bec43d853710da14ec43f92f105ce216c83892af8636215a37dc6a10d6e21dc29d887f0a72219c5a287010df54a4635b88770a7621fc29b886d0a72219c3cb87e325da21ec314921d2592215a701c6b710ee14dc436853910ce14ec43f922d0aa2227c1b7885b20e2380c42b52798da2499a3c8c18f07420e8c368853b0f221f94426526787460e840c78f5ea45b0d3c1a88857114a213a197c3a30742157c19787e306520c9c2924baf8a762ebc3ef5133a26638da198c6771bd10cbe1d183a111620cbc1988f5ea267128c41b50bb885636227e0c043200d3d660368f591d190bce0f682f2915f1c0c53246b78d6e42ea420d1eb0bdd1ade35b8863035621244208867186a22bc43d4e8f88723dc424f819503262c940ba83f11fc92c962c5801907961322457c84110ce44cc1b788af0f3a0e4c1c8831506a6216c449887e915f123c21c85450bb20e741cf87bb083e140c9168871164a3dc2452c6911bd1211646d8def01e24b72420cfc110f6111435b870714ca3a3c73580dd1656211494a8dd9035e088443f83d3108248b445791fd114948b6284886c90830e744208d690906218a834c3d51f9d3a3e35b88858e0e1bdc5958569253e172c834484586da) (ReplayFast.packedGroup 6 0xe7c07c80ff06c20da4450801903b203448a582d51f0a0aac31a8e189107155c0d992b1122e220c0028369073e037c450883703b241fc93380b500f6205c02849198a9a027a48bc50b0a0e270a48ad0231a49243e28589ca8df7141c45846058df61812482c6af061123fe29d89be91cf14dc4db484f86ae264a30dc3110d950c4e3578b2c80ff169c2f740058aae06cc03f884f0aae00140d94115832205c4931400580fe064446d80050c360e7c59680df01fe03e435286ab11460c4c08a858b121e4aec03d91672496010c5df89191582499a08ac313000a0e7c07c80ff245201fc0c888db022a142c48b411591ce037c5208ac10b164aec03d81150e7a208c28587df1395239e2858a9a8627001459686ab0d4a228c350839f01f203fc06f807f0322236c9148a412376186c473858b121e4aec03d91672496010c5df88ff062624ac40a890491ff155c933848d15ca4c2455148e7800a2cb435586a511461a841cf80f901fe037c03f819111b648a452091bb2212186c48791250626162c95d91670086133433b83930f2e1e6441191ad11ce245485e88fea24b11bc06f8a410aae162c95d807b0a160c6c6e787292502121c572490f8bd2197a237c50b132901fe7269125017a00148928089111a243c03f892110262cb446786a108dd243e00291250112190488491bb165a1a844878a9d158626cc2468d98921f2234905890f25164c244d8830d0d060ba2945d30913b9243e4d08999132219f4487520ba4160d3c44688ad06da0e443cc8823251614146a689caa5171f7c4ee520b932a14144cc51258aae44940d94047808e3a6a892d12524520012892c5570366155c2a78191073e4ae459650f9890e1cb27cec37515f900160028f9d0aae43e288cc0431bf13e762ab8713123a06ca471c54b087e11040dc858b09951ade1b2854b093e1a943558edf0d6e238a48ec3650a96127c0c88533087e2cb435286ab1dbe238e0dc86f2800b155c00292b1036519ae1b6915a80ff208c48e88e311ad0016002807f12424a2c0be8641120e36d21e6c683118901fe2ab81b30aae00144908171165a1a84352866b0ac6247c8c8807f079919ae3f38725119e11be4648fe31189119e1a988d6879b10e438983870a9a3e0c10540058aae06cc00280dc80ff0fbc93a80d108d6408c1e68024800b001421c855700fe1c4c31a8de90a9a3e747c184670cd613dc37a820b0365119e21c83e708de1e842334f838326482a237c0d108de302c88c466b9bd23e74840863501a237fc1e681bb0d3619ac2784a938a5a478a210c4870922274a002c00507ce464403fc557224900162ab80050d5e4462002c557123e134c0d9819722fa05c48d9919107b62a4c2b18c5f1b2e32f43f485bf0f764b1c9598d3d000a1d3c3b58f831dee01fc21052c7955a34f2549c50b15862a4c6674ecf9d9e032400c52b3997a0b8c69e490f862a0ba2486c90d075e243a957c433085e16941ec4759848e1d62948c36f22b5238e48391ac91c30c542e843138626238c470431386320c4c48046758cea3b7a945c91f1b392bf62a98afca11f31dc0da8055211e1c6275ec1cf07292a7675e8aa10cfa2a72313c491090e2b2a30dc61b0c4e34945965283890a47da93cc34f174d247648d891d1a9a240a46fc52709e92376300802491b3237446c8b0911bd10c62b885c507b210c293ac6330c420092767cecf0031499e98b8562a4c319f425d5257906e129c9304831870620c2767ce911d9d2b062468ac08ceb129433a5251862a4bc2916d1571e2d47763f7872b22b5455e0ba9156a3b30d3c8635179848e09ca731c47f1cc5455e0b5801891c70c34471514993fe47a400f51318352007a894c9ff0e0a007a7f4d2fb1fd20b6a869c1cf1bca09dc37091149ae71dc46b950bfa3e23d0a85cc70d2515007e00f908ba52a27fa706c5090d061b3a58bc3e908e9007e00f81b287c344c486183e1204e42fa00fc01f245227fa44ad02300490dfe15390b923e605bc1bf8895162d007e00f89de8f87454c00c4681870e06445918e3701a20324251885f0415007e4f0801f11a226e43e189750d020d448c189490aa6394c6e247c3a58e007e46891d913c226e400f89ff11a206cc340854d032225d44c4836d24121e7c3e092ed0a0e275c06e84df22911a064ba8459139d007e4dc88d113fe1a043e186351312252400f855301c614dc8d489d7243a434a3e1cf8f003f262400f8948800f001c38c468186ca1f0c976850b0a0e1a044eb477981be47ca340c54b06ca27143bc90d313360e4c3ce879b0e4e1c948c6868101fe03e42c58e0d12be028495d4e0d8bb63fb48ab86c88d0347cc57b89ab029e1a023e1c3870fde1cac1c990d3062a26ac0b78e0d1f1647cc153824b245a1fd23bcc54b029245e490e86910c62187c26684cb078a128441b80251bb6172c596400b8e9a002a22cc351092214e4060860f22523b3428d84590f861cac3bc908aa2530d443f287ef0ee21cac845c263065a4822131c0c10c1e098a7c7c539139d3b7e318861f0049181e0688b228baf175c30386588c8f191c33891dc93ff278c43fc87f036227fa2bac5751dbd27fe43f89ff035626e483283531f1e25247288f1b06de3bd403985cb07e60e4406f879917d2208c2878b090db6275a7c7c9e11292273c747c36f1bcd)) (q (ReplayFast.packedGroup 6 0x141d1807307ce2f2403381a91d7501ce0028397074601cc384843187ce10cc88191eb1de50e8e002807310ea1794382807310ea284c00287090bee0e8c6508a42874701cc43a8a13000a1c242fb81a90e3e079421883a319f121d60398875000a06248db8f030e8e1c242fb873b1486222c67b487590ea1c24002487580e617dc43a891f14864ca434f4875999e01cc2fb8cf90d8a33da2f2c1a923b510c6515872d13dd0e8e4f9872d0bb228ba039c00506ba0e5c1d1807300ce06a40c48de112623aa44068de523760fb693883ec80e70e8c002839706ba155c039849f035210c481c8875111217940bb8ca2911317b48b445e59bc2088424f84c320b20f5440683ed030a47347d484cc886342340d48221093e0e5c1ae807f1e2e3b140379157239a479c75485e5032a3794745826880e70e8c002835d086206a4444862d23ce01cc78d4889817a2222277cde120da3aa4739857d1bca494a218c3a3000a155c27781a920b220348dd84308e4717b4219443183524164110839706ba10c403791cd23ce379476186e70a9d10c61f38f1709ee2c0c218823b19b608ca277c3a3000a0e5c1ae81a920b22034444903909de05dc3919317047639cc8f382031d6d13be002855706ba0e5c1d181a920b22034444870f10ea153c11084ef1d87455c8e680b1258d22268dd807f8e6e3b0c038806f262e222403f4ec38e6e3aea75bce470b191c8e32d85e31d8609e22dad2fb1bc913be81c8de110ea0fb493192710bc64c5c73943ed89ea0e8490385b4874713bc1f683a3012e023c767819311b513be277908d074513be0028709000a13bc1f6463f808600fc264406980d201b47f244ef9d6e0e5c1ae847b07ce13ba1f6c3a3211a0e8c39183ed0c7e127c10680c922ae3d860c683a10b150fb61f6880d11b50fb606880c922ae06342c58fe507da1cda391c3a3211a1c8a651c4f309ea0fbc35488a28e472f24391863f041a328c06a463f801a074411e863f04651c8e002872304193c9600681d120da08f42e482329e1347ac03f4b0d82ee025c5864ec3868a092c18386a900493a661cb835d242605d40b585e5039e07442ca8e91069649c47458ec48bcb08f411985e51c51336e2f581cf24c523ce0e78fe88e6f385c7924723a64a41b42be87230b8a3962391c39706ba497411e8f651d320354133801d24a50e8e002839706ba336c38783a30c5a496439b80c922ae1c8c4798b0d811e3c22479c557000a18b492c87370192455c3879039031a21d47618641029a1aa48a647238c5a496406491570e46023c0c58ecf1d46414c7fd82b11d851c8e92c80c922ae06343919255039e3d948068b0d1c2e4c6427b4737841a09dc23580a11f310e8e0028cdb074623cc75b87370cb609c411e48f3874623cc75bd24b194702b423c48f3800a0e8c66d839719464c94751818d11e6403475b4ca3800a1c3c1ae855702d64c9443a8f611d323a449388ca29ec33fd447943a3800a336c1cb835d041a06240c58f61236e0fbc8cf822b04ee163435483a2a33f3fec18182af11453d861068097011e20347518ffb236e0fbc8d888a30cb60e8c8ae82351ec2481c134472381a23b3c751823304ce1c8a0bdc17b233d46c613b8279039e074c1a28e9124c604ca836ce2900fd3c9690b807e99b711ec1f38ef519b53c260c5919f1d9d387e7928ece99b7336c002839706ba11e4220924b237613be7a983f107de385c2778479088214c440585ef109608d4989826905620062277c3f107de387c13b827909de07441a292451d21387e406827704f2073c0e881d31d22498c8364cdb9c3e336c909910304263e8c1194e1f841a11ec23c83ef1e1201fc70f8e1680ff08ec03f82328e6f0d740bb818d008a1cdc74e801d039e05327d2c2770c663c1e48a8e589bfb129c74892709947153c06a8e991e0d011e6fe804704e92d4e63c8c9f04363412257d06b17e612bc2588b531f4a46c45b4821d19452fce5b18cd1043a327a5a9cb5317f608745f9533199a2341410f8c9ea65f149c79050f387de43ca996c52f24c5416e021905aa65749d486153299e06328298bc07100ce08ea989c1d104693d3e7a78024a60f06a40024f4d8ae23d32973c0410e8e028c0ba91b68b070de4123835d1bfa20348bc928b0c6e0d2c2c1926b25260acc095822b02d60632391c1930e454b8e2fe8478a58f49c429952b98b060acc1cb91709d47385c75184f6a51709e42d68272a4e349c41a55263894a49c48b880249ff717a47fd520b8c2e349437b520386ae26fa824c41d08222db2418c17110610b9e36382e70d9d23c62a588f09fff10b402184329f0b149c7ff4181830205ec7674ec391462a6e1f78f1a92430524901491d86d60db447b48178496468a002c5570366001440b8ec31535205e40b85570366001499381b301ba2474389490d86c24122441c5cb0b8a10ca40bc8170aae3e140d948178aae06cc8be855703664ac42ab81b302e2220c0028921123e317c79891b3119e205c959890d1ad13b0e76181b29107155c44181b2a24b0d8400d92cf11ea1bdc19f86a51146076c56d4883800a4c9c4414ec3a046127c0a481711d86386c77f8c0b1fc9220e2ab81b3110624742ab9154a19749d48654f85a64e001270cc5c709ed2b0628389dc95470c544d848838aae06cc44180051537) (q (ReplayFast.packedGroup 6 0xa9c1258fea9ae714f41b7834f06361a0c1c88b1f0f321e7c3e68fbd199d02062ac901701011b3e8f590790be1112e36784d90d9102061c081a71376252c4f289df13160db42aa808113b2126c6b9844b029e25840ce8dc3253902060d3894b0aaa0db4439838120e2152c4ce834f06360e443d391a90f3605640a98725010225842ed86ff054b0d9435087fd05490206053821501362d6c0148ef3010135ce0d3894b0aaa126c27e844b12c24a7418f85db0f361c9436788478d9a1a0c3508f8b1339112e29e80b5034e4814869899d069e0c6c3418391163e4114225879e8ab3069c2ac81a71e1e394474c86a11376252c97b897712c2211c80090710f3235cc4ce4f0f93764bdc4bb8f0f1315211e4dd894b13ca277c4bb89d912c20dbc27e8351063e211a2acc55901be42ea2acc9bb1296277c4bb836f0aaa156285dc0b5034e26ec4a592f713ca25dc800879d0e4e47b44e3809d024142de24d9260a00b126c8028fcc9f7b063c2aa84fd09363ef2857cfe108f1215685e87970f270db442a4665a1923904332444b88961e4a842c36d061a0a8497f81f4a06f150481b4f9181de3e4283cc3650c62168c379506d9ad6364c2098b7ea0b3332c667844f173d40ee33f831d19b140e60768018a06f0db498d502b8e56447a80cc53b22b140261a7883d0d96194c15c45818d1a2162107c6a70fea16041074ffb849a00627fcc35125053fd697889ae915722ac4b34fcb86ca3f2a7e8c27520761bca7e5c2a722e23dda7ded0090f253ea61bd887a9eef0a9c1c08f769f4b0d841c082a7032245c40ed8e569eef3c7c16386ad040638ea30fc6310c3e216274bc24d1d2d10de21b8f5e9eb30d1419d82d89e9f26444be926b12a90ade15b8b009167180c4594f258a6e22c2475c351069e23aa784c4871c0d3c1e8cc80249d2f0df474b4efb890a158a779c7150e5d3b6e07580e981de0062061c0c301d13b1e4b587f313613b0e1a9894e9d6f40044b44e9d86a224e274cc0f520f13a163938fec8f2b12148c747778c1e12143ca877720551e5629c87c10f2a40da714c60f1f9538461f38e109c3f11fc24389269c2336f48604cfd8922499493d42ed8a720bb25e8c0c1127120e667e883917a1052e349814b23f507760de8edf04f209dc1258e9103ba00920c3c49f07ce061a6fec9d3091627026f2c4392655336e01c8efa8abb15442ae4c258e02482a164c2cd0591137e0c884de97a70d8480c4b51884e42ea586c4fb26290dde1bb908494571c0476d422b845648d250dc34f240521fe36a887e93e700148a44931884e3d62116c3a704591c461be87108b37166c85b480d820e20323d7c23123091e061b5878085030c34140455d8a6e15723d3c36f22bd1cde20987a6840b0d8410246ef86a22e9a373c53b0dcd13be380861709dd1b9e1a988b089df0d8c27782c70a4e1bb431185811a4a443a2fcc35313a917961a788b089f343740cf44ef86c60b1c37744438a722612218c0df08f6385c41c8cfc84e70db413943ed8c1649fa025ce0500950bb670387f30c22146c7de42738c2249fa11ad0df137d083e1b1868f0dd907d61a88e8483a30d4c1764181886e11e2095c4431eed01ae712920314c500160358a25000903560c28b9a800b001403585f9000a01ac107824706ba43547288ff9008e4a4c352860300a61d64159812b1d160594139822b0319034602989f3225d01be70b806f09e501062e384f0807f010401f40738d66369a01fc03f25f62d42035c00521b60014730806b111600141cb806b00e610c40c491bc80e7001403580730bee22fc650873b0bca4b9a03fc04307b101c6612821f17ed01be70b81f480d700141ae90e100de02f4035406fa37601fc0378067000a0d741cb8189035237847398ea9225e37941f6406f80fe00141ae83970e6e3c940378071160641b43d785c909de3d940d18dfd09f101be1cb806e80ff01ac99191bb00fe01ac70b869e80ff01ac03f8b0d046608ec0e981d11bea0604184407f800a01ac1ae839700fe03440e98f0681a308d406a835d1f4a17bc06886331fa228aa03fc07f01ab0fbc34f407f847608cc0e98df5039e074499684f509e201dc70f406f9e1208ea035d1bb260e00141ae806b1bc201bc0388e1123ce3aa406a8e290b2a37942be82b3072e09a2037c06f000a01ac983893100ce3aa46f2835d23ce202c75d8105016200141ae80d50b2a479c6f083ef0dce4ae431b406f8466073c037807e8dcf479c2ca8edf0dce43a2037d30700d60f9c75d806f252e2e6c92a407fa60e01fc035ca1b17a601ac0c48ea297a7286c0508bd299473814763827497a711ec002839714360fbc0c4809706ba4c0c5e982310bde202c74e4bd3846a45740e9932d1a4a13d250dc0051d32286a521cbd3021a2d8a2ddc21f0b7528ae0c4818b011e28aa517c175074128ae8298ece94371cdc23d464588a6359a19ac5e9004903567398ea904e501ce0028335000a01cc06a85f99d420de41ae92932046091c2c191bb160d160e12385f90c8a07fc7a7883a81ab01cc512800500e6286c406835d0eb21c14384820f1ff2394407d9207002203542c14a1b800a3a840394047848e0d74023480d80a620344f9c603215d27be3418a1a91173c0c8da8177222522262d0923a90eb3284781843287470d140998e9080e7) (ReplayFast.packedGroup 6 0x1894371855f0fde1cac94e8389000a007c2a886250abe1fbc3958191072622fc18a83871f96231a371c3890a02007a193c38906da0c9c1338551003e0da40b883871e62082c8d99231118e22fc0f6c1ed193d10de0c8881f16590c9e1c485010a0e007c47888ce84cf189428983511181008e59b8ded13e61544002836d032248a41338dbf05a20e1c280916f0a261fbc2108329064e1cac8bb929d062a1b8c7e589a9093610dc01146e386fe255a011c387039e157415480231c221b8c06e4e11a29643ac16d4dbf93e641c4348842122ee0c7c18a91a1039e255a133c3630322153431a8de902fa10e4591921d0d120e1c299802307560d2c09f82671fd12cde6f68b3706da36fc99384211c22141c2b187e30fde1dec39589fd25b60e4c192831512d60a9c8ba4e11939a25cc22c89da9b7f0e2483888f1003e140499384210ac645dc3f783150e5627f44b54b379bda0e2421c8e3b1b7e2cdc29b89db12e612444fe879f0f823f4c976801f23c6245a59bcded1c7636fc2a683631c2239a497692f10fde0c5439589fd12d605bc79891f3166e3eb47ad8b3321c63c82734c3890a0239a2708c9db0a0e25e41c3836d071206441a8824113fa144c3cb879f0a3a147c2a887c10f1e007c2b1829f073e12341a58e11139139a600f8e5b817a245a71dc3630036396a6dfc1910d2236fa6f6c3890aae4c9c8aa4dc38f822c326dfc14923a93476712888d0a2515760e7836105aa3c7c09a86770ab9301e067862d2222223a15fcc0705760afc63e906f1a3911c61508371160211c212cc2a106aa1e6412c878324d92c962a48b2484b31b443cb87990f1e208c12c4d739f5e3282691d2331daa49d23c5c3570da21e2a5bfc1692419185e5b7861696e30044006818296df2dbc824906c96df102c20b841916e121865bf8409080a2dd230bcb6f16f90a967818a1308f5020615280810c56185c4304cf386823c9a430c1ad10c11c763158ebd01361c74585486190c226ea040c2a50c0a0202494c09b248502060d680808c2f033c9104605819e2c8a152c60506c60a945a281ad137606b430b46058c0a25da43ed09f01b6162c8c546ed81d6421a347c33912510ab615681411fe518160d6899d034e1bb434782a51376439430246ed854a46544c5468fa59a0a921c5c0cd07150a960d689bb054a25da33dc3cb08d1081e2a682a7040e3c349128b330e21081e1c2868f040d18be281904c8c3b140c43e42a5854a1bb21c5c46b08da0f2c21e8018854b0e240408ce70549004e1c5862f00250e2e2a68f0d0d1e004a152c3890102469c33d82a485a70d8c2a684391dea3e0c07680f1019a006479084691b66013430e804f1a4a1bdc37f86e105a50a961b7898b135a09048a2838b0f2e394c152467ba37619ea103ccf31c7645ec10382c699e745ec3fa4ce781ea3bd2612c3a903392e7e5998f209717394c85a467b871219ec0404b37870215340a4813f13e23e2c2e686a716660eac04f843b1b7d2cce30e862f0fe919ee1b792091dea1e5c6e0867a923318bc48c4b13848227f47609226948b120498540c38186115a38ecf6504961a247e245c18f061c7411f85c090c3020451586168f230cfc37cc3450531185e04091950c2d1bb60d3894a8c2f02044c58977259a435c30b465d8e021bdc7a98f2908f6172c3c846238e02309432e86230dd9185e38081a70c2e267473884ef129626b44ec8b4f13bd185e0d38605929609041a88701135a091418689df03ea1e5c15280df0dfa1bdc47a847926023ca419b860489df1c0447a84ee841f185c38086f90d5a083a040c08113a1080e078801883bb08041018365039e0a9c78f82d50d1204fc0ee484786ca091c6f68385229e2c4a3c0c2a706ca1ab43fa82c710c116062a586f30b021cc612591068d9f2a9c8314675811a00622e0c3651fa116d61c08fcb1b862cca2bbc8e308f1115e24084568ab31c5c522444b827e051400c42a59b8215da08dc247070a0d9487e811b01de4b746f68e471dbe081c73440819376069c040894b13ca279c1b790d92235020604089ba8503073c2da4249849240820acd1930031020604091bb135a0c5466e89ad02b2405c4c5836505021aac37f8341054a112c4ce42a587de3cb40838559042a026c15a857113b22e2c840868319ce33cc6918b69075e1702140c159050226741b482a5202e262c4d686ff0897112c1a0833f1fd50a96352836520ee0772140d017131626b418a83930f2e37040d3894b21ca0a9435b8ed1029e067428e8280854b405c4d689d90d060a942acc9ad1316112e8da91e4854b3d440e0809b0f021a8437f833f166e470433a415993ca4bdc4bb81a7129640043ce872723da271c1f3809d220610cc2d291e31b7a349477c4081810205644dd81a705490bc638b873121490a964a589df135a09144ce8e71169e27620acd1b9010326ec04081a71296277c4d68555062a056c35182f106461e9a040c559010226ec0ac8381034e252c4f289df12c20dbc2aa929d063e176c3cb879b1b821c940ce844b029e0a944ec84fd108d0a962aa819d08960e042a586cf054a1ad46aa4159834e085404d8dc306ca405c4a589e510e6277c4c58555133a0d3c18d8d730f4e46a45ad8b9f13b205640a980df01ca152c66793030902160438c86f3005a09c46384dc39eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e1b6894f0a763ff493f91231272180c31ad233128d12e6011837f064e115c4a688f1212212e4798855d927e251418a84851dd912e6302894d11e20b4c848855d1e6212e22aec79f0f82158c2428944897327f44fa839288af008c4a043b3876600ac25c437f805a25f2197c09b20190b5e0a2818c84c30f0400c420f8a7649ec2458fd8805b0b5c0d68023005a0b5c49d832f04c245441ad814913e614ec8b787e31b82406c3f387250fca208c280898d12fe461c7ad8677039e3a044a986030bb6083a130c9f3000a14ec8b787e50f9a14042a9835b0daa261c1bf8261216e0c84153813504ca49dc42b432f85ae436c011802d1276154c4b3898d23a2230a16bc023005a0b5c49d855313020dbc1a9884d10da37042b2814f065e261c19388ad02922d0a197c02d06a6154c1b7884d1b8215940a7853b0daa157c37387e5062a0c7c41192a9203219dc301837f12fe254c0a491a1054e0e04805890d03ae0c1c19d88ab0fea468c4c242d7931a008c0168e4d1276154c29d82d70a02142c283832f06c226041b7835322da06740cf8935029e037c22b8149069a15747ad8b43031a0764544808d1d9d15764c28989093e05244908eff14f219dc4704457951e484c545432f8aa614ec4c0836f06a63ff449a8a5f14b229744908a5a85af14ec4928980805b00b48f4898e841f0a9c88b86a10d8e19dc16b873103b61fd2016c02d00460cbc49d898f041e1e34130c26113110cbe01684ef131d00b6016832f0a022622197c023005a24ec4c7898d064e154c4c0845708864bd4197898902b6110c2af87ef0e564a744c2897f12a6121415390710aba261a22bc32f131218d4067919d114a261c4a992f316190cbe4c4832f131241c44508b37130d0cbe45087971b82406c4bf432780463932130c987169e25fa08bc45b200100b6011893b131e23c447488f11e620c9c0168553151a157c3f7872b0fc637044c0907b0aca4a7445080df029e254c04d900d1eca484c070ce7d202102de1d7841f013f0f6c8f686030e62209478e86ab013d00b62a98a8d0abe1fbc3958005016e0dcc850826500ba05440168a8724122982016c7ef0e564b2c3f487270e7e1f943de8771113a2a0c47c8a571502189c06080e10c1e115c13081171fda00b438c4327864e3cc4478832e91d3141c4c3432f8aa6142c2838a8314f62a2c18a832e864f26341698f3111e2154c002832711f223dc474891d11fa0c541a88f24864f001424885630fde1cac4c09001064d02de05b8a7691e70d4429b8ba6914340044b340b7a0022952011c0b7004606a44c0437f90da261a141c57d246d07b60d48992816f06a405b8023132505fe4d0896923a2267a05bc1a7035202da0aec6031d0102de05b8023264e0a0c0a4837f236605fc00f85570a0205740f685ff9ce205241b088f286ff0d845cf41ed934607b44ac4283919205fc00f8551070e06442ab89bd136e124481787e30fce1f4439291550bfe037c45082831f960dfa141c7d10a020e1c8d989a30d460a0c5908959029e073c5e98e11041619dc04b905f1b9117fe57b814f231a2c82141c6a3050502de0d480230aae4c9c05b85ff20e21a2638991b88bff05fc00f8557119226f4248850102ba487430189bd1fa61fa43938b2d0cb2484486885d90c763f0c4d9415d8e26343a05bc023264e05fc47392bd003e15441c38191119226f44b6885d136e3c342488363205e1f943e680b7134647cc7a080df218241fc2ff80c10d1226d205bc551092240bc3f387250fc61f443bd824106e21a8c812814f02ba055457b80df0e8641fc1418289005202dc38c82e30c5d3c364738551119226f44b689b7137e124427d92e88f1b1c04738417f8aae06a4993817f11e245520bfc00503524c9c0bf91b3073e0da406f88c9137a25b44db89a30922090428385630fc620dc3bd9231201e2562179c6a3062e0bcc3c686cc95b7075c56d4ef386b233f47e689da9dbf25ac67e89ae806b140401a42838f0e1dec18b8f790506403a734d2b318bd1a2621c81910a9a14cc24c8363247219dc344881d096e0eac0d283ad00223ad46ff4ded91aa235c93d88c09b8710e48618ef51e363f8432f4023834e008a6dfc315152928664cd84fb1331223e067862d1432223a679c5010a16287c7e189c4973f3e947ad4b379b861e7a531c35123e91b8e865802485170b8c1454023804625f401188c3004637b437189f30a0206441c39327131a4bc418f831512a63f2c4bf46e38dc6259a193c8f11e6229741938a548dc70e249938363131a124422c89850a9a1b8c00f9177063e0c544a9897f054e47cc7d691931d6a2e7a371c8f11e62261c4bf83278a0e4942011c32700462312193c32700460db4371836513e615442808a63132e14e4243916f0a2645dc3f187e9064a0c7c18a877b0e7e25544c8816f23e6037c144811303d602d4596883319e61ab43fe9107004a074c13d4a6381122c8c303899f070e02d4064849110be45cc83f46e3871225a44fe879f0f82298c4cc8b37003e14043714b37822a0e7a531c5070dc74bb4914899e864f008c4628023064e27cc2a8836d0a024b5c4d0432780460e2453192db0f3e1f041938563091a121c4d08995132e14ec05e916f13fd0c9e1c485010a16007c0b891bd1329008e0118ded064e0e24002801f0aa2) (ReplayFast.packedGroup 6 0xa9c3ed8e3301fa112c8fc8f5b1ca2165487640fd832a3a5a07bc1a701ee06a42ab8103230103de07e89ed05ae03dc0a58b2d15ee06141b190d12422204c1c181f103fe0b1a1c1c16d02ce0e0c0c8885f0afe09345a6481386c60e0c8f581bf1031052e4098af681fb39444f682d701ee2bdc0c280fd1db240543b28f5881fb03dc57b818505ae39444f6921107060a641a2833b25f6418493b814b0b96209207bc0f701fa112c95d49ed854e05bc3ed8af7257603dc225483192ae0c544ac42d782e20b5c41848259bb620944f6459b8b36384c66d483186d220c24d5c0990319262629b8b0d09363c624becec7134d1be61c2914f06c2033c37c912f0eb11be606780b30b121be400c495f86c62d124a9c14f25dd031e74287e881670934075843d018e02ca37cc0ef0df124964f1901b1361248e26889228d571aac72c49198ae215cc48c492186b60e1489c8e931a4a396247ccd9d18c6135c6c348f78806362247aca4319ed22b676f89b0914b3fec14c44db98be136c6bf4721868a2b6c7ab414b8e42052c80f48198706064474982c705b1204e6008b2c8287050c00c41ff83fe3722408c35b243d162612383610b111b362ab8b3c864714ec2ed85010aa21a8c18b86cd1022204c40c877b0f0e208c3e08f791fbe156c32783230db919ee2a4843901e203b4066867b00311b8e35686a70dc522763828e708e5b033c736409f813e13bc8f481ad13fd13be04f90db06fe13bc29c872d21f2154c04f91e9035a001444e87e51d9a235244ec8231bd91cb604f84ef06fe008c0d6800523d222f449c9055129d13be27790db013d19d646b8675119d13be04f81ad09dd1c764b889d521fe2732277c4ef013e1c741bf91e914822334210872c8e3b027c277800506fe47a4261888d0ad61c74467832713b51c762a986750a0e282a33ad0ff118115ae46b832713d113be04f802309dd13e6049867489df06b486d894509de02f4261891689df47a4002894f127212e64a68cfd1179115e25c894c813f115c00f809f06fe008c277856b129213e41b6801b259e19841c0860313c6291c4d544f98a7213e438e8e010aa6257c50f831f21cd13e64ba855306da14e41a8851309f2287a2b5c457137113e600d8e7089df115c2b589ce84e709cc4a7445788ae22741bf809f00462294277858d09f122ae48780e113b913e672685391c4a2e9c28584f901c225bc81b890e89f30dd42a98917115613e2452c457113a15ac04f84ef115a449445685f906fe0dd42a988f51b82067c2b280df029e052424f8ed10d4a229247ac79713fa213453748ad8b1a154c1bf8375115a22ac0cf80df179223ea452cf2910961a4c265489d8ad622744788acd08ae027c1bf89b521f2232445280e111d3142c4d948a5a1f2232407089b308fe006c6ce489d8ad6115c04f889d152226d42c680b70aa6157c3f2882321bd227627789be88af008c1bf809f0ad6115c44e88a511d2449413948e98ad6008c4a248a5913a13bc95588a50b1b006c37b88f50cc21a942c648a5914a09ce1398938914b0db48918a14913b13bc4a7486f86da1c622b5c56b10de027c1bf88e91c7622744f188f7114a4b3a47bc5b5124a0dd42a988ab1ccd23a62b589b8913b4b3c00d93011e361bdc1c08ed521e115ae437809f06fe15ac71d8369098622741ba8553115a22ac0cf80df2646245a456c3750aa63472455ce2506ea154c6e0879713fa21342838a708ad70dfc437809f06ea13bc00d8ef5017a037c98088db0ad62b0c85048a586820cdc7eb89f290df027c011886f1291228629d894e913b27cc130888e90df006c37b88f50d4a15e433047199d3a144a363c537128d16d629d89e2897324e493d894e864f124439640b78a0e26da04fc09f13c20dfc25c809f13720dd42a980b7064e2b8c1c887990f3e208c3e08ecd143e278c4e7850b0a7645aa193d2d313c502de1bf84b9013e26e42a980b7143e33cc83889cf10de26aa05bc9b906ea154c05b89d7064e3e3c4528ef512ea037c89589fc864f157c3f790710e564b2c4d540b78aa614dc9828ba70fde0d443958975253a0e4c4af83150b6a26aa04fc37f09720c9c04f80b70d8e1c642a989e906a621b442bc50b13b603844e4471986ea154c4f486e7062a3cc44d746c78d8e0dd438c85070a16215c070890f07da270242bc9cd07da277238cc0bd108a245a363c55325a61b1c520855f0fde1cac8dd8aa307251b1e363884511191b1e729907a816f26f416980b684c30f9c04e9323085e03c4076826085a7141c28589b71366038624f83e7013a10bc5e483c501da48b205bc37f0aae1c4c1ba89bf0a760994850814f01be484c84989b2813f12e41bf8327013e02dc070850711e2276a070c3750aa60b4c47882d120f609942af80df029e1fbc909872b13fa25e494e8963039e026c80680e10479107e29b89da816f0dfc16980b711e2245c28388f105a20dd44e6848521ba2bf205bc8f105a20dd42a9907b174e09942af80df06a2053c3f487ef0f761c9c3958393242623c418a8f3113523cc44d289a712d6176424580b6813f26f425c832705a60dfc47888e706ea154c4da89b7090a3b342838afd0c121fa406f814f0f761c9c90989b30bb247b41d7860f083e027c4b644b980462524011837f064e12e44a0894d06da1b1c4a283ed129d)) (q (ReplayFast.packedGroup 6 0x1fcc93d86db15950aa68b78ad681fb1f8c3f280fd1b82208c154927b156a406c56a42a995ae056c55b420794ce0aac53440e982921a4473b82df1eb20cfc15482990dda03a20acd16d12f5052e06181ad002623c436640fd8aa61f8c6e08565033a0dcc4d140c381ee155c0d981f102b2052c14e80130292155c103871306b6030c4ff83831eb603f415391210fb61b721c1d16f0a7626c4155c5010705081e07b85570a21030e06182ab0c79056607b8557167e1f8c6e0814b0aa603dc2ab81591f5206ca0acc1590fc637043f2814b053a004c07b85570846406c4ff81b30986081a211c823083f26c493d89ae840f1f9441187e31b820a74009863d018627fc80d897c82b31f8c6e0814b053a154c0ac8fa903fd0566103829d0296004c0ff87e31b820aac0ac89fe8557052424f80c31c36180c0298adc840f1f8c6e0814b0aa625b47d4829d12da204431e87e31b82052c00980c32252056680d896a818705241ad86ab018605648d082d91e7a075c15588dc82b31a4c3458f0681871c843458f58802703dc00989390186004c16340c38aa6004c4b993050fde1cac3f187d102b2108c4b6929d12a2030c4ba8383083e25aa061cf31259625aa009d1bf01ee030c3638159128e081c4a0909101ee2534009894922de15443f187ef0e321f44395836b253a24fc20f893680273cc4009855c840f108c0ac40c3818646540ac40c38aa60564061836f0e22276c904879f0f823b344e68013040e33cc4eb838313511c4629b85070ddd030e0ac8423136e056407b85570186041c21181b28187056428385370aa6157c3f187e90fa21c9c38881ad137a030c4dc8b4f1346081c20f89b50f2a2562061c1ad10ba154c29b855f0fca1ef413f8f310026268c4da83732142099406f814f02a2030c90989b28187183c06147119192108e382881082b303dc0ac8711127105660ac80f70e86108c45e47438e860564446881910be06b41ac85531136229643689b691370d645d3485f8aa6056433a481991ae06b437789be8e8703dc84887118aa6056421186748dbb075400c41f186b607c2211c1ad03fd0566083842302b1144640881b288470e1496781070a0227fc48b8511194a394469280bd0c7a46621bcc9db23a227720acc14b03fe108c36e8553111a157c3f288230fc63704408837906b61c247d48ef3115a24941b9836902b11b7644684230aa6157c3f288230fc637040a581ff06f20d6c4bd89730cfa1b5c7e6860306420994850814f01be46640e3896b203639444ff8d2524b63f2484381d7068a112c16a4159a142037c92d8fc9210e0d140ac442383fe03dc49c894f239e12e220fc2a70e22254c72f42c78a0e25ca0a5c14b053b03dc9118e4c8413158c2af8491083d052e14e820902961b744ff8369058e142c2118926858f052c288814910be0a7436e89ff119244b433b80f7058e22f42a983690c4a43ec41587c10ac2130c2119241123d1b762808208858f144414e820910be052c476835b0a02142c72489ff084623ba14ec511029208240a5829d0dba154c163835b1c9244b433b850113fe1d0c211890e8e8714ec78490fb10561f042b0848d0986108c4e046dd8a2208240a580f71c9a0d6c72485010a1627fc2118942853b14440a48209029601ec36e82c706b60de414e8e491fe20d141a3850113fe127c46d842301b201a48a980190c7e14a47c380df0a161f4c2a98a6b090e1d0a3e9c53b12f51b76288820910be052c07b89f706b614042858e4913fe108c4fc45118296082428883690846245a288c50113fd108e04c8e2107ce20ec8a9869f01b10a761ad88a50295082610480f7053a22f446b81490c4a154c2af87e510461eec460429d84120a742a98674853b03dc45e82098412052442f814b01ee0a741ad8ff1054e108c36e896513620c5c40c851114821f4c26189fe903326c41b985530abe42843f180df0f0e39443508f6a8dbb154c0a4853b0abe1f9441186dd0f77206487d46dd8a7605241ad8ff1054e0d141bc896b06e6472c850442381ee253c07b814b0412217c14e835b0846471425c442381ee24e214ec14900f623fc4a08553137e157c3f287e910461eec4b683591e1243ec36e89b512b219dc3018fa1214e26cc90c85dd091a108a104c89b0aa6217c0a5888d0abe1f8c6e08209137e0a7479889650aa622342af87e70e4a26c4920831713d2176c8198e50853b24941ad89f48413226c2a9888d0abe1f9441187e31b82217c0a589ed0412406c4ff820906b6486c1a282e1111a0dcc85080df06f21aac8e3829c84130d6c2a9888d0abe1f9441189fb21f619dc50a82092581285633e89a893f725ac4fac2a704123fc24f6c96d21f6248633e89b6913703dc4a7885f01ee226c4a048a5854e486a44dc93919fa49044a6485f87120b1a412cb9b1381206633b912c90272f4496189fa85db121c17644e1a0361d543ea84e08aff3fd4463438386e6056c3e9851104c90b5e0ad87a68423134410885c908650b1e2ab80f70365082615387db01fa112a0a5c0f70aae052c91181b28297052c2ab80f71c660e140ff82c7027e05140c28e5111363f244528297068a082426891b721a21d9488642c783fe052c2ab80f71c660e140c68e511c560a541a2834923f241844908b7083ff46fc36641f18e12487a0a5c55701ee) (ReplayFast.packedGroup 6 0x128c8c1838702de05b477a83a901f21b942c591d487534844903913c8707004c475891d1cc90d8e2a48533087a2c921adca410aa24bac4ea42f386221a8c31742e9988633dc26b8cea85bb31846cd84d71b0907b60f682dd05e607b40d382e9119e25cc01182df130e27f43cc882301ba415c4ee870113b611649768e5b13990bce0f682dd22fa0ba60f681a7002644c44678999143e2ebc18d89dd25e248a44ed41ed83da069c0d4838700260ba44c980b70d060bcc4df8d4d0dfe46ec41386a113461c9430d42f3816e23244b6839f01be48a44de849120fe03044da854d087210dc78d42ed8d5e419a174c1a7070e0bb401182e905be0d6c17982c724524bb44bc435b8dfe1a8418d83930f321e6c41187251a9a2b047f142f385da008c0d381ed05d20b7c91491bb06360e4c3cc8507116a4bb42bf851d0a3e2634150836b16010ba60118013165a0f34350831b0a0e0ba2176d17d03d90b7e18d927c83db0b7c0f681a912d90a76956897a83db06a40f6802306aa0b7c14e81a7003e260427d8b0d04821f943f487e70ee2208c39f87251a9a26fc34182071312268c1d6816f15ee037c91489bd0922098c08989b5016a153471141ed85be069c0d4801303da007c58687e70e4a081c89a89a2840f1a0c10342df834e0e2400f8b0d0fde1cac16f92c900450b7e0d38389003e2c343f7872b2592069c1c4801f161a1fbc395801312d248241b5913513210a760d3829d0352232214ec1a711a22c343f7872b053a069c4688b0d0fde1cac27d8013118a4a9c7c988bf118e07ec0b78309079a1a8418d82e885bb06a44db429d918227f4461426793d2124446b420786222f5a0f8c15b05e5036e5b8909f0f56036a0f2c67b01ef064c2518800818f183c24280c70ab5004e13382b50026008c0f280f71142027c016916f0fde1cac4fe8941056a004c04f802303ca03dc450916f0fca208c86d845683cb07c429c81e5243a180c07b82b50026027c01189451f86257c4a1894d091617647e98e950cb107c615a8013013e140413382b501ee004c04f8551004600b42af87ef0e56081c0f84267856a03dc0098023127103de15a8013013e140416e853b01ee0a7415a8013005a0dd40f28149013e154426988ff0fa629040618e2513fa2ffc13387971b8215940cf814f01be10e45a188811b8e11da16ec2b50026027c2a8855f0fde1cac3f28823005a0dd485080df01ee0a7416e89fd046a3bd44da42dd92f638d44b640f7856a004c04f8501056a0a74009809f005a03dc0d6853b0c4a44fc6e087e30ac61244154ce610e1227a207bc1ad056a004c04f85510abe1f94411802d14160d6c0f2829d01ee461c33b88c121f6235a14ec2b50026027c154850105390aa615a81e5040e487430190710d220d8c009802d06ea063c0a4809f09a6145407e82a9048227f41a88b130f2e1e3c0e091c285530aac4b5429d856a07941039071002600b41ba809f0aa2157c13287ef02b61cac14e89fd13450a760f2907112d5081e44e81e5856a004c011809f0aa207941038253928e24e487f894e840f079415a8013013e134c4468a1f040e0ad4009802d06ea079404f85512142157c06f87e50fde208c395855104a627f411a8ef50e39094e4bd8973161225b2103c1ad056a07944468013013e140415a8013005a079404f8551141619d20f2c2b50026027c2a884d3004600b40f2826b23d21b1c437894083ff1fbc39581f193fa25020f2c2b50026027c2a8802d06ea47a40f2853711ce0b444b98919055627f44d487971b82067c0ce80df029e4c0c1c087f51f15079615a8013013e134c50f91e9005a0dd42a882652142157c0a7815b01be1f8c3f787d10e5607944fe89a3136e126c1c08f8b0d423d7426e41e5856a004c04f84d3143e15442af87e30fa200b41ba90a101be09940ad814f23d2063c4b5897312da126c1c08f8b174e1a8419484dd1ebe0f6c23e414b93fa3b0453140f786ea099450580e982b6231a01ac53104a5004e01a801301ee052c1c481e512720d440ff907111e224fc4a4836b062a1404351883d0f1a03a44a685db126d079607b814b0aae2cfa0a5c03501ee052c0d68940829700d407b814b053a27fc2a881e503e225020f2c93902b3253c4a691d11179052e00984c301ee004c01a893911e203be4a788bd128a204c17640c393620aac4f140358026030c0d680350f1a07fa059c09b212d00d600980c3029200d40a5815906de02cc8388e2501de48243cb8dc10aca053c7bf8b430d42081c29d85b503ca38bc4f4831f0c39081e00980b3018605240ac803506de052c83880ef24121e5c6e08565029e2d0c3cc88230dde1eec48740ef8fa625d44a8929d08b645ba059c15906de052c05980ef24121e5c3cc8dc11046249420f853b1ffa406c4f040ef82b2052c07740b3829600d400980c30292152c1b1869101664872077c96b09c225d2059c385099a132c77585ab0a5e2c5416e86ff2422191c31d8df101661fac077917e82b3004c06181ad02b241c40ff41598296030c0d680fd93460aac4dc40358026030c0d681490136052c07480eb006a0dbc07e818d029e0ea42b240fd86de0564893856481d70a9c0fd91210fb648c400c80eb049a2c6201ac8ff0aa6081c07e855f006a06340a782a905be20846e0819d06e645bc55842df86b2))) (q (q (ReplayFast.packedGroup 6 0x27f43cc882308ae153445a806e822f18a4380866080df07944a340518062155c02881b280d70c6c37d405180a201bc03581171dea19742a9814b8026264c4b689b5137e381c5d7847f1372061c4d9412385420c440d0411780622504035c123022e3bd403780510026059c32e806b1ea63ca423c8441046a052c4b48c9912f5052e29c8013206e47dc4d0814b038621f40258964846b259c98e898e82cf004c4cb865d02bf32644ea4123822e3bd40378031128a24ec32e8272822f3bd40288385202a421c14b824f1ea63ca408b809d10fa048208bc385210e11ec03c858b1e523d4c7288f011b8e3d5469283cf0991031e450893d129e19fc5d7871b02bd01be03789bd00a201bc08b80c71dea154c009899312da26044da83550482183c2428ecd15ce1f943f489bf0ee21c9c12f86590386174c4ac809b23da26cc2198b111ea611e41f588e2818f01bc02880c711d2140407089b8818f004c037899312da26f408b855319ce26d429c8ecd0fc61e1c06389591d320a5c72889a303d61a841b982a106220bba08bc11700df0144037812302ce25e41a8823513a614e415891f6846b211411a4167824601bc0b38050857306541b1416f9816132a0b3c553002605bc4b481671d9a3bd44b8416f8aa640043cf87c11d9a3bd40b742b188fe272407082358a0227820f6d1dd1d9905be28089cf01c223ea09dc5011335048e03780510062048c4a6813b02db004c018893d069e037449c894512761214433851d0a3e1544842815f9292423449f413b806214042618948824700c44a6806f00a2339c0188013127a251416f8ecd0aa2252405bc50b01c2250a037cef5024602ec05b806f0a72274a05bc36f031e004c05b85150a72110c4cb8971048227f484281670f321e6c4d385630e4a445c18d86a12011048e77a8051002602ec09185391482265c0b385631bfa3e447a98b110aed01be93c806e824702dc05d40dd8a72251205dc013006204ec49e40b78aa6157c3f7872b24f20372028c051136e02ec02880b7022e154c473855f0fca208c77a89b50cba08d208bc031128102de02889b7016e02ee27d850500a226cc5e489b8816f3bd405b805111ce00c40098941031e154c2af87e50ee2264c4b689bd136a26041aa860f090a1ddc120837504be182457e80bb024607040e1814f1366484c04e89b916fa054c84740b780a202dc02889b700a2239c0188ce71282154c2af87e70e4a004c4c9896d137a26d472886a10d06031c365895906223a644d1405180a2057c77a82d1022e0b1c009927912d1045e77a82d1022e05b44e686ef02de261c81b865d13b905be5328c9902dd06fe18682d68297052c2288b1282df1c04560416d8aa6045c45a816786de477208bcef506de154c08b814f1849045e0098999132e154c08b8e63161a2654909899a82bf014477a82d100de0d3c0af8971250625e20afc2d100de49e408b815f0a0e276a0afc2d10aa615848008ecd0f2e44046fe8dc1254a484a037c013133e265c7fc896880a300c48488ef5006225144a3801300a201bc2b18b0d08fe25245e4894280a30144018909080a33bd40188051027700c44a6894505be3bea091c60f0f9a1ef452283af0a42148c15c84b681bb0dbc009920912d101be49c87e503fe208c49d919520390146009899912d223cc49e404b81360482018c1a9070e059c37f86a1245203740d381ed002603640358367148205b40818023034600c4025908d237a014482b882d0e5601bc2858aad1d0e26ca037c81526120c444d140518aae387c572892a80970e1c37f81a301fe03e42c59229009626ac41b9163055a0ac486886b11d660fa484e404b870e1bfc08181a301fe03e42c592290322012c1568ed7106e4a7c23a80510a5a18fa025d0d107523acc0088aaa8063004c0f681a702ce05b491481030346008c07f80f90b160374256819706b644c4846849f237a01bc0258837024600c4520850b1366373c94089ca806303645dd8c1f18be32f4018806102be04ec3a5404b802607b40d3816702da0e1c37f922906ce040c0d180dd00460d6c89891bd211a03fc07c858b00d606440089207069643042b98eb3009631dc0b7850b134a26cc74487991046415c4e5416f983e0b046cc40518dfe00441d48ed70d5a1a9c94f84751b7a009429683cf099e16c4028416d870e1bfc91491f3073e2bdc86881851d663cf423c41678aae45540b780ff03da03e42c580dd02da069c06c891f0aae004c0b381910a9604548988501174a343c0d189ab106e458c15684a32366132c7cb85330d1a1b848378d0d087e06fc6838c7916a60724684416f81ba069c06c81ed0aae059c011839f23020834898850119a20c6c464416d834e155c0f6816d02de0454105913082db03740d380d90aae07b40b391f3073e4604898855102da14047b1416d8c4a0e0c4644167a2fa39445328103234a44d470480d902da059c8a9801924221c4c818854b078a133426481b907d2376a1adc551148215843f2882306b60b7c11a420b8a0233da06ec1a903da064446d81ed0a920e1c0c880130aae460c26f88011daa128c06e83670dfe455477a83a91e861ab42bc416f8e26340a06ec1ed002603740c885491002128c21c84df070e2cb40b78af70416051c26692731bfe00f495d416f965a03740c885491002) (ReplayFast.packedGroup 6 0x261206ec0c306de154c1a78031019e03742458391174e1e5c6e0819d033e053c06f8c991396212490981e481bb0d3c8fb40c386de154c1a78031202e18140618867090a37f40a5806b139e03844e640c383da261205bc0b70186069c45040c3816e00c40d3860501b902de0168327006202dc0d3893b129e0db41f6927f2156251430186850c6902de0168327069e030c24281a712760db4335814b0f3e25243e080b70ac5030e0188605034e2512016c031005a154c1b780c3133e0d840ee89e906a60c9c04f886d17c20aac4ed8677230e26ba0eec99f006218144e98539058e027c28082ab04ca26bc0a78381030307747c540c3805a154c2ab818101863b343f187e51b82208c96c89a1064e09cc344892481870604016836f0aa600c406189a1132e14ec1a9916d033a067c0a780df202e0dfc433927f25a6122c30189952466484c50c40c3830200b42ab8327013e09cc389826b0a7646e4061426b806246e4061826b09164b52158c0f70cf63bd2135c36f04d645b493f92d32036180c27d89a7246626a2135c9d5139626c4067884902b607941324181805a0dbc2a9803104d614e42428ecd250e1f8c3f287ef1b821f34395819d00ba0c9c1bf80e50726060418a929d1322255404d82f11332141c15891bb13350ac60a982b085e3187c1b285808563214c083849b16c20ac41784181805a154c1358ecd0fde1cac193837f0a72121443383290fc6370494380df0062063c04f901b0302077488b418187264a7441885ff1352126c0c0852484d700c43028997058e027c28082ab134e0a9c838838105a24bd40a7830703bb1ff43988780805b069c4a6893d064e027c01682730aa20db40ee88a1129e0d4c49a90ab10ce144c4a28677091609ac7ee894283bb0c9c04f8551006218144a28ecd0fde1cac94e8393126e0c5419781dd127d0c9e80b8030858f0a5c01842c186ca44147f686830c0616044db4297870a0a5c8a788471db6180c3c880531ba902de05b909085730ae459242b18a7a0eca156c54907150a7629f90b681ef152407b429781961622149c35f25c909ce26984ee84cf03c4827424986fe29d204fc2b5013d00b615a802c818b0314124425f8086109c3d084bd00da0e942d78e3707a907be1b881ee84a70e1443d420b842a12ba0ffc21510e900a60c89256800f00a400341e384fe10c20bfc53f224503be1a2864680a30644899403180a200c407781ff03c624e42a9817f04be25ec00989691182121c14b41e380a203bc4b8417f8a7225c2077c05104e600c4009893912d2154c12f87d312f62ebc82b897510561f042af850b0d0e25ba028c25301de154c0f181ff00a2082c02881ff03c603bc2a9801325a205fc462405180a209cc1de81ff03c61b540188013087221248168b311f4246bc57d81471c59082e46a8f0913a5078e12f81ff11ae078c31e80d913aa38a47ed41e384e6097c0ff826700a21a1c10589fe83431ce4434417f95ce2332028c25303fe03bc2a98051055a014429d86d503fe03bc2a9801305260a740bf4159a18a31da028c05102b247a44e5415980a206840ff80ef0aa6056428591e911ae099c2b187e30fca3704411930d131e3ea420f831119a106860ff80ef0aa6078c0d082ad93924744465429d91aa123414bc561110e1f920f1c05104e6004c0d0899512b627244e5835f0a9617dc0f19050834307fc077855300a209cc018801302b217dc0f0850b052e2e3445f81a112c6157c248835f0a9617643f487270cb2180c38286f0852f070c2ee831d191105660ff80ef0aa6014400991e902fd03be02890db04be07fc1398031129e05640778551098621fa139c273052e25ca139c297055a09cc2a9801312d20a7445a427385620144283827285630ab42a98537052e07fc1588979058e157c3f288231a9a25ec028835f0a6e230438282c085630a5c15842c1864e487c4b342b1802625a2156c03112720a5e02890db00620a5c4a382ad0aa6097c1bc42ad852e07fc467429784a607fc12f82970aa60ab41aa80130c8221b456086831a150ab6009817e852f097c0ff8031129e424425c42738e1e343a12fd1e900a1095e29b85511dba377a129d0db00a1093e1bf88c5127a43e44cb416b82d605dc1594235996e35c477b8c56841f34ac6a584b5182105fe0bf88c483ff06b402841e593ba13ec4f141a192c62594107895a826f1a0c24e81371e6905b6341907280d70dbc2a9806a82cf095c559414b8aa2140486340c7a55a2c32037c0ed01e219ec2c583bd0946386a028c05100623932028c03100de25042a98013132625b41aa80c700a2059c4df886d029626da0b3c7010dfa0cdc1c0862301f9014603780c7136a26f42428031128214e402880df01ea3e744c040c7806201bc4a0855300a2037c07a898106ea067c6e087e3116a26dc33d84c301fa02ee0b482ac80df00c42ab81b3018e01bc0288031127203744a280bb01ea24ec0ff827322de1c044a486fd066e188a05dc03100de01444a680bb01ea05b4848406f80623934063806e822f21344d040c78aa6014406f836f033e37043cb801322b63ada037c0510062004c49c893d00de059c0188013022e031c129406f8062004c49e893900a201bc0b3c51d0a3e15444a480f5127642148dd893e80df00c449c8013127a014416f80f51276)) (q (ReplayFast.packedGroup 6 0x18940a582f122122472063c007030e03f406381378d0200c2063c0fd000e152c06388510061031e0778007030e03f409b89bd01de00c406383110275031e077815d003e189c01880c722122602063c0ef00620d942a580c702770bc44d140c79fa61fa439385d50fce1c9439f87e30f0e140435182f3018e1b2c33b813b0caa1bca09dc2a106e2190c17781b7050e15bc93381a1022504de07788c8800f006c09d818701fa48a42808551000e2c3410488ce800f0b7c0c380fd000e03bc4648491245226f2003c13b030e03f491480fd01de3f4c46480310fd21cfc0c380071bd21534269819108722c8c40e80b50ee9001e07785011fa61f9446487e70e4a1fa439f87cd11ce26dc4de885d136a1a0c0b68207026e44144d191f301be2c1493380b9000d061e00d818181de39320aec005006103f607e80ef003600c40028baf003d03f601880ef0036001400f850101fa0c6c0ae8625111a290497889e91c7a18b4246902d13950576077801b000a007c0ae80fc82e718b46e1415d863649f48b740fd937e03be00d803101fa442407e8031000a03461ae8e5102a64a4c06880ef0eb1054e123835d06f63a8472881012526408c2c18b0715fe2f9c31992fc81fb00c410c80fc827727cc018411b88723b5458b8de481fb06a4018811b01fa0dfc00d8005175e27fa07ec11b006204ec29d801b000a27fc2a8835d21b605cc4a68baf22de140449e87e30fca1f9c3bd87d10f9a208c39280fd128e3f3414e867d064a0c8409a8153127e1a8c5eb90251bc60a2a07ed0db129a0d740a480fd127e0c8c49b81cf23424bec33b815d04e903f60a4801b06ba0dec153918701fa02ec8fc867704424a3474088591d22180c88341738a76057e2808a0a8277046c00d8031117a0dd400d800513fe2ebc462853b06ba0dec8b782ab0a021f9446390a104ca1f3415380df029e0c1c07e9277119e04d414e411b931e006c018800513fe436c154811b092204ea0a9c2a71066450a07ec14906ba0dec7ad80bb01fa07647488019032a0dda07ec2a702e60c1c07e83028277253c2b5930d10d629044468dc1016a21243f1931f1395046e00d88d681fb0a9c16a91f9039e1fd478191d30e6103962e4830881bb3eac77a40c7861e37ba04fc33921ed00b6016826080d71a5c398865f0bce2162016c011016d006e018802d034e06b400d8941202e28ac4c0806b018e264c072809e818f26fc4a0855314362ebc43689b9030e26da035d01713020dd406e89b301ce23a44da90a108fe037c0f1847b125a20e200dc1ad034e00c401680c5202e28ac063815301fa01ac1b092cf206a006c2c6833f07020a9437b86631a42171435880f10cd2112c16c406b805a00c480b80c7013a01ac2f6865f0d2e08ec70b843280d700c40168a2b202e069c0d680c702a601ac1a9836f0aa63264436895513320c7c0c3813b0dcd01ae01681a7035a00c480b8a2b018e054c1b78553023625944d0831f069e01ac0a588b11156278a0a9c0311276253c1b68153127a4b3c81a809f0702154428089eb0dcd054e8ad8dd120ad031e01680311456405c07380c701fa054c0af92cf0036163419783810dee371c581847a82bf0dbc2a98a4102be32644ca846f132e428423f80df03c611ec41c82011dad057e48791d91341054e07e836f14820a940a9801b013e348428092e082a70dbc2a98a4102a6326423792d282a7243c4b289a1063e1792063c031005a28ac0738a41202e069c4a1894508fe031a08dc88d0e5a290207ec37f1932263a06ec53901ba23fa073c62d2466223a072c50100624b3c81a801b0702256433189a30ba607c2063c93b129e0db49408d03003624f2016c1ad0059030e0628202816f129c916402d806200b44de81a71282154c06180e511fe26fc50d8ae7136a02dc4dc8845114902de06780c7016e26dc2af88b324650396061802d034e25042a989bd00620d9480b898106ea18144da8539090a3b3457e87e30fd21f9c06f8dc10e4e1c940ce814f01ca26e41699213136617648f6860301ce0b9c8dd89a281cf19dc34186f30a9626da072c3750aa600c430289b51d9a1f8c6e0819d0fce1c943f487270a72121457e80e701ca217408384d302a6140407e82f1058226dc4ac8257013604e42ac8b6081bb18144da40c3805a069c4a08553137a00c44c98361018626d42428ecd0fc61f946e0882301ba26fc3058e810cee405c04f901b1346461c22489b681bb154c06189b51d9a1f8c6e0899300620a5c1bf827301fa0dd41c0819d029e0602061c9930062033c37c837f013e0dd430288ff016e428413280df029e056c98189a307021b8c7c540b789fe13ec4d98849136d00b601680b7034e25340618c9913d1030e05b81a7129a00b401880c30a7218144e940c386de154c1a7831b029601ac458885713c102de016834f006202dc1b780c30a6a14ec06e888d1482033c1c88797108a48cc6e08db30c42216449240dd805a02dc06185390a2a0dbc2a9818f069e00c406e811b05a2110c1c8831b0f2e1e7417887a723521c9c4d3814f054206fc3c78f8f050a21c4412411b8c0a00c206ec0310a72145429a836f0aa6063c1a7824711220b4408d831b134e456c3d382a1037e1e640a78f8f0b823b4431890948187154c1a780c3064e03740cf8867090a057a0cfc98f15ce) (q (ReplayFast.packedGroup 6 0x31a037c0cf01860a0414a812900de11ac1938633086a466c2f8406f818a033c09f812900de03c4061836101020f048bf9143018a033c09f80f102520f0400c808106c2030c037917f034e44bc07a8295035a0efc16a8b4302d20a1400282810afa0b7c13081ff219e17c4316929f1e4104a606780c306c204a4105804f23c1082e06280cf027e03c4061836122fe006416a80f71f3104a606280cf027e03d40618281052a06b40d38285000a03c41b08439010211ac23486030a4e14d42a482d91426428c00c90f502522fcc105871f20d6102c15b4295818a033c08e813f8242062427c836921ea0d342938ddb1262388a061c0c5028a04fc27c80c30241098614a928f04c10ca65e2825885b3442c14a40eb9f32465a04ec329013a020416b82d904ce436402580eb02b60d6c81b828b06de0eb41b1826b075e4a3c035831f206a09621b1c36f02920d8c16083150ba219dc266436386c24a6c8c340eb86a60d6c0758363113103ae18a831f058203ac12c43638f32208c3f9901705150d6e646820685b3099c1b7832f21b2086488d804a84cf06b4142409d865206b404e8285065e0eb4193836f05160b64673815b13fa1e5c3cc8dc11046099c5c582ac84cf0da4422826704d6033429f8bd908d50b660d68035040e4a443cc88231a9a130c135409d81020b5c1d6836306ce027421a83ad065202040d68713050a0d8c1b3809d085e0dbc222810702fe09ac1ad8c310b420b621adc36f035a05241ad42d996aa308c1fa85c70be20854000c0010e661f2416c4367843202040d68713075a01ac2ec83670bee026c5bd85c70bde168c2d08dbb1b621b0c6ad4367985e062c5c484131b550d8e10c86030c1a3dec145435b806a081c422833f95b209aa197c08105ad0ca60d382aa864f033c316846a864710ac02183d684b7096c3224005800a2802040c00501010c3e0028aa6860f00143e24161800a0582181c00514650bce002920485df001454b42e7800a439216fc00522750b66002849485af00144f342d3800a1432168c005092d0b1e0028a7e858300144d642b7800a2b7a156c00513bd0aae002894a8553001450742a5800a281a14fc005153d0a760028a6c853700145164297800a28fa14ac00514a10a2e0028976850b00144dd4273800a21ca135c00513b1099600288d284c300145254259800a258212bc0050925093e0028a84843300144f24209800a082410c89a2841300144d68dd90356082449f89b106de379c26189a6843306c44d64209800a1c0c4d641f5844a087c63741df9992325c10b8d52823302a408c924a83a300542208eee82bf01b41f9415b800a262a08bce05228e3e62063c005006a26ea035c005138d012e00289d0806b001410c804b035e069c0028081040e00d400290e50636279c4d6867f02bd00d61038035000a0c6c040825513ce252c33f836f235627940ae89610386417201ac005063602040358035000a48144f3894b135a262c36886a302b611c2035c0051402001418d89e70e82276201ac00507022804902825501020d9c00280bb063602041a8825513ce262c368867f03a209040fa89d10d721e5c3cc85490c061e3c3b88783055a0a7c00680351476391414d80b503be2582025c00504320014101804b035e279a025c04b041206bc0d3800512ee252c002855500d6271c04e8c8d252243643cb80cf1b82031c090406b8cfe0c6c08b902b1035012e12780050412080c02581af15d629cc03581a7144101ae002831b069e4adc55f800507020dbc37f806b0d2e1a84570865f0a06174c41e404b841200140d789e512ee069c002894b0aaa4a44646879721b237040678c072166037c025424f800a08660d789de841300140d7899c840f00144ce4203800a06bc04041f1870a20ec84341ed825634920f2c1e5140a19f450441e58cfe27ba039c1e500e61acc6a986bd1b6d079633b86b50d6636a43618d5483c71bd4357903c83bb185c5b781dd20da103c6b841dd883638e20ecc10d179d06fe30b8b6f1a92105469541a18342293c33f8a30834319f43418a34826f001448481371265067e0cf8cd30d8634120cfc6c10d7e33420cec0050d9d059e1a78166830f00146ae418186d6057a0bec2071fde3e4a0b6c555031e1b4429f900482bf0d5c1c690030a2e09620aec38503f63c2c93782950d5a093484c8f56829713f43e7829c82770c5416b4075800a01d209bcd4d125d021e1fa8086822f140c8b040fd89fa0a72077c55517fd014627e8a4c80631dc415b4023a4d6259200dcf4307960142009c8350365001e0ca8104800b001c018801306c2006c00281871a8e008a018c0070062052c01140318036001c01889f301fa03bc86a80df027624f42a8836f134242cc1a98dc1022d03be003837f006227cc07e80ef118a04dc49e40ef800e03bc48188ff02be280a07ec0fd000e1c04428817d232a14d412740fd82ba03f40099109030d057600d8007133e04ec07e800700620574884893c82bb001c01880ef02ba007c13f88c5092245dc155831f1e9d04ee00380ef0276280c07e814ba21200c209dc01b01de065c7264137913e268207ec01b000e008c0c040c781be42ca003c01b000e061c07e81370062031c07e80070a96214409d842101de057471e801e827703f400380ef02ba007c063834f030e) (ReplayFast.packedGroup 6 0x4a544e54113822626cc0d8806a8227044c0a9836b06de2694189894282a705ac0a9898282d701ac08990651392379c0bf89c10986270a0a9c11303a6232c36a8dd700d60db471a817f0f32270c411815312862ffc28791ad191a19dc990899482a7044c1b6817f1386127c0358543032201ac42188011392379c4e04113938a01ac0a989c9022605aa0e9c1af00d5054e0a9816b8356250a0a9d06513061c1c1ba90db13664a546ec89cb02fe270a089c55506de0d4c6f38dc51ca62702068c3d524020f4a062c7a10b5e06ec727843b07a902de12a860d249902361af9140808f011c124821b0e121c1410c82d7011a081c2ed831d19a5023610a923d2076081a023c249035a086c1ae837b0e0a06a408982471d42054c0688e51018a28943528759056605ac0b280472516153c04692c6808f091c1ae8ea102a6394406280fb008e078c9398759099a481c7458d8f016e328a089c21b0e0a0b5c125825f03520bcc10d870904320dec0d6826506ba0aac12c815b0cfe074c3a98113104643643ef41d3a27e46ec894411381c60dd41ab86d10ea61d5c411873f1a9a39e4135860303a602d4089848f205a01aa0e9c27704f2074c11f424b8492081a11fc23f04961fd43b7425f8352086c382837b049206b41ae825f22520b0410392b70555097e160820705ae0c44132867f0556056c0718bcf163a33646f086410cda127c1a58a2f1ce509762a5826a849306b4016421b837e436c0b041bf835a0992044c25d133d01f6103834f0509004e16b821b043201f400981070111004e10d810704320b5c009807d8436086416b825f00fa092438786df020e06fa124c21b04320b5c12f807d06be1c3c1cd83410526041c3158279264a3aa466e807504922f6c07182a906220a92124c2c70622092212fc21924520b5a10dc2d7010209920dfc06f037e0a72105c4d71879080601481b283ff07fc105820104362dda12ec67f0d062ba2127c5db063a1b220f0cd110c9e344a088c54510010306060811114522922088c60d0c16288a060c9d3144e18445294031840e097c1278031050a09640e183550ee61dc40f087850f3209ac060825d0585030612c81c3088a095408380d90182044212fc031050a09640e18355049e1dcc3b887850f320b1412ec32b1c4d0786083803104b2070c222825501b203040f08b96849f041c018828504b2070c1aa844504aa0364060825d065a0ccc8ad87990f060b0c765811104d607845ca4111896a12cc5cc8eeb176d00c60188075020e44dc1814031888a0954083807501b20c0c060811115f22bd4127829f06da06cc3bc8030849f041c12a844501b20304127829725be1e247d88d72849f0c6412c41118536092418c824e8063081c12080c100621cf43be81110512087412c41bf84ca030402541798b8e41d20b8ce41101104de09b9068827f16fc78941379f9e01346e541158a863dc206ec5e306690236296843f1a4a0e72037c0c101cd00a60d581a7005a4ac40b881a715ee06a4142826501be024c014806f00f601ac3948cd10816332a037c17115ee4ac40d381a9050a03e40498029011a01bc0df806a80df174c1c9879b0e4a081c1358e0d00d500a60b88d8f00de3c5c2938029073d01be1cf81ab02e2363c8be80f9106e0da40bc806f011a0f5c7cc85a50d5e0a2a037c1711b1e20dc25384f307de0da406f81a9034e06ac049917d032201ec0c5905306720d1412f8f2f1ede0a142d585b301ba236c08a8e9b04f601bc02540dd87261e64411813f026e0c3c03587291a96105c6a9408981120372145c18d24aa3a8c11c83288503069c1324267a5b2012a130cd4304c2355c3298d5084c3350c13086511a9d09863278d428437082c2008b84841707fc100841707fe2de2100c41b083223da0ffc861081210742038d8083b732d410d81de833b34b46a0844f176905a60d78004827f401c1e987a1247104a60d788d481d7012479d40e781ce24e40d5828a81cf0a2c073870b0e0e1c0c075896d12f225ec1b78de702fe0e444b889730f2e37042618b8b12e903ae145870b0e0638944b640e78516376414580e712da0dbc4b985690a8e05fc4bd40e783620a2a070c545217e374a067c571241d001e0c88006819715147a140c792e218344ea4033806616541a4833d00a6180c84440c5832606b441d80530c060d2419e800d006616548444093850a00b418d820680df0b5c145815b206e0a12016c07504c9001680b806f034e03140408267000a0b5c016818508960524135928f062a0c7c160825904022202016c26701020b5c1a9802d21b2405c0d382ab000a01bc0d6809305823a2418a87970ba24a3c6e0867704d6406c8a582db06c60ab40ed80e107a9024e1b08f5b03b60e0437f86ad0d4e46e4451871280df06b4142832f018a06b401a806f034e00b404090d906a6024c18791ad105a1cac8dd82e705de0e3a049c1ad006a0d4c01690d9034e0314046814f02ee455c17382ef01960e3c09087970f32037c6e08823033246b433f82a4811b127c7b0406f89f2024c8ab84a7012602340c5811f20a60e8c0378339125209e2037c33923bd00b6016806f035a031c0738a9b019e44bc691927501d503c61f7847481d7033c075846a81cf01bc06781ad005a039c89780811daa1c4c0ce402d80de031401680c3835a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c2d2805b065e484426982a506950cbe1708301065d0a96334872f1cfe32141528707067a17c21aacc3309ae0a921a6d30f09e50d2e2c3834518e6016c03d8c7107b631e40ff85a5054a1ed43ec82c50d8612b464083338cd20ccc707434999061af4638434587b601ec1d6842e867b31e426984d70d6230cc180924686771b0c638433989ae30cc19ace2b0d390cce13c869a865f3ae4636426184f200b40d68712837316f463f419195ee0e1c2a581910dfe484407f858b09960e1c37081b923d60982196c22110950cae8f78fc686470a641914329a22a3d02193c60f05260c8a0a5c14b1f990c8e0948658861f4c0c42c430386b2039a17ec6771b96068217bc19503263882177c04301a10bb66f3896485cf010c16c83d285bf0b7c1738d6d03c23662173c22d037a35da16fcd8d1aca02ec6c142d98a863fda16acd7d0176369a169cba51726135c5d042d1853626da166cce519de078468242c999c609a466f42c787ea177a162c3f505a50b0e1fa82d0857f0fd41dc42b787ea0ed2159c3f5076d0abe1fa83e285530fd41ee42a587ea0f7a12bc3f504ad01ae209806a853f1044035429d890601aa14dc50900d50a66247806a852f103c0354295881a01aa148c3b100d509c620c806a84df140c035426d880e01aa134c40500d5099e201806a84a31004035422d87fe01aa0f8c3fd00d507a61fd806a83c30fe403541bd87ee01aa0d1c41d00d5050620d806a827f105c03541318bba01aa094c5d900d5006e2a4801a806b0e2401a411782ee0bb2089c00f03e1017e02f813e81db169419140d7856a0afa066cc2102262e3a05dc40b00d502ce13382d6810736f41f891990256041203ccd0d09ae1354625404f9882343426c8cf48003013c2d980790b9e0e9c7b7800101ae385c0418121019a0f6405980bb037902ce06b8e171cde0a9c2d9804f019a0f640768001074e173c7b780830242426c03c822d017602cc00c82fd042609441a5826d00e5033602783a7000216cc2e78f6f0106048403c80cd258a3b9a076c5b301ae216470b408381ae385c0008083009e0e9c08b85cf00f208b42d98ef507b2036c23c852d0bfa00941578441003203b410982ff158a09a40f440ed855e16cc02783d91786287450681e91b9a0bf413440db8cbe04b446a40d78b66013c1d38117000203b477a909b0b9e3dbc06b812115da09c41f383a70b9e3dbc09081a707b207ec06d909681af013c1d38117000203b477a822d025209c406b41298002410c04182650b66013c74f83a7000203b477a83d90b9e01e400c84a30a6617f401283851c3a0a64737833b0c3103b6027822d0106197c09680af82520862000c0010b66013c1d38083015e0a3c0a08fa31f1a173c0768024825b3a9414d81e081db20ec07a84a902220992057c00102823e8c02783a70b66173c7b784611f2e4b1441d4001809e0e9c08b83e7028216cc027822d074e426c08b80831f4602bc00085cf1ede01e47cb813101da04b400c4131809e0e9c2d9822d2136045c04181411f4600047cb8e1700f204c400e8833075504c694c8264800311141fa82150b9e3dbc2a28000815f05047d184450106013c1d3811707ea426c10a85b30b9e3dbc11680af02620a54088800188c2197c10c8ea500020a72057c04f074e050470b829105ee084c7d1808300f208b400c80af2456068c73782cf00e507662758adc834702a41348f230a8a03b41324141809e0e9c0a08297009e0e9c2d985cf1ede063402783a7028201e411681a31f2e127c25e84a303060c0403941418106150c13280f5009e020c2a1826500f2385c05d90388107013c1d385b30b9e3dbc08381d9041a0a7c1ec808302820a9477e8f968283020c03c804f053e16cc1ec83a70b9e3dbc08381d9041a050470b80bb1d22128425f8025031a441c137922a82830e9c71682a5031a050441d42a583463e5c2a180470365020e14f85b3009e0f641d385cf1ede07641068e6f212e01d474f82a50106052471684ca854b0a4410986fe85230a4417e8e16853f013c1d3829f1cde01d4088804f074e16cc2e78f6f258a16cc02783a70b9e3dbc0ec820d00f2006407c85b3009e0e9c2e78f6f022e07641068079003202bc14f8e6f00ea3a7c1de8107045a0a943d882cd05920a4470b8be700e50a765b0829d16c90a96296818d09d640fc40e8072853f013c1d385b30b9e3dbc0ec820d045a0a94057829f265e49d4137867306960a444198e16854b0e9c2e78f6f00f20064152829f9bf6044456e821905363a9434c810f16c90766083804f074e173c03c85b303b202a400c829f08c6438c7cb82a58952225214fc1071d350a6e75286510ca6346a0ecc04f074e16cc2e78f6f03b223d4116829b0d8a2d9214ec65116cd0a6e02783a70b66173c7b781d911ea08b4680804f074e16cc2e78f6f03b223d4116810d0d8a2f520eccccf03b22d6a14bc4bf1f2d0a560988f9683bb077421a806a85271204035427b99a609ec667428b88a22f3213dc65119ad09e6040802c84bf43a42bc41ff886607fc03541a5833a2ec42268bb28323064429980b10349092e1d7806a8493139428c84e2847f0e5c1cc834a820310e47288f1b08f204046ee421b96760f420f1c8c500de265a0e9c8cf02d701bc4e641539b9a3882089c45308a2305a035c06b0226) (ReplayFast.packedGroup 6 0x81c0238285226a056c1b68259063200b438082d70e8209ac94085350d72180c1e48182805b004c8dc82c08027004c0ad8385008e0a141328075040e006c0738e510d4207140f58df68027011c018801304b200b40d94031808e0a141328075040e3e4c3cb878701be038c155838715ee053c3f086a10dfd004e10a8047050a099403a82071f261e7439387971b820c34150836b05c201f400d80e704e600c4155824510ca02dc0cc82ad0a1e090c0a7815702a2323400982d7006a09ac34181671ea204e438a875d1cf616648de8322806b1adc7684031808e0a141328075040e0c341b582e1005200c432580130e821ae40c1826b0c06370a018c047050a099403a82071f2600a4156879d0e4e1cfc3cc87970f0e1dec18682a106d60b8400d80e70432058414687130d46493c0be814f02aa09ac340804b0322122458285d7017e126405c81ef0cf21f72016c047050a099403a807d231a215200dc01b040e00b40d382ab008e0a141a88a170036081c13c82d70f32208c3f991650101006e00d8219056a021c1608047050a0d4401a815b144a0ab489a82ab018609940ae8f2b0062037c77a804a8103012c158826a806b011c142836d010e0b041a8803504ca020415580ef0385020604382c1008e0a141b680350482006c10c835104aa024c1c787990f361c948dc91bb165a1c0415686a105ae3db473581830cfe09ac30186cb07c209ba01ac2b5008e0a14040803505ae423419f401b8036011c1428081034e0b5c91782aa8037011c142831b0c96021c160835104ca061c08b91f307261e643cd87710e4a04bc0ad824104c6012c0148b2d055a1a845998f6d003609aa097c087058244d408bc0470365030e15a80c2810f011c142808705ae09e41038f930f2e1e1c08b812f05461f82097c087008e0b5c04081b3029e382408bc087008e0b5c1428279040e3e4c3cb830d06a2056c1208117163622da08bc047050a081c1868b1e816f063c5ff851d0f1d021e0238285062a021c155836b06a20954744928f0f2e1e641358dc11046406c3f982ad050e012a043c281008e0a1403a8207061a011c142867f0301011e0df8047022e01d4103808705824904188821902c21c1416b867f0c9602dc0734117822e06a41554117822e436c10c411782b6038c03a8207010e0b0432581610e0a0b5c08b804701cd045e1ab86d110f209047ea8820810f045c040808704ca1c140b04117835a04bc0d482d7008e039c155802d040e08a40ad8117055a15540d490db04320aac43c875104a508a60d4802d040e099486d8219008e039c30682ab05e60dd407182410f161d4c85a81c3a3760ab2097c2d7008e039c12c81ad005a081c0e1812f045239bc7da8fbf0d0a13341354287908a08fc46d42618bb6380a114c02b1f621e247df905d16d208a468a423f942214aa10ec0df1e55084e5b181f119c506ee13681e116b906e616682c903d20a7c6764183a1b24a02097c1c3005504362fd87f081eb0b7426d84d909aa3162046c4650cb60772043c70f0119017e34f8f3308ed016e126824701a5016602c827101762d7202ccb6100d6338202bc05716c209b46754057845a09c45af405596d609c4681402f8bf6017c2df82870c9100ae63c809d16ae04340158c71013a2d5c02c8c6d00b631d42e78057186631e436186bd19023954641402b98f20d2404e8b57005604bc07a8c7b00aa02745ab8c79084a31cc0178613010e320439a85a30fb20b142569319252a0cca097c0f518f6171404e8b5718f2085463886c3043a32046428c6d0b4619a47a2865b004a04bc8cc8f02825f02740158b56821b09c463b402b805631d204ec07b013a10ac0dd409d98f201ec04e84290305027663a81b918ea02743da87d918e601dc03d8c79025e12c4162409d80ee0aa403d407798e201ec63c807718ea10a43628c7a80ef01dc63c407b98f201ec63a822d18ed01ee63b8c79161e02ec09f8c73122631ea02acc79030631e4137805500f610a463a807789ae0624619405598f209bc269858700aa30cc26b8c7508522d5c03b8c710d86320494a9319029240a202ac055021901ee63c834918f209bc0dd8b57005631d42128c7309a601dc09a807b18e232143618261013a320481491e9012506ee63c81839e9631ea097c18b17dd04360c48b5681eb3d2c63c407b98f201ac3258c7709a601ec222844d089e31f45ca865b01ea320435d87a90f920b0c08682f5179503d62e2866923721ac203dcc7900d6192c63b802f04ae1f1c70584fd056d01de88e8055805631d4780818500a900ae63c802b04d901560158c7500ee109463985c700f62c3c5f78c710376015402c8bcb18da4aec2398e2b0602084c0c185eb2422299407a828f025e008411f8567012506ee63c81bb1c56392c10a8613190106ee638807b18f231b4119821d0c261cdc64085970cd23d1463e86b10cb646e2015cc790b0e00ac10a833907b601ec0ff802b042a161c19a834b005608542c383db037632047a281b1035e007c85c8fe5263106ee19d8c78805731c40158c810d8631e2015c34518e600ac63c81bb1866135c1a5858707b601ec0ff84c5252a4c620ddc1850057016c63c8bef0056021c15281bb06763202152c05b17de00ac043872f1cfe0d5463c41bb8b0e01ec441834518e606ec1ed81ff0e5e)) (q (ReplayFast.packedGroup 6 0x28f4567831700522aba002c0b10009036e06d800480eb01d400240cb81960012114c2ef0009088e1a6800484370b64002421985ce0012109cf3f0009081e195800484030bf400241f5a61e00120f8c21b00090346068800483df42e40024137826e001208ac1150009079698880048223044400240e181c200120efcea70009076e4578004838b216c00241c3912600120dfc885000906ee8328004836730d400241b19bb200120d7cfcf000906b694a80048357372c00241a9965600120d3cb3b000906966e9800483473a7c002419d8fda00120c8c5430009063e3838004830f1c0c0024183836200120c0c1ab000905f62b3800482e7151c002416b8a8a00120b4c29b158d059e1018f4c82c30f9c216404b808a012c466415d8ad200120adce310009021e2fb803b0bdd01ae043806b0376337a0acd11710b21cc417d860300a645c20aac02b02aa195a035c087037601ac5af4155842e088c5ac405780ae2d8c1338cec82a300ac39d8ed302a2055405d8cd1042e327a0aacc9d199d054666582171935039666782bd19fd02c605880a91c29036e6e98801087238c4823857525f20404196887680f3129c279404b8526011446a4029809600a404b81770d5e2414728888a806301e40fa81de8053012c00281b1020e05dc0148b3b0ad2363c0184029809605dc01481508107083406d4029800a05dc014856700960034846810701ca00cc4008171003500a6083802902ee14b4252815501ca196c8c8847901060fbc01281578b4a006a0aac04b02ee05466c781dc809705dc02583f12321012e798804a8273068c09f8b60822f2d9467c82711a09012e0258117000a1c0c98741178096129c00c8005261e1294296908d020e00a40bb811701ca178423c8ebf01ba476c00d4117a11a190402584a70032001408b904701521a7c2748072825f345468586c519b1045e84683d30101012e0bb83a10096045c0ca811f83260062025c005211a06c408380291e62047c025412b9b4235b414f8d9880972cec2b485470c8204ac0f28a9d120e0dbc755829d009504ae6dc8db5027e369208fc005020e06c459d8569211a0f4c018818b02f605dc1d080a31e62151c29484f50d5213cc1f78029018600ec75f88a315f6047c68180bb19d1047e3208d791b6a2f046168907096a05aa018c03103b9045e002817709ea13cc1d0908d0ace200440f83d3088200640bd818b0035041e0d78004810302240404103a512039a072c5f70076030c07285ee81f31c3400240dd8cb604ac06e40c59a7203b469340c38bee00ec6fa40b983ba031402cc05901722d240d18aee817309c409f8af280b3016457840b788da4cbc235907d0876302c27940b386d647f2049c841007617da044c08901760a7c67c408999c204fc672408199c6341414a8cf680fb197c4e9407983b6322a027c079009d01d62a28f22808b0a6414e89d2807700ec03a8d02807700142d185a100ea169c2d285e90bd6163c01d80450036032c03e809b0af633ea022c58f0bd617a42d185a10b4a169c03a8005007601f40228e7d0102241c67f40818102047c444408182d217ac2d185a500ea02042d3858f008a17a42d08005007601f45858906808b168c2d085a5000a032c26384cd08f20bd4444403b819631dc385807d020e02cc12a80931a7a35a46cc82bd007612b42668d67177e011417a8f368077366469e8b470076274c044824b06c20ca45688315157500ee63b821504aa20fc3b187ad0ec21fec69e8d99057a00ec6ca8b47016e0eec33e86150bf6365a05bc60b04962b4c554831506c20ca455e40938e1601f405b8093020e032c1379129005202e405fc29b139902e614d894705a23a3c4ee40939f9e131c266818b215e024a05bc107016e3f3c137908a816f0a6c4ed40b38196041c06c815901cd02060408d6c815f019453e4093812635a45b6826d1abd024e049806b03e235fa049cb7503c22df2043c21319d902065c0806b1b3101f638186ea80eb01d42f485eb00fa274c14e80ae80fb16842d285e900ea032c10c4075800a17ac1498299035e23342d285a1019501665a38141169501562688f9f09e5012e29a84ab2502265a023c19d0516069201ac35101cd00c60188e41005900c62a18200805b00b46bc8d9d052e2e1a016c02d1ade09c45b9402d817601ac5c1401b80b2338c67b829716c5004e02a8d0e800b004c00d800501cd004e08b80130582006c073802d006249ac0ad4031965a0994023807500fa0a1496d879b0e4a006c0738013058200c410386a10d5e0ab47b682f104d500c601a8031005a004c160826500ea081c00d80e7008e0a1416b926b21b2056c1b69280806b011c0494031808e004c16091f30702099403a82070036039c142803107261e6c392802901fe03e41788607055a00641358f6d0d422dfa018c04700260b048f9826500ea081c14282d70206056c1b6874104d6455400982c10626006c0b980e6805b00c40168219008e0a141328075040e096418c83930f361c943ce87270f32208c00d80e7009602cc24483651fda098430186770d060974379403184ca00b40b08219008e0a1403a820704b20c641c9879b0e4a006c073871306620982016c047050a099403a820700260b0400d80e7226a056c1b6802d0e020b5c0c188171cae004c160826500ea) (q (ReplayFast.packedGroup 6 0x11c0448d28804f041c01d802d011e025c04d8189189a00a42688ca909a606040c58c0d004e0bac6998b35256a05f469a402780c21d1c64381b5024a01b4051803d1762009c778874b0e9e1c5c3b580a717ba476c13f8d2f0b7e07e204dc183031600b40d1808f0052134c14d80b1063e0c5451c4097812e023c05d8107007601b401680a3007a00a426887470316068c0c4815b00aa31dc04d8bed17ea033417180ab842e28da04dc0bb09620aec04d8b9d04b632fa04dc21712b9025e04780bb020e00ec036802d014600f40c581a302b6015402390a9181d023e1f3803a8113042c466408581b2078c4cf8ba91746193c5d5403b8076062454984f2807706242798527005a00ec2fb818f02b900ee042813f00750216042822d0176358a042c0851ad500560078015014500b6016816b011e015404b80ad034a129c00c80a91de900b60c580a1012e03440d180290306026c04480b9017e00b406a816905362ae418a80ab1a5103566c9812913a6063c6ce40bf817e34f406a89b4817f068c05f40b98316028404b80d10346026c04480bf0142026c02281ef0316025c06881a3011201540148189030602e4016865e8173190405c8a9d01aa083c4e640d5863636fa05cc12b1a9630ac6358231045e325466282bb05c62a5204dc0550316028404b80d10346060c08388cd0136012c0f780b9177e03644868641120e35dc2268dae8173012c0f788cd034600a405d80b90c82241c06a8d3081730154016890d01b202e204dc18b034602840148183020e026c6948d6901ab0a6c4888315123502e605d813f1af611445dc40ad847a047c400409b81360224050824b119d02ae69f829f1a79022605084450ed2026c04b821500aa0a740448231101a31dc0da8ce1052202e412a8277107e05949258119015602b4122875d014a09d40a6836501aa2f7c607818901e6313a06accf70d7a1b0c3208da51b460b7c0be881e8173028404d8445053a03640378ba2811302842228769053a022467080a1053a0a7c67b4089814211143b4829d0112364a042c1e11b0100ee0f48269053e357a019c1d7007608e2016c0850082015401681f11c8217840be80491e4100b605c80830b8e02142fa802900aa00b475e900d048e385a016c0550106171c04285f506d200a405c810701aa075404383f10066006422080f1031a2cbc06e802d103d03760f287d701b903c61f8803309d614cc016c17d005903561198e1703fa032c06c8f730f8502e604185c7010a17d404381ef06d201043d78097011e026c01980190882062c0c482db26321a5446f8e74810b055c0c592148107020c90a80b9010601040d6808509ee13c40c484a50d2a0b6c06a8f9900d5035677c91e2810b06b41b485c5018617c491f80a102ea021421740b98106010402a81ef031e05740fa852909e24c646928f590c010216276931905b63e8c11e8e3e810701040a28055020e062c0c284f3044613dc293852d0a5e17140c78253085e16940f6802107b2112c8209027265d01060d8818f008102060d581af093e28bc78b858b03a204da020c49f098602040c58185028e3b447f285cb0106010405c81dd026e28bc0e8858a81070354040c4c3093e01540d582130b5e02041e280831f123cb47f281ed22ad020e24f808107ce05ca040c49f0426130c083819100aa0104114821b02e601640248f970105015602a80850102039424f88bb235e06ac0208add03160162072c1ad010a05ac08380f10b4216ac31981dd01ca36cc0b08101214e00a440540f1810a081c21c80e5094a03c493a420780aa18e4042843b0302041c072930323c604041034259885e10b40508f48847b05ac0ca8dea810b01540838081047a2354466808505263aac0d0c04121e6021a042c081010a01540c0810707ce2a4c0ec8dbd145e13cc2d081a10c7606241b291031f463e9c8bc8eba847b06b40408055034207640228eaa83b30f9c549817283433d342d080870c6e17f48f1417389e606240ff4041810e030c02040e5887205ac0838a2f006614ca042c191093e06ac06a8fba810301542d48081010a064424f81b1145e1b8431e8fb70c6e3c141b081490b0a0d1c8664085a38202140b9815c810316a402a816b034e10e437084c32542383c34a84a51cea3b14453808700b1015602a818b0342068c0c481ef0306041c30180810cb605740d381e5044614d498c87af08520b6c01481d901ca02720ecc1d9047a2a9454c8aa115520a7418a829b1a7908f64c9899122b20d4c65341d9920e240448588e11205039660480e5199602ec66840818342058404041a3893e084a040c1a1010104ae09582d5027e0a546bb41a180aa06240c581ef0c06010c2d581a302ba196c02981d91f4e0f648038e8d0c5a117405084f70982097c77185cd05b61cec0d0812e83b33f948418ed080ab041c12c823d00523ba412e81ff00b207640c8849f04762b7402a8e05178a3e5c10688be83b3432480381d91b1d097632d81b1034e199211ec25922d2196c212929f02b908ee11d8001047909660ee865b220600b2087cbad19fe043c5b44253810e030c70c424581b202ac1ca4243848608b405d8cde848733ac0f08ce08483172c9508072837b33b467b81bd19c507a60f48d691ac209446b841e9848235fc0f48d92848306f414a8d888163) (ReplayFast.packedGroup 6 0x371c82589f0804f36ac6bc82951b39003e02a800f005a009c0358fb92192196c0438f4d0dc24272013c00f005a1684013865b1b7a18dc101804b2252062407a400f80aa00c402a8dc7001e00bc0be805903ba38148648ee9097a3e5c090820d046e2f1445f40319b8e003c370802f02fa180c036911907e6072c950828300a600c47a9803f023a45748b340318a6618fc10984410285003e017800f0ae216ac0ee806d00060fca007c107006203e4017817d001e01b488c800303160fcc2668240801f077470290c91bf23ba47dd8137001e00347a98dc707e605e401b8181020900de8bc83371bed00c6017803103ba38148648fb91bf23ba409b8f3d001a0fcc0b38f4d021211e4374818122f20882018c037009600c201bc11d04064b8c31b40319d5600be2e3865b010d00b60dc911903fd00a601481b91c0a00ea014c0291da60052014c05719ed009e32d8df4802b090c0de400ba2ae13b40ca827c8013041c0c4802d000601a47f284f709e601e429784a5002a0024005807b1c42009c65c8b511246472417f824d0d8237cc6c64027805a000c0c4810700d23f9403d80791c42002c004801509e6129429780ed09ee009c49191c905fe09346f986c50d863642013c6c51975002e0018107005a01a4021818b00c2134c0c581890006041c01680691fca03b400a8009004e00bc014818300aa00c46618c39198232f42c880630b72194c00582af0f6e1fe418b82c680631b1461d80310b7a331a018c00b062e20c2017cbf70d8a2fe2014c02703122412013c189020e00b4001806909ee1abc491400b80c6011a004c01500060624083802d00d23f94076818b09a6009c0058caf1822314469b8d491246049403185b905c20022005c189020e00b4001806900f2009c71080a5002a13cc2978fe501da13dc1d6818b09a600a40628cb11826314c44b8923024a018c64482e11de206d401b800a80530624083802d000601a403c80271c42005427984a50a5e13dc7f280291956248c8e482ff049a37cc35f8d3a80530624083802d000601a4013805500f2388400a84f3094a14bc27b8fe50316134c2dc802912460b84017905b0d7e351462a8c151dc2018c79c402fa392093417f83bf1e221afc66c4029986e32b465980630ca61afc65a905b088a0c1a013c01500060624083802d00d23f940768029124632bc6558269196100560c48107005a000c0348fe501da0054013807d005e08b41348d3e805f01f401385c300ca00540db8189020e00b4001806909e6149c7f280ed00f2062c2698e21055e01543d987b50fb20b14017807118a500be26985c300ca0abc3db87f903d603b435f802f20b601fc7d18d591d5600c42c7805c805f01d405480c91dd607ac13d8bcf19aa1cec0178cd680e302940768c13024a12cc38b8d53006e416c05b8071191101f601385c300ca00540c48107005a000c0348fe501da062c269807b055e1ed43a686c500fa0b8c7788c0480fb01a47f280ed188d01ee0018107005a01a4021818b00c1009e0018107005a01a4021818b004e018611491670d3d009e013801500060624083802d00d23f9407680790316388402a80610d8a3172030c0a5036e13cc2938fe501da134c03082e30d8a30740928ef10e961b0c38b8d91006e416c05b8c9300e303247754027820e00b4001806919990056083802d000601a40c4818b002a009c69b4069808601b421380a2804f010c2698027014601a403680ed0f4236243608d8c804f109c5a88c5b0b76306a00ac0030312134c1ed80650b863f94076801518a2319410f8027055e015462f87b718ce1fe42c8805d8ca60b1a013cc6504a2317a00ac00303120f6c7f280ed0b8601940c584d319a20f9417181eb0f6a1ee43a6876d02c607dc0928070800701540018027005a062408391bd0196464401480150e8e492c5df805d197a34f473480ab18ed01760c4802d004e000c02a91bd0196041c8c88747002a492c6848ba500f6341c0a881c8807709dc081400383160624016892302f600a471082e10076009c0018c2918d200e409284d300aa365c6d68597089a0acc3d2874902c601740318be51b160014214807c80070624016892300520f9c001407d81522efc096807c800706240168923031605ec0148e2105ee0b8401d80270346041c26984f709e61a848e485cd05fe1aa424c8c45000634dc60880630b7a011e09280099d920aba001c24d014a000c0318cec80070b840238c1b0b7a0abc3d987b51c161d7c3a681630012000c093808917e2167c2ce82bf088a14f40478c2b09763c443e585a90cce0434613408f97e219dc15e82db039a095406c81e3172102267ba842c808f00e409281630e961d343a287170f6a336c2b681b5055e32441158d8c8077009c01681890316134c6958c5718320494023803b124600a40448d6100c635d40b185bd0e9a1ed41574089831200b401d892307ce00a201dc189005a009c69580470316306462b81250302041c2698cb700c2058c3a7874d0ed61ed411a808900761ebc21491db191e09fc10b81f28113134c0578d60808f315c17082e3124632da01dc02717c600b4083803b007a011c03683e70145011e0c491b68077009c0838bb71ad2042c02a846b177e2332013c02d020e00ec036808f014600f404b809b1762056c0138bdd00aa)))) (q (q (ReplayFast.packedGroup 6 0x2d3c36b801f10423704001400f803626f4244860b0daa3fb42ed8803100a3704007404d820e26f4244860b0daa1114026404f8eb6067408384890c16192c36a8445203644fc4d18981040a013606c863d00de2ef2007c1070912182c222832106ae0d4c1818993000627fc80d913f134608144c040038006053c0cc80df01c643544c0400380062e6c1f3800901063ffc95740038c96000c1298129001e367a025c58b02de084a01dc3c30319009e09481070036012c6c9826f00824522008c35301dd0036008800d07964a12009c4a90221000e083803b00260134001802704de4522026c03b002601340018f14809b041c01d80130036000c8a488f9034e012a01dc013031607d40d382188053003c014403986a626c2015c02b022d000601d82151e36006c3ff80390002328201dc001042a01e439d821500f2032c78d81a70002171c32d85f308520552000c2151e3600040458215000200ec0b580cb1c4616840ae808d165100ee03b8f1a800308540008015044d00e6083806880033c6c0008078806310bc035402b82722d8c0a08cf6802b041c0c180150062028417b802b007201a40c48009003e013c01d8d0519a24cc41128897013900ee0c480310142041c00a802b007201a40c18009003e024401d8051009a0272028c6c5041649a2026cf671e363e8c562844108e900ee01880a1020e0054015803900d2060c0c48009009a007a018c1070306002400f826f00ea00540048d0504a233b41858d16805701d4083801b006200ac04c803d02b6012a018c01b12c6041c034801500ea00c468286511a1100c600a80750312060c0838009003e01343288cf109ae3122015c015006200e40154031802a041c051806d037100ae00a818b005633446658cd317f6164c3d18e0b0fee09ec16385b719ad00ae00a842d07d2024417b8009031600ac01884cd00ca00ec268807d035a01c201dc031002a00ec7b485ad025900ee0c4818b0d1e402c921812c806300247c085b105960b3c1158f9b00fa19a418283411d5900ae00a842d07d2002403f80310eca00ac0c5807a8063016c08380310316062401d868f1eb6016c00a8089025e041c0c5801b035a3edc13b80850182035a01dc05b00fe00542168183020e002400f81890316006c2688f0305f2021c8a98e211fe604cc0fa8089025e3b8c09680510075022600a819e810f041c9258165022501fe00a842d00fa1344781837d16fe3afa03ec18900f9016e02d809d00f3032c454815a80b7062c048805b02d622e400c80051de9016e0c4805b00f201f618482e512ad01e60e0818b034e01f4065405b838205ac00a842d05ee00240c4810703161344781815d0196056c21c837d00b601e403ecee300f7302416d895480f3027c5bf8e4723ad01d600a8e42809b33bc26b8c46802b041c0c1807b009a01f400a404d89a63c54026818905d1013621584d31e2a01d403c818900fe10ac03a80790962026404880a109a63c540c5801b009e021c0c08f450b424344266804d1f0a08f40a9404d820e010c75d82d3009a074a043c04f0b8a006c2f8407f99be135c61f407d820e060c00d842b01da16940208df500be007c0c4804e80f3041c0c1801b164e01e421580ed0b4a244c0208df5003e06246864079820e060c03c807b8012007a03cc015085202640508ce319a2041c00d807b00862e94227807880f7005421480a119c6334400d844500f30624622804f024a3d142cd8d0a802b005403bc0091e2901d60c58c0303162ff40838183017610a40c58009003e06245f5403983ba10b417b80910132062c721807500722fec3628c0480eb060c0838009003e006c10a8cd119c6341499882250b9e01dc7b485ad0196341c226865313a500e60ee8e43020e00e46658cd30f46176c3d487c904ae11140189058807308540ee842d0012026417b86c519ca345c0cf831d0b96345468c86f50eca00e41158f810b620b3c44081591f3500e6258803900561cec2cf8301057e04f462340718d624afc86886710da6079a030c18700c1005e6ee8017207d019600d896280c70eac11e406181861bda02fc5c7010d00be0a78248803706040d6802f129e006c017818f036206b44ee8b4f03be26c2017c05f005e006c0c781b1030626dc5a781df134500be00d805f031e06c40dd81b3005e0d4c0778353130a261c24d84fd02da2ce42238d9c80bf063c0d881bb0302251c0ce8b09105a1cac71a893a8037006c02bc183008f041c00f402f820e00bc02385ed0142077411d8056805f07bc46b818f005e017402f85552166037c0d4405f830222f2017c18103de060c3a98823005e063c0d888d8805f063c02e81b102ba15546e087970eaa1f541a981bb03be00bc94f86a107b6017c24d80e909cd017e47288fd0f26244202ec1831191015e02380a10e45013613b8f7d2491011e00d81be80873a6c02f403f80d603ac0ff4037820e4c941f9882f0ae23ecc0ee8031823200f479b401b8062006c01b816b0012010401f80430092117c06485e11f0607fc1f88018808700dc02a81a4807f006c01b816b00aa3c8408391f11de900de00d8031008205c200dc0310012006a018c0bd0012440c0ec85e7008217b4004810703de10941ec8fa301060034024804d1b1e19040bb821102aa080408788be805f063c37b402d854e) (ReplayFast.packedGroup 6 0xf1c6924007825201dc0068079004e364c14d89dd136e3a3c4e64003802200540038183008e1554001800103b6394478d8ef507d20fac06f80170032484486886b11346003c3378b4f057226da00cc00103060054023855503b63bd406f801712b226fc003926b2242039c039883b0c1a0f040ad8053006d005e8d48dc517d20c5401a80230071000e0c18011008e005c0248cf709fa005c00a80070306011c0ed8e510d4200644df89b70a82000c00d801f1326037c33f81230fbe268c413926b0e4a093c4ac4019802a39440ed8017000e060c023855506de009400f80df2352371418f8315006a00e493582ec802f00540038183008e26d41b781db1ca217e44ea8f2b02fe037c00f89cc800f060c023812900ee09bc6c9805f1e36060c023826f000e367405a8028802b060c0cb80151302005c023805b0eae1c9c00c812900ee09bc6c9865900be018478d89bf0c1626d200cc183002a26040cb8017008e016c3a98823035a26fc00c89b50006497c4c94019830606b44df898100b61d4c41187cd0002256400c89b7010640b4424807b006d00665a780fd22ca35344d1813501ce404c4c94017802e0f9c020847b0012019c05e92ae802f060c0d689bf025200344da8003109e014200ac18306de006400b831507261e5c3ce8dc10e4e406c02381ad002a007403b8129004100964ee8de7139900860408d3e803b065c1f3804108f6002406f806722d2440c0cc92af0b4a053c48a8f46802b065c00a801d07ce45a4881804100aa11ec2d2807300ce0f6200ec0e7064e01f400680c6803306b40c191bb008e15541b78019064a00d41a783531342263c153804b00b601b43ab831f0efe2594144911720263c7c0f58149031600cc7074019830646ec023855506de01bc6e2898f01be379c77a8984802f060c4bf801700de4b6c0238799035a082441189b11f9a26a200bc1ad007100460c18025002e011c2aa80190042004403683150386010a00cc183002e011c2aa802503b600641a9801d0276010a00ec183004a076c00c83531ca21a8400b80470aaa0dbc01e826f003a447c3d3883d0f2e053c0988dc100ca42d406f81c6803b0e140ed80190306009418f831b00ca00ac935802d01ce3c6c02e801c807b060c01281db00320d4c7288017008e00f418f831b00ca00ac05081fb00660874187403d8d42060c00b8047004a0dbc68f911f007a1e5c6e090b501be007e23c8f5308f64c0c22083eb003d005e00b806b144a010a035c0170306009418a8183004a0dbc0ed8019251e010401e4017830600941b78021009646ec021831523520e4c28787970f3206b46e088230032066458490ab029e00f433b8016809f0ef48ff84cd1f0a19dc3018e82801b010400640378222126402a806b0aaa013c038807f07b610e40b581971dea016406f80a91f2a3944877803b0d42053c2738e5d0335001e022805704de2eec01b8007007d020e08d8a112059018e02f8f1a809b0d4c031400581ea13dc02340038006001200dc01b009a0012030c01b00c1017e00d805e8103006c0d0407f80360962022c01b008a001203ec323000901ee083823e80f3006c04940778532001203ac01b018501ce08380e080e3006c067406f81de0012036c865000901ae08389fe80cf041c1104063901e001202ed0b10009016e89f800480b3041c57d4051900a0012027c01b1d5d012e0718004809312240024043803626ba01ec01b13b500ae00d899e804b006c4de40218036263200ec01b13a5004600d800513d200444c64019803627a2009c01b1299001e083803d008500160c181071192060400d810711aa001446688bd06de379c0d688d6800b001c0068005019606941df83c100261cc4064800f00320fac78d400f801e218c0124013820e00140708ef4800b006c003800d035a10e430180050aea478c00983ab00a60442009c01303264b14088400583023c6c0258007001a0fa493a86330c42004c30181ad000a041c46b8107120e014436c882d0e56041c45e929111890016003800d07ce0fac007800510b24622002c01b0872001c006816b001e0fa41f58145089602547678005004239d4772807280273c6c00d8107000e00340d683e707d60fa4213815b007a004c2ba80d3003a018a009c0c924ea003c00c400d820e00ac0068fc102b600f478d806d0302039479b80a31d523ad45e383f2801b3c6c083801b035a05ac02f81dd00b23ba48038111001a004c25283ef165a49d406d402b81960694564804907ae15c40158f1b0012057a003c01b087203dc003902d0196069426f83cb00b606541a1801901262d0402c40079ca63bd4083801b009e03dc02e815b079620ec0358343000e024c033805880d7041c0ad84df035a10e4025811511a2014479588bc80d30054015405d8c06014c088805b165a03fc6ee8f1a80b7041c21c811102022bea027c107035a012c34388d103020144027821d1de901460838466809f041c45e404b820e017200fc1910095005e2618080801b0f04006401389d2005a007c1930025000e0ce8003001e2562001c107003626f4026860b0a821b5400189a31e620a9c4ff8f1f009e19dc41686d68007041c00d819d009a073c4de84890c161504222837300a2468433b86d7104220b46e0804f0006007a028c10706e6006c4de89b71242)) (q (ReplayFast.packedGroup 3 0x148400484dc800b000c00981ad129e3b0c0008eb11fcd000600181ad129e251421c8005000224ec1b6817f128e016442440018306000c4a28007008e000449b81ad1d86253c0098e511e363bd435083db01f6002c4a38b09016613f40a58821127e04d43e8802f0075002e77a80fb000a3c6c1f5808310920ef42c580e7016a13340278677105a42b440340098c9a1b1435f92a30db1001e05e800c800b01a4031818300d201d402f8045000a001c72081890061001e0c1806900be01d40228005032201040ae818900ae00fc13780288007004400a8003038a076c53283851ca2001c1f391bd001205f46de800b0062) (q (ReplayFast.packedGroup 1 0x4c0d6894f00020134002893b1ca21a8476180510252176c49b80a11fce20a43df88210fa2174c2a080490c1645a40ee81ff008e0eb41ed84550a36) (ReplayFast.packedGroup 0 0x1810006060c4a081830006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32291 : (runProg 6 (evenMask 217) (s32291,get4 s32291 0) p32291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h103 h104 h108 h119 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5230,Z970,Z970⟩,⟨Z1824,(R (R (R Z7230 u24 24) u88 88) u104 104),Z1824,Z1824⟩,(R (R Z2731 u119 119) u125 125)⟩,⟨⟨(R Z162 u12 12),Z4194,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1160,Z5533,Z1160,Z1160⟩,⟨Z2042,(R (R Z7509 u24 24) u88 88),Z2042,Z2042⟩,(R u60 Z2961 60)⟩,⟨⟨(R u103 Z345 103),Z4826,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,(R Z6126 u92 92),Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u127 Z3292 127)⟩,⟨⟨Z558,(R (R Z5104 u14 14) u78 78),Z558,Z558⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6860 u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2514 113),(R Z7770 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,Z5305,Z999,Z999⟩,⟨Z1843,(R Z7267 u104 104),Z1843,Z1843⟩,Z2770⟩,⟨⟨(R u76 Z187 76),Z4430,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),Z5606,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4861,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u119 119),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨Z750,(R (R Z5125 u14 14) u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6973 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7805 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5376,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7334 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2786⟩,⟨⟨Z263,(R (R Z4753 u14 14) u78 78),Z263,Z263⟩,⟨Z1327,Z5708,Z1327,Z1327⟩,⟨Z2179,(R Z7612 u108 108),Z2179,Z2179⟩,(R u60 Z3067 60)⟩,⟨⟨(R u76 Z489 76),(R (R Z5062 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),Z6546,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R (R Z7707 u92 92) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3397⟩,⟨⟨Z883,(R (R Z5148 u14 14) u78 78),Z883,Z883⟩,⟨Z1751,(R (R Z7021 u64 64) u108 108),Z1751,Z1751⟩,(R u49 Z2589 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4147 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),Z5427,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,(R Z7375 u104 104),Z1967,Z1967⟩,(R (R (R Z2890 u88 88) u104 104) u119 119)⟩,⟨⟨Z302,Z4786,Z302,Z302⟩,⟨Z1360,Z5781,Z1360,Z1360⟩,⟨Z2212,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2212,Z2212⟩,Z3195⟩,⟨⟨(R Z535 u12 12),(R (R Z5083 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1531 93),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7734 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z930,(R (R Z5179 u14 14) u78 78),Z930,Z930⟩,⟨(R Z1788 u39 39),(R (R Z7127 u64 64) u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2660,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z5245,Z981,Z981⟩,⟨Z1828,(R (R Z7235 u24 24) u88 88),Z1828,Z1828⟩,Z2747⟩,⟨⟨(R Z166 u12 12),Z4210,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1169 u24 24),Z5542,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2046,(R Z7516 u92 92),Z2046,Z2046⟩,Z2979⟩,⟨⟨Z354,Z4833,Z354,Z354⟩,⟨(R Z1410 u92 92),(R (R Z6246 u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2256 60),(R (R (R (R Z7669 u24 24) u88 88) u108 108) u119 119),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5109 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1606,(R Z6873 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z7776 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,Z5325,Z1009,Z1009⟩,⟨Z1854,(R (R Z7274 u108 108) u119 119),Z1854,Z1854⟩,Z2774⟩,⟨⟨(R u65 Z221 65),Z4492,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5636,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z7578 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3041⟩,⟨⟨(R u65 Z434 65),Z4872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z6470 u24 24) u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R (R Z7689 u92 92) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5131 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6977 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7821 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4123 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5388,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R (R (R Z7339 u24 24) u88 88) u119 119),Z1930,Z1930⟩,(R Z2810 u39 39)⟩,⟨⟨Z283,(R (R Z4757 u14 14) u78 78),Z283,Z283⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z7620,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z5067 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),(R Z6606 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z7712 u92 92) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3422⟩,⟨⟨Z906,(R (R Z5153 u14 14) u78 78),Z906,Z906⟩,⟨Z1755,Z7066,Z1755,Z1755⟩,(R u113 Z2605 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4156 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5458,Z1128,Z1128⟩,⟨(R Z1972 u104 104),(R (R Z7379 u108 108) u119 119),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z323 u39 39),Z4799,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1374,Z5848,Z1374,Z1374⟩,⟨Z2229,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2229,Z2229⟩,Z3199⟩,⟨⟨(R u76 Z541 76),(R (R Z5089 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,(R (R Z6826 u24 24) u88 88),Z1553,Z1553⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z7741 u104 104) u108 108),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3503⟩,⟨⟨Z934,(R (R Z5188 u14 14) u78 78),Z934,Z934⟩,⟨(R u103 Z1797 103),(R Z7171 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2667,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z5262,Z986,Z986⟩,⟨Z1832,(R (R Z7241 u92 92) u108 108),Z1832,Z1832⟩,Z2754⟩,⟨⟨(R u76 Z176 76),Z4262,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1191,Z5572,Z1191,Z1191⟩,⟨Z2050,(R Z7532 u108 108),Z2050,Z2050⟩,Z2991⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4842,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),(R (R Z6402 u24 24) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R (R Z7673 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3310⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5115 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6910 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z7784,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3978 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5345,Z1031,Z1031⟩,⟨(R Z1868 u108 108),(R Z7286 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2778⟩,⟨⟨(R u65 Z233 65),Z4582,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5657,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R Z7582 u92 92),Z2151,Z2151⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4887,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),(R (R Z6486 u24 24) u88 88),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R Z7694 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5136 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1725,(R Z6982 u92 92),Z1725,Z1725⟩,⟨(R u113 Z2557 113),(R (R Z7826 u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩⟩,⟨⟨⟨Z87,(R (R Z4135 u14 14) u78 78),Z87,Z87⟩,⟨(R u93 Z1088 93),Z5410,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,(R (R Z7346 u92 92) u108 108),Z1940,Z1940⟩,Z2846⟩,⟨⟨Z292,(R (R Z4762 u14 14) u78 78),Z292,Z292⟩,⟨Z1352,Z5734,Z1352,Z1352⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z524,(R (R Z5073 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1502 29),(R (R Z6736 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z7719 u92 92) u119 119),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3460⟩,⟨⟨Z921,(R (R Z5160 u14 14) u78 78),Z921,Z921⟩,⟨Z1759,(R (R (R Z7110 u24 24) u88 88) u104 104),Z1759,Z1759⟩,(R Z2626 u119 119),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4167 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5492,Z1140,Z1140⟩,⟨(R Z1976 u104 104),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z333 103),Z4804,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1383,(R Z6002 u108 108),Z1383,Z1383⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R Z7656 u24 24) u88 88) u119 119),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u76 Z545 76),(R (R Z5093 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),Z6842,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z7748 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨Z954,Z5203,Z954,Z954⟩,⟨(R u103 Z1809 103),(R Z7208 u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2676 u124 124),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5292,Z992,Z992⟩,⟨Z1836,(R Z7250 u108 108),Z1836,Z1836⟩,Z2763⟩,⟨⟨(R u76 Z182 76),Z4336,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1198 u88 88) u119 119),Z5596,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2083,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2083,Z2083⟩,(R Z2995 u124 124)⟩,⟨⟨Z380,Z4850,Z380,Z380⟩,⟨Z1424,(R Z6422 u108 108),Z1424,Z1424⟩,⟨(R u45 Z2302 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩,⟨⟨(R Z745 u16 16),(R (R Z5120 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1648 80),(R Z6952 u108 108),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R (R Z7800 u104 104) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),Z5356,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7325 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2782⟩,⟨⟨Z251,Z4702,Z251,Z251⟩,⟨Z1316,Z5673,Z1316,Z1316⟩,⟨Z2158,(R Z7598 u108 108),Z2158,Z2158⟩,(R u60 Z3060 60)⟩,⟨⟨Z479,(R (R Z5058 u14 14) u78 78),Z479,Z479⟩,⟨(R u93 Z1485 93),(R (R Z6502 u92 92) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z7699 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5142 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z6995,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z7841 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4142 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z5421,Z1102,Z1102⟩,⟨Z1948,(R Z7362 u104 104),Z1948,Z1948⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z297 u78 78),Z4773,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1356 u92 92),Z5757,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2199,(R (R (R Z7640 u24 24) u88 88) u92 92),Z2199,Z2199⟩,(R Z3180 u64 64)⟩,⟨⟨Z530,(R (R Z5077 u14 14) u78 78),Z530,Z530⟩,⟨(R u29 Z1509 29),(R (R Z6806 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2446,(R Z7724 u92 92),Z2446,Z2446⟩,Z3465⟩,⟨⟨Z926,(R (R Z5173 u14 14) u78 78),Z926,Z926⟩,⟨Z1763,(R (R Z7116 u24 24) u88 88),Z1763,Z1763⟩,(R u60 Z2645 60),Z3729⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4172 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5522,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R Z7505 u24 24) u88 88) u108 108),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u103 Z341 103),Z4815,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1401,(R (R Z6055 u24 24) u88 88),Z1401,Z1401⟩,⟨(R Z2241 u111 111),(R (R (R Z7661 u24 24) u88 88) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z551,(R (R Z5098 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1581 93),Z6850,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3534⟩,⟨⟨Z962,Z5212,Z962,Z962⟩,⟨Z1820,Z7221,Z1820,Z1820⟩,(R Z2680 u124 124),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5236,Z971,Z971⟩,⟨Z1825,(R (R (R Z7231 u24 24) u88 88) u108 108),Z1825,Z1825⟩,Z2734⟩,⟨⟨(R Z163 u12 12),Z4198,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1161,Z5535,Z1161,Z1161⟩,⟨Z2043,(R (R Z7510 u24 24) u88 88),Z2043,Z2043⟩,(R u60 Z2962 60)⟩,⟨⟨(R u103 Z346 103),Z4827,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1407 u92 92),Z6182,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2250 60),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u127 Z3293 127)⟩,⟨⟨Z564,(R (R Z5105 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1593 93),(R (R Z6862 u64 64) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R Z7773 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z5318,Z1003,Z1003⟩,⟨Z1844,(R (R Z7271 u64 64) u104 104),Z1844,Z1844⟩,Z2771⟩,⟨⟨Z190,Z4450,Z190,Z190⟩,⟨(R u29 Z1266 29),Z5608,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3009 60)⟩,⟨⟨Z406,Z4862,Z406,Z406⟩,⟨(R u29 Z1469 29),(R (R Z6458 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2309 45),(R (R Z7685 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3328⟩,⟨⟨(R u80 Z755 80),(R (R Z5127 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7815 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z5378,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1917 109),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2791⟩,⟨⟨Z266,(R (R Z4754 u14 14) u78 78),Z266,Z266⟩,⟨Z1328,Z5710,Z1328,Z1328⟩,⟨Z2180,(R Z7613 u108 108),Z2180,Z2180⟩,(R u60 Z3068 60)⟩,⟨⟨Z495,(R (R Z5063 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1491 93),(R Z6574 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7708 u92 92) u104 104) u119 119),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399⟩,⟨⟨Z894,(R (R Z5150 u14 14) u78 78),Z894,Z894⟩,⟨Z1752,(R (R Z7056 u24 24) u88 88),Z1752,Z1752⟩,(R u49 Z2591 49),Z3679⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4151 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),Z5432,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,(R (R Z7376 u64 64) u104 104),Z1968,Z1968⟩,(R (R (R Z2891 u88 88) u104 104) u119 119)⟩,⟨⟨Z308,Z4787,Z308,Z308⟩,⟨Z1368,Z5800,Z1368,Z1368⟩,⟨Z2213,(R (R (R Z7645 u24 24) u88 88) u108 108),Z2213,Z2213⟩,Z3196⟩,⟨⟨(R Z536 u12 12),(R (R Z5084 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7735,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩,⟨⟨Z931,(R (R Z5181 u14 14) u78 78),Z931,Z931⟩,⟨Z1789,(R Z7130 u108 108),Z1789,Z1789⟩,Z2661,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,Z5247,Z983,Z983⟩,⟨Z1829,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1829,Z1829⟩,Z2748⟩,⟨⟨(R Z167 u12 12),Z4236,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1170 u24 24),Z5544,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2047,(R Z7519 u92 92),Z2047,Z2047⟩,Z2982⟩,⟨⟨Z357,Z4836,Z357,Z357⟩,⟨(R Z1411 u92 92),(R Z6250 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u60 Z2259 60),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5110 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6889 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),(R (R Z7778 u108 108) u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z5330,Z1018,Z1018⟩,⟨Z1860,(R Z7275 u108 108),Z1860,Z1860⟩,Z2775⟩,⟨⟨(R u65 Z226 65),Z4546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5645,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R Z7579 u92 92),Z2133,Z2133⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z440 65),Z4874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R (R Z6474 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z7690 u92 92) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5132 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6978 u24 24) u88 88) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4126 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5398,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R Z7341 u24 24) u88 88),Z1934,Z1934⟩,Z2840⟩,⟨⟨Z285,(R (R Z4758 u14 14) u78 78),Z285,Z285⟩,⟨Z1342,Z5721,Z1342,Z1342⟩,⟨(R Z2185 u108 108),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z505,(R (R Z5068 u14 14) u78 78),Z505,Z505⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6630 u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2361 109),(R (R Z7715 u92 92) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3424⟩,⟨⟨Z907,(R (R Z5155 u14 14) u78 78),Z907,Z907⟩,⟨Z1756,(R (R Z7083 u24 24) u88 88),Z1756,Z1756⟩,(R u113 Z2615 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4162 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5464,Z1131,Z1131⟩,⟨(R Z1973 u104 104),(R Z7380 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z329,Z4800,Z329,Z329⟩,⟨Z1380,Z5864,Z1380,Z1380⟩,⟨Z2230,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2230,Z2230⟩,(R Z3205 u125 125)⟩,⟨⟨(R u76 Z542 76),(R (R Z5090 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z7742 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩,⟨⟨Z936,Z5196,Z936,Z936⟩,⟨(R u103 Z1798 103),(R (R Z7176 u24 24) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2670,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z5271,Z988,Z988⟩,⟨Z1833,(R Z7242 u92 92),Z1833,Z1833⟩,Z2757⟩,⟨⟨(R u76 Z178 76),Z4278,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1195 u88 88),Z5588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2051 u39 39),Z7533,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2992⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4843,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1418,(R Z6406 u92 92),Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R (R (R Z7674 u24 24) u88 88) u119 119),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5116 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6920 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7797 u104 104) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3979 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5347,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7308 u24 24) u88 88),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2779⟩,⟨⟨Z244,Z4650,Z244,Z244⟩,⟨Z1304,Z5658,Z1304,Z1304⟩,⟨Z2152,(R Z7583 u92 92),Z2152,Z2152⟩,(R u60 Z3054 60)⟩,⟨⟨Z455,Z4896,Z455,Z455⟩,⟨(R u29 Z1477 29),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7695 u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3353⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5138 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1730,(R (R Z6984 u92 92) u104 104),Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z7830 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z4137 u14 14) u78 78),Z88,Z88⟩,⟨Z1091,Z5413,Z1091,Z1091⟩,⟨Z1943,(R Z7347 u92 92),Z1943,Z1943⟩,Z2852⟩,⟨⟨(R Z294 u78 78),(R (R Z4763 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,Z5736,Z1353,Z1353⟩,⟨Z2189,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2189,Z2189⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z525,(R (R Z5074 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1504 29),(R (R Z6752 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R Z7720 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨Z922,(R (R Z5161 u14 14) u78 78),Z922,Z922⟩,⟨Z1760,(R (R (R Z7111 u24 24) u88 88) u108 108),Z1760,Z1760⟩,Z2628,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4169 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5501,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z7502 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z335 103),Z4809,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1384,Z6006,Z1384,Z1384⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7657 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u76 Z546 76),(R (R Z5095 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),(R Z6847 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z7749 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3530⟩,⟨⟨Z957,Z5204,Z957,Z957⟩,⟨Z1815,(R (R Z7215 u24 24) u88 88),Z1815,Z1815⟩,Z2677,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z5296,Z993,Z993⟩,⟨Z1837,(R Z7258 u108 108),Z1837,Z1837⟩,Z2764⟩,⟨⟨(R u76 Z184 76),Z4370,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5598,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u45 Z2084 45),(R (R Z7568 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u80 Z381 80),Z4852,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1426 60),(R (R (R Z6449 u24 24) u88 88) u92 92),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R (R (R Z7678 u24 24) u88 88) u119 119),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R (R Z5121 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6959 u24 24) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z7801 u104 104) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5358,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z7326,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783⟩,⟨⟨Z257,Z4704,Z257,Z257⟩,⟨Z1321,Z5689,Z1321,Z1321⟩,⟨Z2159,Z7599,Z2159,Z2159⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5059 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R (R Z6506 u92 92) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z7702 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5143 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R (R Z7009 u104 104) u108 108),Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z7847 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4143 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5422,Z1114,Z1114⟩,⟨Z1950,(R Z7363 u108 108),Z1950,Z1950⟩,Z2877⟩,⟨⟨(R Z298 u78 78),Z4774,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),Z5759,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,(R (R (R Z7641 u24 24) u88 88) u92 92),Z2209,Z2209⟩,(R Z3181 u64 64)⟩,⟨⟨Z531,(R (R Z5078 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1527 93),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),(R (R Z7726 u64 64) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3467⟩,⟨⟨Z927,(R (R Z5174 u14 14) u78 78),Z927,Z927⟩,⟨Z1765,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1765,Z1765⟩,(R u60 Z2646 60),Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4175 u14 14) u78 78),Z141,Z141⟩,⟨Z1146,Z5525,Z1146,Z1146⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R Z7506 u24 24) u88 88),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,Z2953⟩,⟨⟨(R u103 Z342 103),Z4817,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1402,(R Z6058 u92 92),Z1402,Z1402⟩,⟨Z2243,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2243,Z2243⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z554,(R (R Z5100 u14 14) u78 78),Z554,Z554⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6855 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2511 113),Z7754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536⟩,⟨⟨Z967,Z5213,Z967,Z967⟩,⟨Z1821,(R (R (R Z7227 u24 24) u88 88) u92 92),Z1821,Z1821⟩,(R u49 Z2682 49),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z5240,Z979,Z979⟩,⟨Z1826,(R (R Z7232 u24 24) u88 88),Z1826,Z1826⟩,Z2738⟩,⟨⟨Z164,Z4199,Z164,Z164⟩,⟨Z1164,Z5537,Z1164,Z1164⟩,⟨Z2044,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2044,Z2044⟩,Z2965⟩,⟨⟨Z347,Z4829,Z347,Z347⟩,⟨(R Z1408 u92 92),(R (R Z6186 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2253,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2253,Z2253⟩,(R u127 Z3294 127)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5106 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6863 u108 108),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2516 113),(R Z7774 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z5322,Z1004,Z1004⟩,⟨Z1847,(R Z7272 u108 108),Z1847,Z1847⟩,Z2772⟩,⟨⟨Z194,Z4475,Z194,Z194⟩,⟨(R u29 Z1267 29),Z5623,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u1 Z408 1),Z4864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3333⟩,⟨⟨(R Z776 u111 111),(R (R Z5128 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1057 29),Z5383,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,(R (R (R Z7336 u24 24) u88 88) u108 108),Z1924,Z1924⟩,Z2794⟩,⟨⟨Z276,(R (R Z4755 u14 14) u78 78),Z276,Z276⟩,⟨Z1329,Z5711,Z1329,Z1329⟩,⟨Z2182,(R Z7615 u108 108),Z2182,Z2182⟩,(R u60 Z3072 60)⟩,⟨⟨(R u76 Z499 76),(R (R Z5064 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z6578,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z7709 u92 92) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3413⟩,⟨⟨Z900,(R (R Z5151 u14 14) u78 78),Z900,Z900⟩,⟨Z1753,Z7059,Z1753,Z1753⟩,(R u113 Z2603 113),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4154 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),Z5441,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,(R Z7377 u108 108),Z1969,Z1969⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z314,Z4792,Z314,Z314⟩,⟨Z1369,Z5809,Z1369,Z1369⟩,⟨Z2214,(R (R Z7646 u24 24) u88 88),Z2214,Z2214⟩,Z3197⟩,⟨⟨(R Z537 u12 12),(R (R Z5086 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7738,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3496⟩,⟨⟨Z932,(R (R Z5183 u14 14) u78 78),Z932,Z932⟩,⟨(R Z1791 u39 39),(R (R Z7154 u108 108) u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2664,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z5252,Z984,Z984⟩,⟨Z1830,(R Z7238 u92 92),Z1830,Z1830⟩,Z2749⟩,⟨⟨(R u76 Z172 76),Z4246,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1172 u24 24),Z5552,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,(R (R Z7521 u64 64) u92 92),Z2048,Z2048⟩,Z2989⟩,⟨⟨Z360,Z4839,Z360,Z360⟩,⟨Z1414,Z6350,Z1414,Z1414⟩,⟨(R Z2264 u12 12),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3304⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5111 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6905 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7779 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z5335,Z1019,Z1019⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7277 u64 64) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2776⟩,⟨⟨(R u65 Z227 65),Z4562,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5653,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z7580 u92 92) u104 104),Z2136,Z2136⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z441 65),Z4883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z6478 u24 24) u88 88) u119 119),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z7692 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5133 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1712,(R (R Z6979 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7823 u108 108) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4130 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5399,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z7343 u92 92),Z1936,Z1936⟩,Z2841⟩,⟨⟨Z286,(R (R Z4759 u14 14) u78 78),Z286,Z286⟩,⟨Z1350,Z5723,Z1350,Z1350⟩,⟨(R Z2186 u108 108),(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5069 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1500,(R (R Z6651 u64 64) u108 108),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z7716 u92 92) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3427⟩,⟨⟨Z908,(R (R Z5158 u14 14) u78 78),Z908,Z908⟩,⟨Z1757,(R (R Z7095 u24 24) u88 88),Z1757,Z1757⟩,(R u113 Z2616 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4163 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z5476,Z1138,Z1138⟩,⟨(R Z1974 u104 104),(R (R Z7489 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z330 103),Z4802,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1381,(R (R Z5982 u24 24) u88 88),Z1381,Z1381⟩,⟨Z2231,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2231,Z2231⟩,(R Z3206 u125 125)⟩,⟨⟨(R u76 Z543 76),(R (R Z5091 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1555 29),(R Z6840 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R Z7745 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3506⟩,⟨⟨Z941,Z5197,Z941,Z941⟩,⟨Z1800,(R Z7180 u104 104),Z1800,Z1800⟩,Z2673,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5278,Z989,Z989⟩,⟨Z1834,(R Z7245 u92 92),Z1834,Z1834⟩,Z2759⟩,⟨⟨Z179,Z4306,Z179,Z179⟩,⟨(R (R Z1196 u88 88) u119 119),Z5589,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R Z2052 u39 39),(R Z7549 u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4847,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),Z6410,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5117 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6947 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7798 u104 104) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3980 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5350,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7320 u24 24) u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2780⟩,⟨⟨Z247,Z4652,Z247,Z247⟩,⟨Z1307,Z5659,Z1307,Z1307⟩,⟨Z2156,(R Z7585 u92 92),Z2156,Z2156⟩,(R u60 Z3055 60)⟩,⟨⟨Z459,Z4899,Z459,Z459⟩,⟨(R u29 Z1483 29),(R Z6494 u92 92),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z7696 u64 64) u92 92),Z2329,Z2329⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5139 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R Z6987 u92 92),Z1734,Z1734⟩,⟨Z2574,(R (R Z7831 u64 64) u108 108),Z2574,Z2574⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4138 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5419,Z1095,Z1095⟩,⟨Z1945,(R Z7350 u92 92),Z1945,Z1945⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z4764 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1354 u92 92),Z5739,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2197,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2197,Z2197⟩,Z3158⟩,⟨⟨Z528,(R (R Z5075 u14 14) u78 78),Z528,Z528⟩,⟨(R u29 Z1505 29),(R Z6763 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z7721 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463⟩,⟨⟨Z923,(R (R Z5163 u14 14) u78 78),Z923,Z923⟩,⟨Z1761,(R (R Z7112 u24 24) u88 88),Z1761,Z1761⟩,(R u60 Z2633 60),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4170 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5516,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R Z7503 u24 24) u88 88),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z336 103),Z4811,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1385,(R (R Z6053 u24 24) u88 88),Z1385,Z1385⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7658 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u76 Z547 76),(R (R Z5096 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1567 29),(R Z6848 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z7750 u108 108) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z959,Z5210,Z959,Z959⟩,⟨Z1818,(R Z7219 u104 104),Z1818,Z1818⟩,(R Z2678 u124 124),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,Z5298,Z997,Z997⟩,⟨Z1838,Z7259,Z1838,Z1838⟩,Z2768⟩,⟨⟨(R u76 Z185 76),Z4377,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1200 u119 119),Z5601,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u45 Z2090 45),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2997⟩,⟨⟨(R u80 Z384 80),Z4857,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u60 Z1428 60),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3323⟩,⟨⟨(R Z747 u16 16),(R (R Z5122 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6963 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5366,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2784⟩,⟨⟨Z259,(R (R Z4751 u14 14) u78 78),Z259,Z259⟩,⟨Z1322,Z5691,Z1322,Z1322⟩,⟨Z2170,(R (R Z7605 u104 104) u108 108),Z2170,Z2170⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z483 u12 12),(R (R Z5060 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z6534,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z7705 u92 92) u104 104) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5144 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z7011 u104 104),Z1749,Z1749⟩,(R u49 Z2587 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4145 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),Z5424,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1956,Z7364,Z1956,Z1956⟩,(R (R Z2887 u104 104) u119 119)⟩,⟨⟨(R Z299 u78 78),Z4777,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,Z5768,Z1358,Z1358⟩,⟨Z2210,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2210,Z2210⟩,(R Z3182 u64 64)⟩,⟨⟨Z532,(R (R Z5081 u14 14) u78 78),Z532,Z532⟩,⟨(R u93 Z1528 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2457 u16 16),(R Z7730 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨Z928,(R (R Z5176 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1786 u39 39),(R Z7118 u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u60 Z2648 60),Z3735⟩⟩,⟨⟨⟨Z148,(R (R Z4182 u14 14) u78 78),Z148,Z148⟩,⟨(R Z1147 u88 88),Z5526,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z7507 u24 24) u88 88),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u60 Z2958 60)⟩,⟨⟨Z343,Z4819,Z343,Z343⟩,⟨Z1403,Z6118,Z1403,Z1403⟩,⟨(R u60 Z2245 60),(R (R (R (R Z7663 u24 24) u88 88) u104 104) u119 119),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z555,(R (R Z5102 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1590 93),(R (R Z6856 u104 104) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z7756,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3538⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨Z1822,(R (R Z7228 u24 24) u88 88),Z1822,Z1822⟩,(R u113 Z2713 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨Z1827,(R (R Z7233 u24 24) u88 88),Z1827,Z1827⟩,Z2746⟩,⟨⟨(R Z165 u12 12),Z4202,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5538,Z1167,Z1167⟩,⟨Z2045,(R Z7512 u92 92),Z2045,Z2045⟩,Z2978⟩,⟨⟨Z353,Z4831,Z353,Z353⟩,⟨(R Z1409 u92 92),(R Z6190 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 Z2254 60),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z5108 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6868 u64 64) u108 108),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2517 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1005,Z5323,Z1005,Z1005⟩,⟨Z1848,(R Z7273 u108 108),Z1848,Z1848⟩,Z2773⟩,⟨⟨(R u1 Z195 1),Z4490,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u1 Z420 1),Z4866,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1471 29),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R Z7688 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5129 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6976 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7820 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4122 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5385,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,(R (R Z7337 u24 24) u88 88),Z1925,Z1925⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z277,(R (R Z4756 u14 14) u78 78),Z277,Z277⟩,⟨Z1330,Z5718,Z1330,Z1330⟩,⟨(R Z2183 u108 108),(R Z7619 u119 119),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u76 Z500 76),(R (R Z5066 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),(R (R Z6602 u104 104) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7711 u64 64) u92 92) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3417⟩,⟨⟨Z901,(R (R Z5152 u14 14) u78 78),Z901,Z901⟩,⟨Z1754,(R Z7061 u108 108),Z1754,Z1754⟩,(R u113 Z2604 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4155 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5443,Z1127,Z1127⟩,⟨(R Z1971 u104 104),(R Z7378 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2916⟩,⟨⟨Z317,Z4797,Z317,Z317⟩,⟨Z1370,Z5845,Z1370,Z1370⟩,⟨Z2215,(R (R Z7649 u24 24) u88 88),Z2215,Z2215⟩,Z3198⟩,⟨⟨(R u76 Z539 76),(R (R Z5088 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1552 u78 78),(R (R (R Z6825 u24 24) u88 88) u119 119),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2477 80),(R Z7740 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3498⟩,⟨⟨Z933,(R (R Z5185 u14 14) u78 78),Z933,Z933⟩,⟨(R u103 Z1796 103),(R (R Z7157 u64 64) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2666,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,Z5253,Z985,Z985⟩,⟨Z1831,(R (R Z7240 u92 92) u104 104),Z1831,Z1831⟩,Z2750⟩,⟨⟨(R u76 Z175 76),Z4254,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1186,Z5566,Z1186,Z1186⟩,⟨Z2049,(R Z7524 u108 108),Z2049,Z2049⟩,Z2990⟩,⟨⟨Z366,Z4840,Z366,Z366⟩,⟨Z1415,(R (R Z6354 u24 24) u88 88),Z1415,Z1415⟩,⟨(R u45 Z2297 45),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3305⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5113 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6909 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,(R (R Z7781 u64 64) u108 108),Z2522,Z2522⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5336,Z1025,Z1025⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7282 u64 64),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2777⟩,⟨⟨(R u65 Z232 65),Z4563,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5656,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R (R Z7581 u92 92) u108 108),Z2150,Z2150⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z446 65),Z4884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z6482 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R (R Z7693 u92 92) u119 119),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5134 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1723,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7824 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4131 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5401,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R (R Z7345 u92 92) u104 104),Z1937,Z1937⟩,Z2843⟩,⟨⟨Z289,(R (R Z4761 u14 14) u78 78),Z289,Z289⟩,⟨Z1351,Z5732,Z1351,Z1351⟩,⟨Z2187,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z2187,Z2187⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z512,(R (R Z5071 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1501 29),(R (R Z6719 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),(R Z7718 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3428⟩,⟨⟨Z920,(R (R Z5159 u14 14) u78 78),Z920,Z920⟩,⟨Z1758,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1758,Z1758⟩,(R u113 Z2617 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4166 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z5479,Z1139,Z1139⟩,⟨Z1975,Z7498,Z1975,Z1975⟩,(R u113 Z2933 113)⟩,⟨⟨Z332,Z4803,Z332,Z332⟩,⟨Z1382,(R Z5998 u104 104),Z1382,Z1382⟩,⟨Z2235,(R (R Z7654 u24 24) u88 88),Z2235,Z2235⟩,(R Z3207 u125 125)⟩,⟨⟨(R u76 Z544 76),(R (R Z5092 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1556 29),(R Z6841 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨Z953,Z5198,Z953,Z953⟩,⟨(R u103 Z1808 103),(R (R Z7203 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2675 u124 124),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z5283,Z991,Z991⟩,⟨Z1835,(R Z7249 u104 104),Z1835,Z1835⟩,Z2762⟩,⟨⟨(R u76 Z181 76),Z4334,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1197 u88 88) u119 119),Z5593,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R Z2055 u39 39),Z7554,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4849,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1422 60),Z6414,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2301 45),(R (R Z7676 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3319⟩,⟨⟨Z724,(R (R Z5118 u14 14) u78 78),Z724,Z724⟩,⟨(R u80 Z1642 80),(R Z6948 u92 92),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),(R (R (R Z7799 u104 104) u108 108) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z5354,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R Z7321 u92 92),Z1871,Z1871⟩,Z2781⟩,⟨⟨Z250,Z4656,Z250,Z250⟩,⟨Z1309,Z5661,Z1309,Z1309⟩,⟨Z2157,(R Z7590 u108 108),Z2157,Z2157⟩,(R u60 Z3056 60)⟩,⟨⟨Z469,(R (R Z5057 u14 14) u78 78),Z469,Z469⟩,⟨(R u93 Z1484 93),(R Z6498 u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R (R Z7698 u92 92) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5141 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R Z6994 u108 108),Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z7840,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4139 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,Z5420,Z1101,Z1101⟩,⟨Z1947,(R Z7355 u108 108),Z1947,Z1947⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z296,(R (R Z4766 u14 14) u78 78),Z296,Z296⟩,⟨(R Z1355 u92 92),Z5741,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2198,(R (R (R (R Z7639 u24 24) u88 88) u92 92) u119 119),Z2198,Z2198⟩,(R Z3179 u64 64)⟩,⟨⟨Z529,(R (R Z5076 u14 14) u78 78),Z529,Z529⟩,⟨(R u29 Z1507 29),(R (R Z6794 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R (R Z7723 u92 92) u119 119),Z2435,Z2435⟩,Z3464⟩,⟨⟨Z924,(R (R Z5172 u14 14) u78 78),Z924,Z924⟩,⟨Z1762,(R (R Z7115 u24 24) u88 88),Z1762,Z1762⟩,(R u60 Z2639 60),Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4171 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5521,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R Z7504 u24 24) u88 88) u104 104),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z2946⟩,⟨⟨Z340,Z4814,Z340,Z340⟩,⟨Z1400,(R (R Z6054 u24 24) u88 88),Z1400,Z1400⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩,⟨⟨(R u76 Z548 76),(R (R Z5097 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1580 93),(R Z6849 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z7751 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3533⟩,⟨⟨Z960,Z5211,Z960,Z960⟩,⟨Z1819,(R Z7220 u108 108),Z1819,Z1819⟩,(R Z2679 u124 124),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,Z5301,Z998,Z998⟩,⟨Z1839,(R (R Z7265 u104 104) u108 108),Z1839,Z1839⟩,Z2769⟩,⟨⟨Z186,Z4427,Z186,Z186⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u80 Z390 80),Z4859,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u60 Z1431 60),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2305 45),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),(R (R Z5123 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7803 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5368,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7333 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2785⟩,⟨⟨Z260,(R (R Z4752 u14 14) u78 78),Z260,Z260⟩,⟨Z1323,Z5700,Z1323,Z1323⟩,⟨Z2171,(R Z7607 u104 104),Z2171,Z2171⟩,(R u60 Z3066 60)⟩,⟨⟨(R u76 Z488 76),(R (R Z5061 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),(R Z6542 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R (R Z7706 u92 92) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5146 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z7017 u108 108),Z1750,Z1750⟩,(R u49 Z2588 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4146 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),Z5425,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1957,(R (R Z7370 u104 104) u108 108),Z1957,Z1957⟩,(R (R (R Z2889 u88 88) u104 104) u119 119)⟩,⟨⟨Z300,Z4782,Z300,Z300⟩,⟨(R Z1359 u92 92),Z5769,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2211,(R (R Z7643 u24 24) u88 88),Z2211,Z2211⟩,Z3183⟩,⟨⟨(R Z534 u12 12),(R (R Z5082 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z6820 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7733 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z929,(R (R Z5178 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1787 u39 39),(R (R Z7120 u92 92) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2651,Z3739⟩⟩,⟨⟨⟨Z160,(R (R Z4183 u14 14) u78 78),Z160,Z160⟩,⟨Z1148,Z5527,Z1148,Z1148⟩,⟨Z2041,(R (R (R Z7508 u24 24) u88 88) u119 119),Z2041,Z2041⟩,(R u60 Z2959 60)⟩,⟨⟨(R u103 Z344 103),Z4824,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1404,(R (R Z6122 u24 24) u88 88),Z1404,Z1404⟩,⟨Z2247,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2247,Z2247⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩,⟨⟨Z557,(R (R Z5103 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z6857 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R (R Z7769 u104 104) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨Z969,Z5229,Z969,Z969⟩,⟨Z1823,(R (R Z7229 u24 24) u88 88),Z1823,Z1823⟩,(R u113 Z2714 113),Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32291 ok32291)
