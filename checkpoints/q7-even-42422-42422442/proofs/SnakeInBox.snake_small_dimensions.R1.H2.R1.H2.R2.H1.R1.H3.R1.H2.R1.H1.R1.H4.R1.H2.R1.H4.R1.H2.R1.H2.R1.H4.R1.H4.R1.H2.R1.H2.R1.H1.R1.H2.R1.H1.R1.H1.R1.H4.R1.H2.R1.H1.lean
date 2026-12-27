import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 352291) (lf 6715371531134182948888) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 108862791794726) (lf 1843421) (lf 1843421))) (node (node (lf 10268778631) (lf 3391821) (lf 10268778631) (lf 10268778631)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564335815) (lf 8855446067257749012544) (lf 14564335815) (lf 14564335815)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 6641602572536254922782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 8781623070961850581072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 105564055650368) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 819747496393097256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 118756785979406) (lf 119311441748167) (lf 119311441748167)) (lf 16443547829))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 7895990173451506008088) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 131953073193006) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 108863999754296) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766020804) (lf 1008922871206674510) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449927719) (lf 130854232637496) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 10940022812) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 7527082316872943042590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 91268860657676) (lf 1728595) (lf 1728595)) (lf 62129856929839)) (node (node (lf 48929945329673) (lf 13691805772) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542185) (lf 963862685006020648) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1112522164304265398))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 8265006119719660945432) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 8265096207105371308084) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 135253218738246) (lf 15101272273) (lf 15101272273))) (node (node (lf 774704907278172292) (lf 3342691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 130857453863016) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 783720904101576748) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 112160789856286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 129751768203276) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946257)) (node (node (lf 119309428007049) (lf 14362001443) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703145) (lf 810742496161595436) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441764505) (lf 108861718052886) (lf 119311441764505) (lf 119311441764505)) (lf 2007277))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 8265105198911463276568) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295801989) (lf 117659958689846) (lf 14295801989) (lf 14295801989)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3252619) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328850567594819598) (lf 116558702215196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 1114120) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 8781623057767711047736) (lf 15906726059) (lf 15906726059))) (node (node (lf 84022336846697872777953286) (lf 11678277678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 7895981175048344272936) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 101164599672846) (lf 134704470204565) (lf 134704470204565)) (lf 16443662547)) (node (node (lf 120958896808084) (lf 702645109988229144) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 9076626829067826954262) (lf 1827037) (lf 1827037)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7895963151853741735960) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 8265060175009817395246) (lf 1548469) (lf 1548469)) (node (lf 14832803997) (lf 134151559610406) (lf 14832803997) (lf 14832803997))) (node (node (lf 11342520453) (lf 3408207) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 756690504540028956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564253833) (lf 963882476215320652) (lf 14564253833) (lf 14564253833)) (node (lf 15906676901) (lf 130853024677926) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 10939990040) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 135249057988616) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 9076843033735778336848) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551489900690) (lf 1008911876090257472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 100066832859176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 7969885230639977381902) (lf 119311441649815) (lf 119311441649815)) (lf 7986896983))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 100067638165556) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 130854232637496) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1946263557) (lf 3473755) (lf 1946263557) (lf 1946263557)) (node (lf 1417261) (lf 810733700068573212) (lf 1417261) (lf 1417261)) (node (lf 1044953874766020744) (lf 1080981565829988430) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 108203214782563847118569510) (lf 118760544075846) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117108257235091) (lf 783715955963707422) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 8855247890182446678046) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 108861046964236) (lf 14430150867) (lf 14430150867)) (lf 13503521126143666995246)) (node (node (lf 10330573011789929414664) (lf 131952334995534) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639465) (lf 7896161319033439420456) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 101165002326036) (lf 5973401685) (lf 5973401685)) (lf 7986815065))) (node (node (node (lf 11074183301) (lf 3522863) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 7896125281440327368728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 130855843250256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707908) (lf 3228009) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877763674276) (lf 7896125283639350624284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 78074452492296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040680) (lf 135255903092846) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7822230220957885309074) (lf 1008900885470511148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 10603839518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 8707800028486463782924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1657386792662138960)) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084382990303170461848) (lf 7084369473998944649260) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101272277) (lf 129752439291926) (lf 15101272277) (lf 15101272277)) (lf 134156258083004))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 123155503644696) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664488512300269574) (lf 7822338327135587500096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 118758262374436) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3449251) (lf 95668115988614) (lf 95668115988614)) (node (lf 131404458746023) (lf 131951865233436) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 878307492533633076) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 6715398561528040243240) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 118756785979406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16309182643)) (node (node (lf 1288063580368977934) (lf 8855139800492854706200) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564843) (lf 11543363628) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 7969930271034297679894) (lf 1827019) (lf 1827019)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 7527046284777389129752) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1080959575597367342) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1704016) (lf 1826911) (lf 1826911))) (node (node (lf 9814001136676590682123) (lf 3178833) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1400875) (lf 8855193845887406506012) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 8265096220299510841420) (lf 14027366537) (lf 14027366537)) (node (lf 9003074085041038983332) (lf 7969885243834116915238) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46730922074131) (lf 878294296783290396) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 6715398556030482104350) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 8781623031379431981064) (lf 6510223437) (lf 6510223437)) (node (lf 16175177901) (lf 9076897081329353392216) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8265006128515753967656) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 8781623034677966864398) (lf 135804116164759) (lf 135804116164759)) (lf 7986667575))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 105565196386356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 114362363281476) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 98966515908636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 16107044942) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 127557308317776) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 10603487262) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 8855256897381701435422) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (lf 131957436268774)) (node (node (lf 84122774184073) (lf 1335374) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 8855401018067335692328) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 8560181044298291658772) (lf 5973401625) (lf 5973401625)) (lf 7852597305))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 954846689524039704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 8265006136212335362102) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 129756868477016) (lf 1876163) (lf 1876163))) (node (node (lf 2080497671) (lf 3162479) (lf 2080497671) (lf 2080497671)) (node (lf 1062952877763625100) (lf 954848888547295260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 8707755016679445807160) (lf 16175145189) (lf 16175145189))) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 8855401012569777553438) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 82472901722126) (lf 117112149942421) (lf 117112149942421)) (lf 16175194345)) (node (node (lf 1279055281468375052) (lf 16107044931) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 864792845495894168) (lf 8855256905078282829868) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627905638552) (lf 90170020102166) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 16175079617))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 6641539521041959993372) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 1008911876090347584) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 7305739405685070168100) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435924489) (lf 3219847) (lf 5435924489) (lf 5435924489)) (node (lf 1071961176664260774) (lf 7084306415907579953182) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 7969732104954111623176) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 8560262136579375169606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834823) (lf 13087703092) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 6715425583125804515368) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 134149948997646) (lf 65426915254343) (lf 65426915254343)) (lf 7852679221)) (node (node (lf 122606218043535) (lf 7526983234382605828120) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575925) (lf 116559775957036) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 101166076067876) (lf 6510321749) (lf 6510321749)) (lf 3293449)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 8855211858086892765208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 8855401021365870575662) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1949806) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 8264916049926136627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638143185) (lf 117661435084876) (lf 15638143185) (lf 15638143185)) (node (lf 7047274567) (lf 114361557975096) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190542357) (lf 89620667285532) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 8855220868584682405918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 81373255860236) (lf 15101206733) (lf 15101206733)) (lf 15906480301)) (node (node (lf 31337759301641) (lf 1080976068271767619) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 7822338313941447966760) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 1212436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805928259798))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 112162266251316) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321433) (lf 118760544075846) (lf 15101321433) (lf 15101321433))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 7822239228152575868956) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 127557845188696) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235077) (lf 878296496611885096) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025301) (lf 7822284265248361283614) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 108861046964236) (lf 46734814781461) (lf 46734814781461)) (lf 131957436235950)) (node (node (lf 119309428007063) (lf 963886881576763476) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 131952670539816) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 91269531746326) (lf 6510288921) (lf 6510288921)) (lf 1693418338862825528))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 10201186328) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 1080963973643878454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 130857453863016) (lf 1892547) (lf 1892547))) (node (node (lf 5301985295) (lf 3457393) (lf 5301985295) (lf 5301985295)) (node (lf 11142112669538808283150) (lf 10469621788) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960662733) (lf 82472499068936) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992019110461608) (lf 7969930289725995352120) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 30238650343447) (lf 954858789453594670) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 6641602578033813061672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 9076473702282449567758) (lf 119311307415701) (lf 119311307415701)) (lf 16175145169)) (node (node (lf 10478164998020038557708) (lf 6346382606463792283672) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 778323) (lf 118757322850326) (lf 778323) (lf 778323)) (lf 3219847))) (node (node (node (lf 1677795333) (lf 3162439) (lf 1677795333) (lf 1677795333)) (node (lf 128105521160359) (lf 7822131141761518780444) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027382981) (lf 8855392024062220468288) (lf 14027382981) (lf 14027382981)) (node (lf 7852564517) (lf 9002902910864219226148) (lf 7852564517) (lf 7852564517))) (node (node (lf 149538950201352) (lf 819744752580083736) (lf 149538950201352) (lf 149538950201352)) (node (lf 8781505959233624260750) (lf 7895963155152276619294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 107761266884616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 8781695123058330501190) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 12215148598) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 8264952085320225423400) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 101164599672846) (lf 47834326425623) (lf 47834326425623)) (lf 16443662549)) (node (node (lf 122058542669966) (lf 8264852997332330070040) (lf 122058542669966) (lf 122058542669966)) (node (lf 4094074909) (lf 131952938975276) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 127554355527716) (lf 6241820701) (lf 6241820701)) (lf 3457297))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 417827) (lf 7084306412609045069848) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 864786791201767470) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 114360350015526) (lf 15101304989) (lf 15101304989))) (node (node (lf 11342520455) (lf 3457357) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 6715371533333206204444) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638077639) (lf 123158187999296) (lf 15638077639) (lf 15638077639)) (node (lf 15638241445) (lf 118758396592166) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 963853888912908312) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 129751499767816) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 9002983999846767853648) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145159) (lf 963875879145463872) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 7896026211044618059816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 127552879132686) (lf 119311441748119) (lf 119311441748119)) (lf 16443416757))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 8264925054926368129048) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7084369478396991160372) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 114361557975096) (lf 14967038111) (lf 14967038111))) (node (node (lf 1946263563) (lf 3359067) (lf 1946263563) (lf 1946263563)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 972891882010476680) (lf 1080980466318344270) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7986798663) (lf 134152767569976) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 810734799580200990) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1146892) (lf 5839167571) (lf 5839167571)) (lf 62129856897103)) (node (node (lf 48932092846101) (lf 116559171977294) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 1008898681950814248) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 127553281785876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986913385))) (node (node (node (lf 10000375941) (lf 3506477) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 118761215164496) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918820095354028164) (lf 3424615) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884133) (lf 105563585773596) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 76974940848136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161895) (lf 135255500439656) (lf 7584161895) (lf 7584161895))) (node (node (lf 117110136283269) (lf 878307491996762156) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 954849988058923038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 130851279847436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913489)) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 7822230229749414133804) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272279) (lf 114359276273686) (lf 15101272279) (lf 15101272279)) (lf 2007229))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 8855401009271242670104) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 101166076067876) (lf 1990851) (lf 1990851))) (node (node (lf 86871016292486) (lf 3309943) (lf 86871016292486) (lf 86871016292486)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 101164197019656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 9002983986652628320312) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546404981246148614) (lf 11677491246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 8264916056523206393896) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 107761669537806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 120958896808076) (lf 7822122132363240767512) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548467) (lf 954857684640317484) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 7674737329858134196246) (lf 1810643) (lf 1810643)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 112161863598126) (lf 12684992669) (lf 12684992669)) (node (lf 1810637) (lf 1507384) (lf 1810637) (lf 1810637))) (node (node (lf 11342651529) (lf 3457359) (lf 11342651529) (lf 11342651529)) (node (lf 8560118005452542083208) (lf 7822176177757792567324) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15637995657) (lf 1008918473160114252) (lf 15637995657) (lf 15637995657)) (node (lf 16443547845) (lf 134151559610406) (lf 16443547845) (lf 16443547845))) (node (node (lf 945853788350218387) (lf 10201096216) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 7969822176946659196936) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823949) (lf 8707908156658962727000) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026202252887867526) (lf 1008913531800387648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 7527136365566029725736) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 9076689875064563744782) (lf 135804250415255) (lf 135804250415255)) (lf 7986896951))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 7896017195049270280216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144030826654) (lf 864790089736650804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332555800657) (lf 134152767569976) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3020136461) (lf 3318163) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766004360) (lf 14362001486) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040927463) (lf 127556637229126) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626131) (lf 878297595452440606) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 114358605185036) (lf 16309199059) (lf 16309199059)) (lf 13503516619794991923246)) (node (node (lf 10330573028832560988180) (lf 131948912164931) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 8265096200508301541416) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 118757188632596) (lf 48934106603545) (lf 48934106603545)) (lf 7986815033))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 8265060162915189489688) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 134154378182736) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 8265060165114212745244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 78074452492296) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 7305793459875714990136) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230218758660702340) (lf 11543085091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7896161313535881281566) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 8560262104693537964044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1657386792527921232)) (node (node (lf 972878684850667656) (lf 15033172035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992488) (lf 819749695416352812) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622493337) (lf 130851950936086) (lf 123709622493337) (lf 123709622493337)) (lf 1974497))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736546106338197510) (lf 8265060184905422045248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739465) (lf 3473785) (lf 1006739465) (lf 1006739465)) (node (lf 131403384938639) (lf 6346436652957855711262) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 130851011411976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 7969930296323065118788) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87421443301511) (lf 963869282075697204) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 783718699374067752) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 127552879132686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1108019665060905138)) (node (node (lf 1288081172555022350) (lf 85772107743256) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1466539) (lf 7896161321232462676012) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 9076734915458884042774) (lf 1728715) (lf 1728715)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 7822194189957278826520) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 11677581358) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1769560) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 92369446043676) (lf 3154485291) (lf 3154485291)) (node (lf 15638143173) (lf 116561923440716) (lf 15638143173) (lf 15638143173)) (node (lf 1892455) (lf 8560181054193896308774) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 774708756574732316) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 7084333437505344225310) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 78074720927756) (lf 7583965261) (lf 7583965261)) (lf 132507057627309)) (node (node (lf 13745439023113) (lf 13087801408) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 8855301938875533361192) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 9076770939857856561166) (lf 135804653068487) (lf 135804653068487)) (lf 13798700558169410289718))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 819738700300075032) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 918833285265195060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 118760409858116) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856059428) (lf 7084369465202851627036) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 8855401042256591503444) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 129756331606096) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339658901) (lf 10940039198) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859493557) (lf 100066161770526) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 90169349013516) (lf 16309182611) (lf 16309182611)) (lf 1080995317913796782)) (node (node (lf 101715094462613) (lf 639043) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825541145) (lf 117659019165736) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 8560226080294565445652) (lf 6510288981) (lf 6510288981)) (lf 7852466233))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1543577607) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 963853888912998424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 105565330604086) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 130856380121176) (lf 1876131) (lf 1876131))) (node (node (lf 3154239495) (lf 3211631) (lf 3154239495) (lf 3154239495)) (node (lf 1433647) (lf 963856087936253980) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8781316786604770230280) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 8781541992974418231352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17044108140563) (lf 819750800632234030) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258007) (lf 117658348077086) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319253) (lf 7305586271203111387150) (lf 134704470319253) (lf 134704470319253)) (lf 16175194321)) (node (node (lf 1279072873654419468) (lf 16107724912) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864792845361676440) (lf 100067101294636) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778333) (lf 91269531746326) (lf 778333) (lf 778333)) (lf 16107962560))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 7084261378811794538524) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 1080969471202017344) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 7969822192339821985828) (lf 7315693637) (lf 7315693637))) (node (node (lf 149534520999944) (lf 3416479) (lf 149534520999944) (lf 149534520999944)) (node (lf 1071952929991475342) (lf 7527028273677414498334) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 91268592222216) (lf 61028331806735) (lf 61028331806735)) (node (lf 59930162339885) (lf 8707836089169320017990) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118207768879239) (lf 100066497511478) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 7084360464600666636328) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 90169483231246) (lf 48934106488855) (lf 48934106488855)) (lf 64329148440629)) (node (node (lf 104464276177038) (lf 711652309242986520) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 108862657576996) (lf 6510321741) (lf 6510321741)) (lf 3391755)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 94568200896536) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 117659421818926) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1998964) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 14564335753) (lf 8855446073854818779212) (lf 14564335753) (lf 14564335753)) (node (lf 7047274535) (lf 118759604551736) (lf 7047274535) (lf 7047274535))) (node (node (lf 46730922074117) (lf 954870333855924252) (lf 46730922074117) (lf 46730922074117)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 7231790286609372577804) (lf 16174948557) (lf 16174948557)) (lf 8855504637150434525356)) (node (node (lf 48929945346057) (lf 1080976073842098252) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 7896125290236420390952) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 101165002326036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805928259766))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 7527136356769936703512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 1008905279020580916) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 127556637229126) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093893) (lf 3162467) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 100066027552796) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 8855446079352376918102) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 130856380121176) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 878297596123529256) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 8265006123018195828766) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 114358605185036) (lf 64327403610181) (lf 64327403610181)) (lf 131407344877742)) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 95669054717996) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438565912) (lf 1228822) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 1693418338862694456))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 7896161310237346398232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295867589) (lf 12214452278) (lf 14295867589) (lf 14295867589)) (node (lf 1892515) (lf 134155988795496) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328850567594852390) (lf 7896161312436369653788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323533) (lf 7305586267904576503816) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 8560226100085774745656) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 1008901984982138926) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 6715389554328785485864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 90169483231246) (lf 134704738771093) (lf 134704738771093)) (lf 1085498367919587536)) (node (node (lf 103914386137229) (lf 6420169582758764707864) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 918828887218683948) (lf 516139) (lf 516139)) (node (lf 778315) (lf 135249997512726) (lf 778315) (lf 778315)) (lf 3227907))) (node (node (node (lf 2751668233) (lf 3211591) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564253893) (lf 116561118134336) (lf 14564253893) (lf 14564253893)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549))) (node (node (lf 149538950184968) (lf 878307490654584856) (lf 149538950184968) (lf 149538950184968)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 108860778528776) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13429734148749316948012) (lf 9003056051943247773766) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 98967321215016) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 107761669537806) (lf 65426780905495) (lf 65426780905495)) (lf 16443662517)) (node (node (lf 999903581552427150) (lf 86871619387416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094009373) (lf 8264952088618760306734) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 134151425392676) (lf 6241755165) (lf 6241755165)) (lf 3490065))))) (node (node (node (node (node (lf 548871) (lf 3211543) (lf 548871) (lf 548871)) (node (lf 1351843) (lf 7527028270378879615000) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 118758396592166) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3490125) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 7084306414808068325404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027382921) (lf 131954281152576) (lf 14027382921) (lf 14027382921)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 130851011411976) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726061) (lf 9076770976141740277840) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 1008911876090232867) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8264961092519480180776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 130851414065166) (lf 122610110881991) (lf 122610110881991)) (lf 1103514964915290292))) (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 95667712540696) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 7527091336166825705524) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 118759604551736) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 3020005387) (lf 3391835) (lf 3020005387) (lf 3020005387)) (node (lf 15771984011) (lf 7084360458003596869660) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476048404616) (lf 14227767374) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7986798631) (lf 135252279214136) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 7822230222052832739358) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718215763) (lf 101164465455116) (lf 7718215763) (lf 7718215763)) (lf 62129856897071)) (node (node (lf 48932092846089) (lf 117660831105102) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 1080956277062484008) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 129752305074196) (lf 1777753) (lf 1777753)) (lf 7986913369))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 918817892102406168) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 876645) (lf 127557308317776) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 918820091125661724) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 76974940848136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161893) (lf 130857722298476) (lf 7584161893) (lf 7584161893))) (node (node (lf 6641530511650192507012) (lf 918828892922937388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 1008893184392675358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 134149814779916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722695761)) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 8264952087519248678956) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509721) (lf 118757322850326) (lf 123709622509721) (lf 123709622509721)) (lf 1941725))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 117657945423896) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 131953610063926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 107763145932836) (lf 1990819) (lf 1990819))) (node (node (lf 95667109314694) (lf 3408249) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 114358336749576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 9076770962947600744504) (lf 15772246187) (lf 15772246187))) (node (node (lf 87421443301523) (lf 13087653934) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 8855211866882985787432) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 108861181181966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880275)) (node (node (lf 990895282651824268) (lf 7895909108658213191704) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548459) (lf 1008900880974069804) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7969885235038023893014) (lf 1810635) (lf 1810635)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8855193843688383250456) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 954858784151945262) (lf 1548461) (lf 1548461)) (node (lf 14832738461) (lf 1605700) (lf 14832738461) (lf 14832738461))) (node (node (lf 756688309476966532) (lf 3490127) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044936279962468488) (lf 7895963154052764991516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564335813) (lf 13690847308) (lf 14564335813) (lf 14564335813)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965263) (lf 8781478916191355863048) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823917) (lf 9003056061838852423768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551489900678) (lf 12885426211) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 864783492666884136) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 7969930266636251168782) (lf 135804116164807) (lf 135804116164807)) (lf 7986798679))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 135252279214136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167620109) (lf 3375457) (lf 5167620109) (lf 5167620109)) (node (lf 59926403964965) (lf 8264952078723155656732) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1080987063388209230) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 135253218738246) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670547) (lf 89620801503262) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573461) (lf 7084369466302363254814) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 118756651761676) (lf 14295916691) (lf 14295916691)) (lf 132507192090799)) (node (node (lf 10330573028832560988168) (lf 131954482479182) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 116559507521576) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288983) (lf 7305739396888977145876) (lf 6510288983) (lf 6510288983)) (lf 7986683961))) (node (node (node (lf 13221798021) (lf 3375413) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 8855355973274968883224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 864791189248278582) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 135253889826896) (lf 1925349) (lf 1925349))) (node (node (lf 2080497675) (lf 3244397) (lf 2080497675) (lf 2080497675)) (node (lf 1062952877763674252) (lf 8855355975473992138780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323595) (lf 9076437670186895654920) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 7969885253729721565240) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822230220957683957892) (lf 11544059948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 8855392005370522796062) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 8781623033578455236620) (lf 119311307530389) (lf 119311307530389)) (lf 132507192107241)) (node (node (lf 972878684850651272) (lf 15033983072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 7822239236948668891180) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564368537) (lf 134150485868566) (lf 14564368537) (lf 14564368537)) (lf 1974465))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 6198817663272125448220) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027736550504384708614) (lf 112163071557696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 130852890460196) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435940877) (lf 3539321) (lf 5435940877) (lf 5435940877)) (node (lf 131404458745999) (lf 6420223629252828135454) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 134149546344456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930564993069) (lf 7969930297422576746566) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985504407) (lf 12080930868) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 8264925063722461151272) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 129751902421006) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007157)) (node (node (lf 1288081174635470870) (lf 6346391613663047041048) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 104466222563498) (lf 8265096202707324796972) (lf 104466222563498) (lf 104466222563498)) (node (lf 122060556353738) (lf 91270471270436) (lf 122060556353738) (lf 122060556353738)) (lf 3178761)))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 8855392014166615818286) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1900648) (lf 6510338127) (lf 6510338127))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 3020251147) (lf 6715389547731715719196) (lf 3020251147) (lf 3020251147)) (node (lf 14564237449) (lf 8265105227498765598796) (lf 14564237449) (lf 14564237449)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801122323) (lf 783715955829489692) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864357) (lf 7822203200455068467230) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 7969633027961332547596) (lf 7584096337) (lf 7584096337)) (lf 15906676941)) (node (node (lf 31337759301653) (lf 112155421147203) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 105564391079976) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 82473304375316) (lf 122609976533143) (lf 122609976533143)) (lf 135805995245751))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 7822239225953552613400) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 7822338320538517733428) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 134153572876356) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532857727317475340) (lf 7527091322972686172188) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 130855843250256) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525703317) (lf 10603749406) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 7527136360068471586846) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 91268860657676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1080995317913796782)) (node (node (lf 119307280507029) (lf 1597518) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 8855446054063609479208) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 8781623037976501747732) (lf 53332287332377) (lf 53332287332377)) (lf 7047159865))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1008889885857792024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 8265060179407863906358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 134154915053656) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3244399) (lf 3154370575) (lf 3154370575)) (node (lf 61026049810471) (lf 1008892084881047580) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 9002902921859335503928) (lf 15638241449) (lf 15638241449))) (node (node (lf 47830433718291) (lf 864786796906020910) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 7674521152677973508110) (lf 121510599237781) (lf 121510599237781)) (lf 16175177961)) (node (node (lf 1279072875734867988) (lf 5829873772398985314328) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 761939) (lf 7305658333195195957270) (lf 761939) (lf 761939)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 7526983236581629083676) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 12885540928) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 7969885242734605287460) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080049508360) (lf 3383707) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1071961176664260750) (lf 756691604051656734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197556295) (lf 7305658325498614562824) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144652) (lf 8781623065464292442182) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 118209782161559) (lf 963870381587324982) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7527082322370501181480) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 8781388847497343172622) (lf 65426915254295) (lf 65426915254295)) (lf 7852564533)) (node (node (lf 122056462221454) (lf 7822131139562495524888) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 114360215797796) (lf 6510321693) (lf 6510321693)) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 6641611576436974796824) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 2015350) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 15638077577) (lf 123158993305676) (lf 15638077577) (lf 15638077577)) (node (lf 7986864231) (lf 127555697705016) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801155093) (lf 1008895937198424092) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 6715425577628246376478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16175079633) (lf 82472767504396) (lf 16175079633) (lf 16175079633)) (lf 1957999)) (node (node (lf 48932092846103) (lf 13690830883) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655849) (lf 8265060171711282511912) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 107762072190996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135805928128694))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 864774696573861912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 1080962874132250676) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305049) (lf 129755660517446) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552835717) (lf 3195235) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 864776895597117468) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 135254426697816) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 11274616867) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 105563719991326) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 118756651761676) (lf 48933972254741) (lf 48933972254741)) (lf 1974385)) (node (node (lf 119307280490633) (lf 14227767363) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 7084360466799689891884) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509781) (lf 101165136543766) (lf 123709622509781) (lf 123709622509781)) (lf 1693418338057388088))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 8265096191712208519192) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 116560447045686) (lf 15369609413) (lf 15369609413)) (node (lf 1990891) (lf 134156391448686) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328842320922066958) (lf 8265096193911231774748) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306960629957) (lf 90169080578056) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 9002947957855609290808) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 1080971124630487086) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 7084324435803647606824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 91268994875406) (lf 134705007206597) (lf 134705007206597)) (lf 7986896947)) (node (node (lf 103364630315148) (lf 7084252369413516525592) (lf 103364630315148) (lf 103364630315148)) (node (lf 417835) (lf 7822338316140471222316) (lf 417835) (lf 417835)) (node (lf 680011) (lf 7305739397988488773654) (lf 680011) (lf 680011)) (lf 3293443))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 15637995717) (lf 8265105220901695832128) (lf 15637995717) (lf 15637995717)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 89620398850072) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8855193846986918133790) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 114358336749576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148748914294828) (lf 8560262142076933308496) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 100615985488007) (lf 13087719478) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7084369471799921393704) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 108861181181966) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 134706483601589)) (node (node (lf 303139) (lf 6346436649659320827928) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 98967723868206) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1359910) (lf 15101305045) (lf 15101305045)) (lf 3522833))))) (node (node (node (node (node (lf 548883) (lf 3375385) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 7822176175558769311768) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 1810645) (lf 127554489745446) (lf 1810645) (lf 1810645))) (node (node (lf 10268778629) (lf 3359055) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279962468516) (lf 7527028272577902870556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638143175) (lf 954875276826361932) (lf 15638143175) (lf 15638143175)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 10200834072) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 774706002561171486) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 134149546344456) (lf 5436465229) (lf 5436465229)) (node (lf 130307900154029) (lf 9003056057440805912656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7895918115861830975622) (lf 1008911880586788928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8855256902879259574312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 7674737325460087685134) (lf 122610110881943) (lf 122610110881943)) (lf 2023543))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 6715425574329711493144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 8264961099116549947444) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 127555697705016) (lf 1843297) (lf 1843297))) (node (node (lf 5167489035) (lf 3440987) (lf 5167489035) (lf 5167489035)) (node (lf 8633859947400709554314) (lf 7527082315773431414812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874094915720) (lf 1008923970718318670) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 6912794663) (lf 127556503011396) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190675) (lf 774708756708950046) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 8264952079822667284510) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 107761535320076) (lf 5704933395) (lf 5704933395)) (lf 62129856700463)) (node (node (lf 10330428896601853558792) (lf 123156241842254) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 11274928168) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 90169885884436) (lf 53332287348821) (lf 53332287348821)) (lf 7986913337))) (node (node (node (lf 13221601413) (lf 3506479) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 7822338305145354944536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 129756331606096) (lf 876647) (lf 876647))) (node (node (lf 918828892453707914) (lf 3211625) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846771849111306380) (lf 7822338307344378200092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 7969624018563054534664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161833) (lf 134156391448686) (lf 7584161833) (lf 7584161833))) (node (node (lf 7822122132367603810436) (lf 94568939372588) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 1080950779504345118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 7969930265536739541004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662171728)) (node (node (lf 972878684850667668) (lf 15033172003) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 98967589650476) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384921) (lf 127553416003606) (lf 14564384921) (lf 14564384921)) (lf 1941693))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 8855446045267516456984) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 918839882334961728) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 108862657576996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 3424633) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015105872015) (lf 123155772080156) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 118756383326216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 9076897063737167347768) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 94569274638376) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 114358739402766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 1302559) (lf 8264843990133075312664) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1080958476085739564) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 8560181045397803286550) (lf 1827027) (lf 1827027)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548445) (lf 1008901980485697582) (lf 1548445) (lf 1548445)) (node (lf 1810589) (lf 1622086) (lf 1810589) (lf 1810589))) (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 8264898035527627112476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638077637) (lf 7896161338824648720460) (lf 15638077637) (lf 15638077637)) (node (lf 15369543845) (lf 7305739406784581795878) (lf 15369543845) (lf 15369543845))) (node (node (lf 29138736029715) (lf 734173611149213724) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 7969930263337716285448) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 9076870059731589120088) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026205551422750854) (lf 12886237248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 7896071247040891846696) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 9076734911060837531662) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647))) (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 108864805060676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167751181) (lf 3408225) (lf 5167751181) (lf 5167751181)) (node (lf 59926403915789) (lf 8855247889082935050268) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 15033172046) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 118761215164496) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283283) (lf 107212987547678) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 8264961087021922041886) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 127552744914956) (lf 16309215443) (lf 16309215443)) (lf 132507192058031)) (node (node (lf 10330573028832560971784) (lf 639011) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543145) (lf 8265105207707556298792) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348761) (lf 8781478922788425629716) (lf 53332287348761) (lf 53332287348761)) (lf 7852597337))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 112160387203096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 127557845188696) (lf 1990885) (lf 1990885))) (node (node (lf 3154239499) (lf 3309933) (lf 3154239499) (lf 3154239499)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 81372987424776) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 8560181064089500958776) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230220957885309060) (lf 11543273516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 81373390077966) (lf 134704470319301) (lf 134704470319301)) (lf 16175194349)) (node (node (lf 1286173) (lf 16107044899) (lf 1286173) (lf 1286173)) (node (lf 833265998702641304) (lf 8264961094718503436332) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101272217) (lf 135249997512726) (lf 15101272217) (lf 15101272217)) (lf 1843393))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 6346391615862070296604) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821735768159698950) (lf 954868679756595264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435940873) (lf 3187075) (lf 5435940873) (lf 5435940873)) (node (lf 855780147877691534) (lf 6715371534432717832222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806791) (lf 90169080578056) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722662989) (lf 9076734941847163109446) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 95668786282536) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 130851414065166) (lf 1761367) (lf 1761367)) (lf 7852679253)) (node (node (lf 1288081174635470862) (lf 6641539518842936737816) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1343524) (lf 1810525) (lf 1810525)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 116559910174766) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 1933420) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 7181017131) (lf 7822194192156302082076) (lf 7181017131) (lf 7181017131)) (node (lf 15637979273) (lf 8855401037858544992332) (lf 15637979273) (lf 15637979273)) (node (lf 7986815079) (lf 108863999754296) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004497941) (lf 918823944650850332) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 8264925058224903012382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078771788) (lf 81373255860236) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 15906676909)) (node (node (lf 48929945346069) (lf 112163272900684) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 918826688195428392) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 90169885884436) (lf 135804116066455) (lf 135804116066455)) (lf 135805189939383))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 8264961083723387158552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028280) (lf 8265060178308352278580) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 114362497499206) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856059404) (lf 819740899323330588) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 123159530176596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 135253889826896) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 864777995108745246) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 101164465455116) (lf 1744981) (lf 1744981)) (lf 131957436268718)) (node (node (lf 101715094462601) (lf 963886874261880899) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 123156577386536) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973385241) (lf 90170020102166) (lf 5973385241) (lf 5973385241)) (lf 1693418338862825560))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1080947480969461784) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 112162400469046) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 135254426697816) (lf 1990887) (lf 1990887))) (node (node (lf 5301854223) (lf 3342703) (lf 5301854223) (lf 5301854223)) (node (lf 61026049777679) (lf 1080949679992717340) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 6124994647185017716744) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145129) (lf 9076689898154307928120) (lf 16175145129) (lf 16175145129))) (node (node (lf 17044108140551) (lf 107214061289518) (lf 17044108140551) (lf 17044108140551)) (node (lf 93694038668630720082395158) (lf 131951999451166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 7969669057857863204878) (lf 134704738771141) (lf 134704738771141)) (lf 16175177937)) (node (node (lf 1279072875734867980) (lf 6198808653873847435288) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 499755) (lf 8265006130714777223212) (lf 499755) (lf 499755)) (node (lf 761931) (lf 101165136543766) (lf 761931) (lf 761931)) (lf 3195139))) (node (node (node (lf 1677795335) (lf 3342661) (lf 1677795335) (lf 1677795335)) (node (lf 101716168335497) (lf 711654508266242076) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 8265096213702441074752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 8560181053094384680996) (lf 7852564549) (lf 7852564549))) (node (node (lf 149538950201356) (lf 810737553325326360) (lf 149538950201356) (lf 149538950201356)) (node (lf 1071961176664227982) (lf 7822176178857304195102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 101164197019656) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144620) (lf 9002983994349209714758) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615985488019) (lf 12214255651) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 7822230227550390878248) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 91268994875406) (lf 65426781003847) (lf 65426781003847)) (lf 7852433461)) (node (node (lf 122058542669974) (lf 7895918115857467949080) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 118758262374436) (lf 6241820749) (lf 6241820749)) (lf 3408145)))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 783709903281045528) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 107764488110136) (lf 15101321431) (lf 15101321431))) (node (node (lf 909820592747806859) (lf 3539287) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 15772000427) (lf 8264925057125391384604) (lf 15772000427) (lf 15772000427)) (node (lf 15638143113) (lf 131955086458956) (lf 15638143113) (lf 15638143113)) (node (lf 7449927751) (lf 129754720993336) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465157) (lf 1080953531236483100) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025196665124454420) (lf 7084360459103108497438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131956429430988) (lf 90169349013516) (lf 131956429430988) (lf 131956429430988)) (lf 62129856929871)) (node (node (lf 31337759285257) (lf 13690830915) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 112161460944936) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 114359142055956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805122822326))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 7822284261949826400280) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 12080234548) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 130855172161606) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 3309923) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 7822284264148849655836) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 131955757547606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 129757942218856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670533) (lf 11275624488) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 7822338308443889827870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 127552744914956) (lf 64327403610133) (lf 64327403610133)) (lf 62129856946281)) (node (node (lf 119309428007061) (lf 14228676692) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 7527082324569524437036) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384981) (lf 107762206408726) (lf 14564384981) (lf 14564384981)) (lf 1693417238545760312))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931077) (lf 8265105215404137693238) (lf 13758931077) (lf 13758931077)) (node (lf 1925315) (lf 135256305746036) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3162487) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594852366) (lf 8855392004271011168284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 91268592222216) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 9076734934150581715000) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 11677319203) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 7527046293573482151976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 1163278) (lf 121510330671253) (lf 121510330671253)) (lf 16577896691)) (node (node (lf 120956816359564) (lf 7526974227183351070744) (lf 120956816359564) (lf 120956816359564)) (node (lf 1414164371881738282) (lf 8265060173910305767468) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1558297154291384394) (lf 7969822184643240591382) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326211))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 6346436651858344083484) (lf 128105521160357) (lf 128105521160357)) (node (lf 13356277897) (lf 117660629778496) (lf 13356277897) (lf 13356277897)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422724115) (lf 107212584894488) (lf 3422724115) (lf 3422724115)) (node (lf 7717953587) (lf 92369580261406) (lf 7717953587) (lf 7717953587)) (node (lf 100949364644900102929432590) (lf 118756383326216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 8707836094666878156880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532423) (lf 918841539252813888) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7527091329569755938856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 114358739402766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443547861)) (node (node (lf 319523) (lf 6641584554839210524696) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p35493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421e20b8617202542161d3838f074228c2841c3b3075e28a2840d0811b4238940ca8dc4a10342046cd819d1b2942060d181971b7941fe0808144a0fb17f42e486429eab007405a8f54a0f714642ff84ec9083236c420507985260b7a83bc68f045d41d61be8371050d15462a885eca0e7024c060507187c23c1e31081f886cb0dac1b283ec84ab109c21482549e0710941bf4eff8202061a77ec50d0a2a144c6454edd9e023bf439f8efe9db702bc5654ed99db23c1c77e87b31db508560fe8033055e085276ccedd1e061ec476c4edd8f6a1ebc76e506f8ebe3e42836c101029541ae0a08342a0d3024c0725067812603823cfc09301891e763ce86570f3d3ac67598eb50e7e3ac27b5cf6b0bd9416e096905aa0cb081c35d8254a0c710847e55061888e17f42ff846490af23a442b505f8f2228e282ec4470d161194304856103c1416e30481e0a0b30b24168829d0185415e3cd879906fa166a82ac6210c85414e04980c2a0a314ac3b550038126038a761d0031d85413e104829d004d41363558730a0970d3c11d5049884210f2823c0190ccd3c46353846b888211aa773cee70f621ebc7724ee79dce1ed478850458882017c236504386060fb2820c2070d6e199a81fc1090b0614d281ec2770d6e019412847ef91e21fba81dc8311189224643c88908fdb23bc3f65039802e0074071503785360bba44bc8e9112d40d635586d8a06710542185031915e18c2473c3f508651f8e3f188e688ab10fc22a4d1b806600e468d487991de21e2817cdef1c2a09746fe502d83fa0852815c2070d6e199c00d8252a0530c9c1f65027887e19bc22a50258ec217b2811c101028d40860fb84290e6d407e25785f3098103260b7862303f5031e063800d01913d362138f4ca027404c318501d8c0a116c272501b883605640f65019883a036c0f750178efe1de433350158c66404e21a84c9916a22dc43544c38986175c26450118c36056c0f5900f8afe053e44e881e82930524007814ea01b081401f868d066e09f4116500b803a005c31180e28fb31fbc3ebc0090fb21f5a804c6e3096d401e04b84cf018911de0388476a00b22c4405c8e9101511de22485970d7211da761ceb91d3a1eb47615003a0063a6c3d58ebca0071ed43d48ea49fef015c70780531b7603c47088055009e11246fe86bd1fed15762ad85d08a9f153c2ae85eca003026417180e09fff19fc36c4ffd86160fb27fdc30307013c26025814a9dbf3c2476c8edb0f523b7a784cffb1dfa1eb47844ffb8f6a1eac7824ff98202062a7fbc48308ee385424085971c263fd63d48e1c9fe7111c102804d004d3fc629485ec9fdf0a6c163480191e2200243ac8ab10e920a647888289fdb0e344ff482f82060fb23f0c7e1105d3fae04d80e29fd31ad435e82f09f9f081c7e74fe7843a009a3f4c8250c661fa445c4fcf84a61ac435e84a690373f3c40d4fe589f23f8e3f288209fc31a2438d4fdf8dba1cc27eec6bb04a53f6e10382549fb304040c24fd78a32190a7eac6031e553f4e20584389fa318542fa84f90c66221e4438fcf91ea22b27e6c13f025a009a09cc1290272009a7e5c29b05e910e630484389f9318142b24fc78d723f1622484769f87112435e84769f83081c35e82549f7f17fc28c84e49f7b14a42b54fbb91ea221a466c8e11199214e3f488529f7323c44394fb78d7a094a44dc8f51135222e40888ae8fcb1f94445483d91e620f27dac6d7095522763f1889c9f6718347d8c40103c53ebe43a88ab10593eb630584ea9f570ffc7c048a190e623c44504f2d8c1a3cb27d4c85111d2204a7d3c16f03953e8e3078fa29f4b21cc47888c69f47103c0f14fa18d8e083c7354f9f8d661cc27cec29b05e13e6e325879a9f333e643d787b11c493e6671387b31c9d3e5e7158e550f6a396a7cac6570cba1cc27c9c64b0c9a1cc27c8c6b30f353e3e03d8ce09f1b050c231856c91b31f9446c4f8b87fe10f27c4c3c708793e1e1e18f329f0b02ec0f14f838412082c1f64f8185360b327bfc4b30bd93df620687190f913dee3d287a31c9d3de603480e29eef104c7a94f758fca1fe407b4f7390ca204647988108ff721ac07b87e78fce1fea7b8c3cd1c153dbe10d8405058d3db606f81f89ed704240fb4f6986363d9e432884f91e6213a7b2c44b089a17b27b1c5a90a46151a7b0c5230afd3d7e05e8223059d3d761918f589eb70c0c7acc29b080a0fb27abc407026607823f5c7eb113615fa7aac1e303be101c0a54f5385fa0d6a7a8c3bf03953d3e09d81cc9e9b05b40fb48bb904e20c647788308e73036c45d47378e6e195439c48bb8e4e35ba074cd6f01cf039c00a80e890db1fa443648498fd221223eac7d511761922422c8f510893d2e08080269e9314a42b34f4784420a2a7a2c06101c53d0e20b8f41886a3cfe0f78f3d90c63cee47a881a904722dc4114f3981420b3279bc5d709f93cd61e08f3387fa10f2798c40505913cbe32488c511de22ea796c0bf1e57102c0f14f29882a205e1fa8435015621ac0eb87e7102d3c9e05581d71e4b03dc791c81111e61fda790c5091e3f18543194f1d8cba1934207860f03c210e43e481330f0910e609a81e0886f10e41ea84369e3717d41fa81d49e33185c20b81ec9e2f022c0e64f158e4e1d2231bc4b109c518d631b85d30c693c4e1cb8413086d) (ReplayFast.packedGroup 6 0x8b28b2ca570a06299a8b1c5951f894586347804d08c9402604b9008a2bf00bc03e515d820a14d28adc65d0c9a1e122c2c5850b0217b242ec4c5110621728acc3350459455618a9154a2af19ec22a51558cf2085a8a9c4b10dcd45461818382a26301bc898514f8d7a0942160c32f05814536032808ca29700dc1898216a293016c1a6823a8bbf225c2ef51478d1a08b28a2c303084a0e0a8a1c5e10b394506325822aa27f10147c0513d82763d2289dc169021544e60b3904ea26f1a0c11551358bce190a857c58f215d0b061608226a26719ec81684579f5e115a898c6b10d0644be85c8251045a0ba4115512d8d1e08b2895c3ff087a44a61f482cca24f1a3c115512580c606dc0465123807e089a890c55b0295447e099911d880e43b630681e089db00e422b82170a6e43b2273c4e70bca13b288dc7130eb523be17588ee8aab109c1c1454d8aaa153288cc3bd0879445e370910aa22b18c441c88aea2270c0c19f51118d760942887c2a30ccd44362b08464a217025415351098b7216b453151079f2640d23a6c6ab0cfa1d3436c51058cfa1b62881c8111e3544061b1818aa1ff1ad47e250fd825e042a87dc75f21c143e621481f2a1ef10040f050f5884607ca6f9c42703e536de6db8df2a1e7025c06150d3860a042a400c801100942f635690aa9cc70c2408548f391e6398a854d0a708d942962b2909b8bd6139282bc5e90c85407e31081f49b6f37dc2b98db69ce339dc73a87b51ce13e5e259809e9f1b0fac1c44f858fba20d2337cf770cde00dc4638fb908ad1a6634c846a9eef19bc36447f390fa1fca7b6cf9521c13c9e2138f0691eb180c0ef48f39cd6098473048ef8d6e0942474c1972179238e7b290d291b71aec82b48c387f63c9a460c69f215122fe02e88e2916f3e647cb48b5837e4292455c44721351fc602f87f09153140c80f48a78c0a3e32452c60d1f09084e0fe8212843307f410c421783fa085a22cc43f08b1228e1c68f76847b07fc11e423783fe08da236c44108d908e60ff823890df10a47b64469888211a2237c44108dd21664378858904b21bc412481990de20623fec86f0ff9223645b88b4910b22dc4464861916e2212406c8b710190a6643082988fbf21843ef47dd91561f72441c8db110520de46d88368ff3236c3fc46a991d21aa2428c8e910a120e647988388fb723cc3ed409191e60242440c8f31101212e47a884a90ab23d442a430191de0c02354c8c30d511926460864890bf22fc32445df914e177a42ec8a90bbd212e45185de907322942ef43df90be0f7a3edc85d07bd0c064258300853320e414c40098fb600223eec7dd00111f7e3ef8008a12716f484947f380be1fca12ac20704a941de1029076842b19d410a503f889a40fa788c05f1e21346e01a8d1aa013112c80450198c3a40627c5c4211f1540060359000854f08241534251840e0942127c207049d12de22584b6845f0814117422d840a08b2114c205045108ae102822a849b081c1264465888e1192186c20b061914d62268534844f0814113437d80de0df27e0c0731f813df63058f7ca1e30fac1f48380a1df14a42cc42d182ca009a165c2cb07ca0b4284cc0671f8940f601b90989eb7051400e80c085d310947ad425384ee0194103903d0d6e0b941748252a1db0c3c0a550eb80ca09dc47050e9918a435a873c4b309d1094e12990e586c20fb2871c6650cb61e62870c6b30f3140ee81d86c8a1bf026c0724fdd811a0034072437d840e0df47ee50dd86de0f4286dc20706de1aec1274f558c1a3d52470c20711c14366457889591e6225286bc73f0d91426621f866f213143567b9842ea1a740942f681090a693f0e0398fc28abf04142f645518abe154222bc43f08ad08ee0ff823aa19710241f650a983fe432c16b90a8a1a3025c2f650b780da3f12470c6bb216d23463f7807c8b27164c468454d8a9a17b246ac8e111a9216e47a885b07bd433e2028346a19b02fc0a350cb8d3e13dc23550c98ebe1e6a7dbc2071f6d15b601e808c8ad315a42f1856ca18f19fc862c6ad0db1430e2f585e90b3143061f582eea17f0f9417750bd806e14f407e845702c621c4401c8ef10050cc6198832507d9412e0ff904aa1470d8c1f647f188820d543f887f310fb428c43e50bb89be134c2f648d18b1a17b23f6c7ed11a123c61ba837b07d922f647888bd0c91238e35184410fe215ec43e87931156238a85cc20704a5237e47788dea0971a9482550b786de094a85ac43f005e115a7fcc1b31ff142ce3a686ab0e6942c63a68fdea15f16542f650ad90222072439c2a307d91fbe3f78872a1571d7c3cc47f383fe1a9c11d40918fe60242854c87d214608e2853cfb910f542962ad83390295428e4558834a14317a427145a18d663e4432e87328b0f161c2c185ec8a7710fc33b853b08ad167e2cf85e70b41427e2e0909d8a52167284dc75f0d16199a84cc53d08ad1fc6351857b08d90e1e45587f0870b0e141f38386869307fc1a45097801e002c0c250958016061a1a4c69b00b608ea1a2c34907c60d12849c5fd2123187c3214fb780e63eda847c16f0c461672846c1350c12159a845c51920f906360c68d9b034238920c6c19f034a36820c4c18d002e06226fcd08b211a37e41328e26a11b09a41358df0a11733a4671826719b942261028045044d)) (q (ReplayFast.packedGroup 6 0xe48ab517780be45da8b1c6b522c545ee031917aa31f18248c742c1808a0b02773c4231e0d3b8e77387a30f561ea477152f1880210e2268c68909a14aee19692baa21b1a2c8865127809a449a83bc04d20ed4bbe2119250a5db17cc2878632a5d747d415852798bf649e2974c5fb21aa49e2973c5f507f216e4318888b24e14b960f1926f01894b8e0f081e301263f32970c24500c20a2296fc13f03c94b76204813b0f060d0a96dc23f1e054b661f9842e8de71bc437952d78bf248ca26ec5fb09b9470620591c0a5ab4b4c33383071eb14b4e121872f1f394b4630985f50c614b3e1d88436a01f403c0f652cd87d20f8416452cb872a10da964c1ef19ae03e2963c61b02b607b2962c5af0c6937562128dd4a58705b4213837ea5830fac1f1821b0591466e17882f50126466a6abc5711aad4afe28080f689bb02b40eb44d1808a0b14117435f89a213742f6435d86be0f641ae47298db61ca295ec61d1fca07aa12ac25503ed4aee081916c89db3ee441484eca21b012c88652b980c604040d8818aa56f332c6c182631aed4ad66b98d7704b6332a959cfb9204d4ac622d84aaa07740ec11c52af878e0a12416c67b007220b2460c05f118140b601c867b20594ab60359002a08f006c823514b8cf6452a953c045254d4a6e33e929aa55705d40e352a983620232953c689058a08aa952c03b0119250648a80ab128122ee45d902ca547010c06052a19e7a10ca8a7c073229d4a7e432842ea53b2104434482d905a40b25afc0ad16bd4a6e3aa86d8a1671b7485950b18d5642c294cc6b10db14a5e35882790db149ae024926aa52b09d436c52938d6e1cc2948c74f0d663f7a947c6b51fbd4a3636e9040a517111c22484a6a513088c163528784be069403e52818d5e128a788cf11042920b6940882c9e2320b41c38f10a50b185c91b52838d620942940c87508a949fe20b8432928b02b44a2527d82b607aa897c6bd00e644ba93dc24104863f1293cc0b103ad49de11f83bf05191c2e37f870b0ccd49d628185f30162075c8c2926490af215c43352738c12026c2f652718bea464a937cfa3008648520bfc17902fe009a91ec51b0e1e182c29485bf08b648f42b18637202d49b629485bf0ac949ae19e9222a4d30a8417a5267888e112c27152658be6476a931c77b0f02199a3b7c78b0ede1eea797c07b01f51bce37986ed1e5d49862138623030207da92fc61318fd497632b864b0f09496e7d1860f081e0784021846520ba1c243e452598956128c3578fc4a4af17d49195255884e05b40f952538c4605bc0fa52518c4605bc0fb524f884e05f40f9524d8e1e13aa925c5f5246649264458630a48f142c30a92458bea48cc921c88b0c65490606b850b03de206c31a523f8c6a03dc3fec7fd117148f63658471094148ee05d81e4a47317ac2f4859ca46f07bc15cc81b0c610ad615c83d7056948d62e0921aa4670fec05581d6a463185c59e522f88461f4a916c6570cb2196c3c2905b004d48ae11f82f291bf09141c2479390e2237c3c94f2f9e5e1b22914c6df096d489e29185ab0a8d48563079214a44b0fcc8f252238d1a08ba17bc60f1ead0bce17b83e905e548062039200a4431c3c271521f8a46212a90ec23f0709486e09a8564a43305cc0e551a3874a468a3dbc6c10f6d485e3018f56a42b103c0f052138c3e171432152118d76093a907c125241b14c4085520b88423e22904c06b0499475e8eb87bea40f3a7c902c7c11d45480e1fb820f07520c82900c13303b947fe344822aa30f0b7c8c384fca3fb10847c351fb8482091c1e751f98eca14d2411c82305bd211e34482289047208c42351f7898a176c31651f587ba0c628f9c23f05e147c617e8393063147be42282dea3db17c42d9862ca3d708a48f4c68d0d121f228f3c5b30a8d479614982b6a3c7083c18c51e1881e10e28ecc83d109e47628efc3d9063547760868544a3b712bc26251d9856e0f7418d51d790a623b28eac2471e05217e3ee885ea3a71c343808666a233107c88c51d1877610f28e7c21b067d47361818342a39717a427451c98f22228a8e3c15107094716122837ea38717ac27451c18c063f540f080430166049401351bf90ae207a8dec60303c146ee18491b98a5a042a8dbc25b1d09206640c8898a36b21b447651b3858e46c6344822ca35f1b1c3a551ad878e01fc0e551ab8436469c8d4c7c10591469e10d8340a34b14a42cd51a38eee1eea8d0c23306b1467e25784fca33b04ec1a1519b80d6009a8ccc6211e99465e2d68634a32b40943c25193822e07528c8c5290ac5463e0a081e0a31b108417a518ba30a13028c4c6b1049d461e424888ea30b220c40a51838d1a08a28c0c7e30f7d45fe25b85ec9e67107c1da8f32a2fb01241134dd5847e0bba67ac6830451336e30181e299af1fe4410405d9baa336c02f805d19ad336e6ea8cf500b6336a6eac05300aa015c6ea517b83623bfa8bcc03f0455448608081b5008644827a5c0691e9545de3538238a1971e1418190ca9fef040c1864f119fee01f2468c50d0a263c4229dc8d10a7523be03588eea2eb0c3c10b5173880210f2853c04504553c4622a90a71e2113b633d84eca2e3188c0fc516f801608b28b6c763061945ae02184470ac2009c23280b5029944be347804d225d45a6037836d2171459e024868d067a) (q (ReplayFast.packedGroup 6 0x1e6a6f6c06120d1337e84b80630119337629a85ec84cb3374132825f1bd9337666f825919b933a6703826104be33a2703ce0704d6337aa21c819244d51067288e530e7e393aa1fc727195d50f63d88748a87707cc7eec0611fb950562028063011a088ca0a5439880a088c09e833ea86f018c0c5543580760b1a9e7c40507da4f3c09b904ea867003c0c55431884610f2888c065222150be03290b8a85b108479a542b802a030a8e2c17d238950a603d8ba2a84f1ba43a55425a12e4492a11c4291eb14bde38692f6a84302e4163541f87a2382a7b0c5ab1ec150760a881f6a65f1824997541ba4223f04126806f0b3d506620983970865505e0ac8dba8dfb043437e5415807a0cfaa09d413075a0e5c5c25413946e0e54505541187d60d1aa01c3f32805503e4318436a81b1cdc70c46fd8142074237dd0d503a1191637e86450df54b0638892c0a81704ec1a254098d661e82981c40526060cfaa03c21b0595501637482b6a8031434a004c958a263252a01c33f07da083414882b0a8034cdc96ec0d71ee94a7617b92dca44b4a7491253ffa75e1372856d0ad09b94ff60558d22a5bb4b743e953fb84420cfa9fcc20d06814fde86a84dca7eb144c28f8e22a7e71b1c70a53358f064cd298fd31f086d4fae8c48e14a7d302b479252fb8a1a03da96ed2fb07724b7297dd3f307164bec9f58c6315ce2fdc20983f525d24b647b993e8a7d7101414d8711227e0b2405083370f922b9c2f783f503ae3dcc98852fba7e60e2c9b092fb27d64fba97dd3f3078a10149b0838b15ce10dc1fa886310ca211440884dd18c6307c64e8bb70e223df41198783066e32dc2fc81d701424bea96ed3f306062b9c1fa93f505d24b745fb8cb725ae20444328435086e105c1d78b55176e08fc96153f595ce0c0c9fa92dd183e2fdc65b85f91e514fd657383f50606101496e8c1f196e10542fc843510ca204426e81d5193a04347be833f0ef61e0410d8bb7075e4f040b692c3084e0fb41c186bb053e411c12853f398c60e6470553f1826e0cfa9f7c42f25b20fd454c53eb90ca20449f553ed87ea13729f5cae707ea13749f4cbf7193a102438792d70c1632dc3c187c8a57f032c95f53e7846609b29f2cb6d01aa2bea9f1c06100d207129f0c417266d4f7e15083eca7bb05cc239859ea7b7178c2f584eaa7b348ac17882a101c54f5e1068344a7ab082c9c451cb8bc2472a9e9c29f07d94f463f380f885a305ac1685385817e4e129e7c40507da0cfc111904e9e83186c7a04f759eea20829e6c0e71abd42362e0852921190b561ee82d506b14f2e20e81eea7930c147ac539181be4e429e3c13d24754f166bc92091cf54c8606a841d26414f0e4208814a783039c9aa8d60a237146c88d53bf8446414a9dec45b24d94eee0fc8093269d4ee6095813d004d4bf636b92fca76f3cf40f453b587620e6451b53b387d60bc29d8c76d0f754ebe7b98434a75b181499d53ab9e7a10d29d4c41707624a84963532b8dae4caa9d3c45b09cd41ae203906aa74b0ebc1d88a0aa74705fc0fb53a18dba0b229cfc3b114454e76259934ea73705740d550cd808643329ccc233072a39ea9cbc3eb07ca443a9cac50d01f14e4e1f583e506814e4606e80268ed70c1c3b5538f86820d0c9c6c04904552036406886aa71713ac24684e8a7130c140135387880a3d647c183070ccd208e80c841d10454e1630681e4a7074a9c1a353818256009a3f3c7e710d54dbe178936f05e94dfe25884b3054d4df615082f8a6f739146fa825d1c0535766ae8d5b04ba35aa887cf83221e0fb29bcc41701ae4b229bbc41708262cba9bac045226d4dce0229072a6c310549b0537180da129a470c06b11c14dbe03590b8a6db010c062536b83c60784021879ea6d33dcc21b53679abe2e446028c5124124d961198dfca6c7348c70880ed1abd4d862098bfea6bf03c4691535d860e0fb29adcadd09ba32429acc307068d4d5e1f68f83053e199a999c40526654d569aa8c0f01ae2c5a9aac0d501b22d129a9d2a120354d4614e80e4a69f07dc0fc806901c94d3604684a4a697011c2325349803a062a9a3c50d26814d163b28666a687136c28f53418c1a078c26d8e10a67f338499e8dfca13312ac84c84a0a67b01941264f5d853610147ae82c685b70f7416d533b88b6138a99cc099054d4cde06b861d03dd4cd622d85cd0ad14cce164933186460fb2997c14103c94b8e30492e2a65b1c743a4532b847e022c14653298a0e476a993c52b0ac54c9605780f6a6470a7c8a9521b8b9a486a990c61b03dd4c7e432931d9022137298dc61d01ae3d0a98cc40b017e0b3298bc0d502b207a298ac86d08694c4e21383eca5f70b3c14892faa6230e2c21b518f880e463a987c15f261b186c0f6530b880a086c9608346a61317ac271530785363cc2982c3ad086d4c0e1f582ce8aab0c0c2aa53018266101c0f252ff880e078297ec08b04360a3a97dc2d925f3036465752f7880a089497ac29b05914a1e0578f2e8e5b1cb43978666a2d71a2c8b552418c2a490293ac3fb24e93c4602a9286806700cc78851e78be2479a898c27522613d560068f54a4fb015c23552358a5248d2932c50324c9493630d927ca34f182c926519387f2464a899c405234d440601c91328603041c880420384060c0214cc20105314bce1fd9278a2af) (ReplayFast.packedGroup 6 0x6b2520c623030207ea4c4c3fd286226224c5c41918c5208e393882293131bdc60f878308d21f345aa8ae701aa0a4c1fd80ab198232dc2fc92d71186203c40a884510820b7c3a082b6930b1e4429185a902be15fa416c6bb0f351f663ec807c8def00d45fb46a9a7860ac2322c4231f0d12ee1338e8488d310745aa421395ce02ac5fb40cf99d2338c6ff82631c4d00d620280cf0c1e00d4a1d87c8806b033c796942b0f021e0c06780350e22501c05c84650425114e283823581b203da109c03504361c4439e825705520c3c70b8def1c1a19d4109882b119a191437b84bb0db638443a98e18819f50ec01a80cf1efa086c202930b28aa501a067c7c1080a00d410d92f5046a033c1db936107161e0ca0380a108a32b9c135c3f50866219440881d70bf232da067c405006a086c97a80cf04d64d943e987810ef61e0c10d84052582501c19f82c9219a082414f802524c63d743669041223508d6202803504364bd406784b90f0609ac9b2825705520c3c5208c7726b616dc11a83391b4a365c6d08675042620ac41688cd1b3a191424684931b3e1d146d14235880a00d410d82c907d2262a067c0cf006a11441db936107161e0c9b2823515cd1146067878326ca00d4a2b845108a6279c56583b127e9114e3c1936507ea292c4088865086e10d420a939e88a330745338ae5082a0ec411ac3f521aa292a067c7830eda09ac9b28035043610145208ac118ee4d6c6358c050b6e17e4a2d80ad102a204c3fc88831016225c91385470a961774292852708a2114c0678c81280e515c164905907160edc1f4800b035631440a8815919962cea067cc7d1312261428984c501f603dc375807701aa033c06c8b3b0fbe498443f864918a211a436187250f1e08d43545457843610149609407067e51560219058a89f1e44291900f8c36403a9b3c6c105154d6e520936715813c8e79180faa51317e49444a4b87ea292c2fc935a806b00d4a1dc711285709ac3e94987a54a00eca154827948250ec5604035930e101401a86478c1e485419c87c8806b4d944c3838b080a513c01a8f7d0f92386c2f78607086e219443388111016292c5478add13ce16dc03d8e1319c206bc24a85411c1900d6135898726ca0f441a58e17080a0aa418783390ef61e0419b8d991bde00d433a8219104e20ac41888cd0c8e1cf43e946479c2e37bc33a82c9053e0b2c15486450dee12e432386db20b23864009803b208233846fe825b00aa08eaa27d365130e09ac2028b9114822b0403d8ce128763df43e48c6b0c0e02b463b8d2302324a9401d945d1b3150ee19c87831b324d9e08c8c76a36f3014a2b93669a0350ec73591b71a01511606580f6a87751ac13182691cc1505689292a500ca0e22a09c6cb0eb5292e1fa935b03aa137408c8a4aa593106c96448c98dee1b2446688c8a79b504ca2a8b90a74b17e41fa9289823207524c3c98705d2261c9d29365251209ac9e68b9114825114628528985364a24a08c06100ca0bba9e7c51f1c214e964c383e7085210949b293a5279b504c70553a584d62e445208c51282a2cea9b2c26b26ab4a746414bff82e247524c3c26b17fe261c705929d27490cae1f5832b05912ffe1358e0b17fe40ae9d28b91076629025ffc26b1c162ffc213929d180a2cec06a93cc97ff2ffc94e941297ff2e446028c51279e4d92135c40504d60f045ff843c9ebb1b3c1434bff878210141f383e9235509ae5db826b17fe108414d93330e0a1c5c3e683b51eb24d541838f5d206a40ac8174f5d84d62ffc210829b1eba0f0c178906300d64a94a274bff976e09ac1da83c3289a09aca3383b5078610147c7943b17fe1f049aa803d282250d2a26c231289a4cfaa1dc26b28ce0ed41e18f8f17fe088c01d82ca9f1f33847c7807b14452ffe13583b507864494046943b17fd4d56202832326a951ae677825d19e551a608c9226a8cf10ec135546588ca458402382c684d73e2c1355463880a088ca1054618cb2197c3985435880a088ca1a545f873a318aa2ec017028d51561ce83b3146d482603d8d0484d71014a18826b1e66318a135cbb706965154118824f24124cf4358826aa8b702b40e9541580f605641cd8dbd282a338aa2cc5e90166027a9f2d3e5103d515e06c8c70a8ab2edc9b28c1ea8a7148c807545190421fe49cac0d72729513e670944d80f629a2944c405254a4a24046541786060dfa9f2c80b03594d5615e83ec97ff4d545ff944d00c2357c9f280d526ca2cba9aac06300d24d525ffcbff1446505c58b544d9f1e282c5c2941715f54d569aa8f8f27ca357a7c7d3651f1e28daa25c1f700d207e2a24c405027a02e40ee53c5811a4a9401e81dc85af37f46af82d71c314d565b68f8f1445332e83481f284d74d5466593c504d6360a89cc0630309262e202843d1905261e4c38405087a30144c58b911c164f3c18183ed22720e0c35d825100d6493c6af80d5167544e670593cf060601bc12886b11c2a099c1358def19c2088c89c9414a79f08c4127933f0d6209ac70a4987880a10f4602898713164f3c10d828728923144181838122661ab43af867f27a6199aa24c405087a5124520839f1c155126202843d180a4f3c10d944781160a129e7c405087a262c5c893651c1637f4628825f06060dfc6708063282a059c9e7544580f60e6c6714e078d5a)))) (q (q (ReplayFast.packedGroup 6 0x29549a392e48d9b11447d182f704d600d43e693b518fa507a228c0350dee11443e98451104e4ed401a93f1018e02841358213085210247c186a90e1e1dec3c08c830e5a10dc43487f913160f4419386cd221d262e4138451276a382a413d35508a3114413587cd006a031c1098429279a0f04a18882719c2010c5338a551b32143470884db28fa262a9e6c26b0812084c76dc4290879114613582130852102492883c324161e742288e2d0fc3318c33cc79119791146a2f8bb6842719e43e987e11f4600d476d821308a13b6e3f08fa3006a21de76d8d228fc319e43e993df0cf24ed443b87e104d600d463ed26f242a183c2048e0b06721f24354874f0eae1e7c1798e111abe09dc4fcc0ef19c121de0508679006a031c3e98451a7be19e49da84090d521e0c43b937708a121de33c8c828fc34f7c33c83d1279919e633c803518f919e613587cd08424f7c2048035061e51bc1e089f90c1e485419c8335064a1f241f68e1b1bde0a8433c92e5198212e49a084e10a1a383401c915710ee1f8410b8c6314d250945a249f9806a51bc1e087cd01424f7ca188ce113f2299a9efd355006a09ac3e6840924160f0c9ef82f718c633041098d2528660e7457d54339a4a4a741ce8ba2a7bf4d543e680a118c63304657929d16a94a8e9ef92a2a57f51fca1980c48d9b090c36682f3257e1d6a949c6dd252528de1f982b693f328dc52a929d13f201ec57d5483a00601b403084a4a903002c0a346b38606009c93186b328a9351e20490cd0f91343e6c68d4701d6343a811d02328754f5e1a1804906814a8e95193d6a55b0bd495682f0a8ff005400580c4a7e3008400980c09447288c1f6422184424fc2a3ec4090f06181c3e45477885251daa3dc60509d617ac2b55479a862023402084e6a8ef4f1406f947580c607caa39d43b007e0cfa815d02b1c1550960ac807b1b76509467053cda79a382a9dad473276a3142a39cc83072e29a2a38cfd903c151be135942987fa412252ad42914a951b615080b51f2d2ed6209842e94cf299c03d8bb4a593187406b850d259151ae2df852928cf116c7e4485990b223b2a2ec06f05e5515e104820705e14f6611f93d8a8ab091c8ea806905e5513634584eaa8770cfc9c7822aa7f7090c179533f8a5216fc302845b0ac54a7606b850d1eea2a6292dc82d05e546de0be8177004d445e276806f05dd2a6620d933694470fac15080c100864fea276c4ed05e9209e83980c1002a0a8493484ed85de1adc85c426b806a09ac2768303076a1024413860f242a3e8c19c87c91c36445c1f6836b0fa638743aa87a31c29209e204803504d613b41da87d3104e348c76d86a90e1e0cdc3c18e171bde0abc54c482784d613b41da8035076e0ee43e98409018e50c43548ce10f06209c94e8a2328763ca42fc8bab00f629727f8c6051fe12fb600580e4953300d45f68a9889db00d42768c7d9f461bde1098d2289db09ac63e91b70fa6102401a84ed267e183c90a926f06721aa43e4879f0eae357c0778e1089db09ac37b8c7d236e1f4c39e82570812338413b827d050600ec6fe8def1c2a1a6ca26918f242a0ce409586a924b638347bb84ed118d513601a826b18fa46dc3e9933f8812031c354878306723e3e4c58d988def1bdc63ec26b07860f0463e8075267e318c5db8233183d31f65db944d1f1d288e63e8a229db73b6c54c80ad17bd514e006808ca877279c03d8a8e8def09ac37b83d0a8634a9401d801501814a7650b807b16c528de51b807b170946de135929d078a46da9e3d2251eb93b6e0558edaa783183420393c69b2f2044919498b95ce29a408c8cb68def09ac1e1935488d314a4153c5bf0acd09ae234826b0c1e101c01a92151f4649bc09586f70606109c9308f8307da445c04a87c9054e1dec32f8655004e1e640be83828def1bdc1358fa301424854086918f05ee4f042038c1f13160a4c64183f31eba4ed443288670fb6202c3f18d970eda29a46318cb70b6e06ac1a987baa7df14c42f653c1a7de11a6234935514d2320c1d893c09ebb0fcc21a446996aa307c1359215021a463c3078f5714d232dc2db8f3318c611a41cf8159100e06aa234c4691e763d745aa506b8f0641aaa15c81f2807202c0d553f9a4c217429c0d18f080e183488f88a51eaa4e0497f53f58eda043491353ef84d6101ca1853d7a71e429c19f539f889e152a9c7c33f0d1a0d0a8e2c42723894c4e18193129b2f20f46cb87da90470a4c41153258a0e4c929b2c80b03564d860869214a6b73cec926531786820fb4985c20d05220aca97cc61b0b56514a866c3410d124e3a833d37f07d93d7698b8c629077335c079426b84d62b9a354c60b0e1e1f22135c40904d6307c37b83fb01560a4c41d86a905f60c0c4c5885a9b4b4f0c15b4ce980d2061241dc3fb101e20ec0e88ce905611aa61fd83410686083408686a89b3b0ecc03d81ae9b2f0bec9fc82b08d531aa40e84ce9821a4f5a4c4c061011909ae57387830812262401a8c1f17da02ac9aa8d971906105413583031b3a4fbc6928d6119d221948398427107a010ca014d9d99060ec45344d97a5f2307a135c0ab276a09aa6a4cf73259d2fb601a8c1f17ae2fb494e83f5082a285c21a8f73251133a66928d6120ce002c8394c818de2352263ec07b16d9307621181f895cb18142714a4b8766) (ReplayFast.packedGroup 6 0x2b0c0568c6caabf2b842da89eaaabb492c5ec555b8bea17cc2f88ac6969716b42d98b4aaab317d42f88a8a8657101419555578b5a16cc65a55558812498c3e44cff9cd23a0c12d8cfeaaa7182c2714cdd860a0c1c66e53d5880e4f541a18341040a4ee2a66c3c502765332aa7c2052a9d29be0568a6eaaa3185c3f481eaa6b74d6c45650fd860a43f28bcc68922f144ee182913aa0a3105c21a445188a2030a3bec77d20a13c46006800b01c11fbe3f78f10a6af10149ab554f840e0a129a5c687269555361f383e1068d2bc601e834695df2bc41d7839915dd552e1f0833eaa931ed46975545aa8a5524aa58d2a94b716e452d554b81d63392aa4c0ed01de330aaa3c81b03d955166b38d1301e233224fccd5f13f2384215cc617057207b2aa1c0af015629d2998c4171e7d296e2d685b314b50cbe1979330aa832f249258ab2aa7f071419a81caaa7b28041cc8a02aa770fac1f28346a6bf38449af8ce0aa731d54252540f9e76503aa9bc305024e042aa9ac16f0b8e166aa99c06900d6505aa98c2591bdd54be20393899f064e241f649f58b7216cc4fa552d80d201840e4552b8b66281aa94c617082e549e319881b03dd54862dc9520965b10749424af195e20e7459655259d060d346ec5523815e48fa8d0c419234154862d98a3ea46f185c20b92369b57063467f819f1b55547e6ec8cff032636aaa8ec5b90f794f469e88436a69300549a4418d831a338aa8dc01700160532a8cd2f31ee63d72a8bc6630ca21e12a8ac41716a949e605886f124f1211e89388472112139a366c7770d9953663b694d8aa2705c41238384a2fb42248be81dcaa230fb41b082eea7cb056c9f2550f826a0792a86c4390f0948d63049234aa1718240f154f9a98253e4333550980d2061aa83c5731af90e3e1c78b8516f20e345c85421843a5082a82c0b9026207723b3c37107990dde1bb8766a8a70184a2980e2aa07348c67080eb1abd2fb60068becaa03003400580e2a9ff1acca1b54fd807e0232a7dc01d002e03829a2cf65268a17b2a7cd0470042038269acd35198a098c69f4767820e1d9c186475988361d62a72d215024a539492a54f7841e2e4216dc233073a0b6c8d054f58c0e158aa74c60d026253a2896c16722594e8e31193a2a70b102c9c252df8c12102c05c92de9e4702b479184dca92f045ca4b54f38c464272a3dd183108e422483b917d28f553c60508fa2a9df083c6f754ed87e20c6aa75c295014a0adaa74c0bb03bd539e1f883f3178953969379390a9c73e8c93792e50f3e49a29cec5e92739538608e9226a9bf106c63154dd85260fdc3ed54db8e264c62a6cc10d0635535e427831aa9ab003400e814aa9a718942f654d1a42a49bc0a554cf84e20b1a1acc2fd08262ed442b8358a96b0874a5a50ada15a4cdaa66c5cd1e2d532e20683eca58708fc1df92c2a993026ca6254c7874a10daa62c60508b613aaa61c68b0f091b361fc86cd14cd530600f801901c152fe39286c30e9152f63c885a90f7552ee00e801701c952e61c8835aa73716c49cd54b780860512a5ac0bd058d52ce3b48531061952c62068719064a3df29d3d4b1274e30baa58c3a507263142a57c10d062d52b61858380a9570bf418c54a989360a32a53c23f294b10947ce54a38852196c330873128ad528632d86610e61527e00e800f0185527600e80c2a9370e4418b549987ea10d28e8c41f23a14ffe1fa93fea92f047456e54959ee6299aa49cfbb291952461d190d52325523e1028207050d5236257850709f94f7e9ef8c1e8d9b0484366548b8076030a7c4c4231f11522618483829f0b11047c254878826318aa42c15b035551be3fd8436a6cf01d41069366a61f3cec987545f8a3e34aa83ac28720ea0a32a19c0d724995096374876d0f913ea621091d08eeb17ec99447719f520742324c7710eea1922a0fc12128071ddc18d53dfa87e33029ecc72709f94f361f18382a76b16a48d153a78732309a520c427148149e68f293c324f14d563af925d0f3545de201842323a10c4618882b09f0b017c7c29176a61f218c96c52a39baa0fac96d5267a806204a8dfc3a508653d6e0218f5aa25b0c2496d5075807e488a170c68905c140ae1b982ee9f1f0114341822c85c300fc11642dd85c20f6c16e4c7d8a364e9a533c3f90bf204840ea4a558dd246ba511c03d0289262e20d930e90ef20440ea4827809a44b23acc15f0c360d6c8df81ec871f0e3c61383a118a10e3e1c78395185d1b367d4831a8d67003c00b808c864b0b34164826b808a451a109c4850b3500d601a826b0812084c1818425064a183c90a83ed05424b9435983b506721bda359c03508120c94307826b0426109418183ed05424b9490a812b10e63e0c93786cd1e661acc37bc6a90fa51ace2128303047e0e0496d926b0fa61f0483a86b30eb2499a366c32504260bdc799902a864b0c941098f330fa511460228043067d0c9601a86f708a2102401a80c70d520ce43c183251f1d11461358213084a0c0c20484510d521c3c3bd87810d9a08fc1c08f83104e498485e90fb0a361d6a413c42506062734396945527b11b3619287cd2055114601a826b042621dc21283030812288c95143258f9a4d52109c6cd0fa61b3422882f7242a183c13582130852102401a93cd07820ce419294770f920fb467082a114ce)) (q (ReplayFast.packedGroup 6 0x194422486630042599cb1d934d1c8638dc7248f35208e598c6b34f358cb2009433184212c2a3cd43cd94d11c9a16fcb2356678f9e16e44e653cda79a4462b32c5b90c613ace20091189c8f0abc759499780260084062865f0ca21f3438d89971342111c72349978f9e265c4e6566389ee26d2b2fd65f137d24ae06c80d71255255e27b892f01aa255a67eccfd1be9598621381f6acbf0464486565d9cf6097474e5461a8c2596e4e6863d8c7a4de2b2cc9a1015a2492129c3ff04a5594e1de8f8aa8c35184b2989a10a223842b2bc615136951863a99460ac4f57fc9384971936a249448689710c2a589ab2ac20f1a6557a6af489beaca751843a99220aca30ffc7c4564f81aa3542b26c4171eb9592e1e39172aaf3105421a534d8cb21944224801b0026111c9a64e479c6255e472355afab5e18d2b24c3db07aa0adab23c97d0f2227129a6c6d92699094e81b82531f1559164d08925137e2434b21c11928b549e61fd9278ac8316cc31a55f78892111cafb563f9eea07ba93ac6f124e958f671b8e430ae6370ab1dc44b088e4fc4b1cc60b09c957de25186590ca2112422395f7094158de20b9498ac6b563479e927e935b14544d656338bea0fd4ae2491b8bea17c448d5631910622cab17c77723be10cab16c4c9086524062dc85b3120158ae2fa88c2ac530364a4656278c5e222c93856258c1a3d92b11c1170355588640d95b6920b16e42d68904aadb1124311816f24c255b2b0fc7771ec548863059220ac3b1c44972561b80424b92b0cca671032151a8edc50523b5585e38892f4ac2b1084b09c3bb2bad58468da87beac1f1e446f0560387fa580ab06c4090685582e223844d0f06181c2b5475985fa0e4c3c88758aa6b188ca9a5609888e1134b03c6070ac958163078f64ac070c0c1da8342ac030c0c1da841f06fd57fe4458634abfb032c0f555fb9e7607aa132c2652b8126b628589acab770464add52218896111c91053798f964de2af3c28104594de6af39378abf3196432886d8a6f31804224844b088e11343e784a300ea17b44e989b50a1a18843089378abef022c36c55f58c3e16629bcc99326f224daaf9c93701aa2592754cdc11b8937666ec8ea8abe3187c2cd5171884645c2af7c73105e540de21090369fb756c47ed55ed88524942af5c5e103c157a64b88925024245baa7ac4db1f4521f6223844d29e911be43e846eaa8f185c20d9546ab97572c31a50a9a152409aaf3c44b089a18ec31f85ecabcb04646d055e3860610148e755e1915e18d229cc5391095269621481f691ff18d431986110c2e184c30a8449089a24bc4d285b911fd577e065924ca31702b48c548ffaa6a23fa31ec63d0c723d92aeec813112e1512872c6150c2626924dcc5ad1371265e2858511132d266e4cd89970a1e26b24cdc5030a12266a823d04701c9376675e857b1bb10d9e1b390e4abb71b7437082f4a507192c32a871aa33b19c43644fcf9f9e10949414e41836e50da6e7c783233937066e78dc10aea39026e7c5730ae2373aaecce431c9a1eb471155d7880610f2aeace1504ce382a954c0632551177e29185df244d01f602b802b033e01f28acc04922b13e16358838083ff07fc7c246f98db61cfc37c55d380da0392822d3bb26bd1fce3f99044aba3192c3cc55cf8a32458212ac36d04a9573620081dc86530ca47fb509b8c0a426c2b5503b8d3640ea815c3eb2055572e2648bb4ab9304649339288ab8f0f5c16f55c5882e185c80a482381b6208aae1c0d70a1654a25bbc3991769233e310842303ed09ae19b826a8a7f14fc5bb445988b2233a822c6a7208957066f88dff04b6338a10cc039043156fe9d78f1aa92b525421755bd8bd617942b148758c3e469222cc87508b1520600b9480ab77074cadcc88b0c5d56de2dc8634ab6b17c4309922721b218ba9d1c423274556ce0ac841b05713d262fe85bd1e91467618183b9233956c61ff9118ab5f1d1c46c88b2ab5b10cc2648634ab570e3421855a9885a56828a9c70322a5569eabe9196ab4b1c543bf87c8ab470fc48df55a18c4e1f4aacfc6130b5a18c28b7c3f903a9093e127824d0c9645ba114c2270452002c32590b8930b186c4c2545b8bf6516a99ac13b2669486e304921aa6570efc995512d877e44b294bc67f252d49c61fc9270a2c701c48b1559d805a37d2916c64b2459466ea2b919aa5d70fdc97551d987ee47628d5c405235523a621f88e8a5d30fec974513b87ea44eaacdc41508263002accc01d028d565e408956aab2b185c57f55938b6629e289dd0d503ad3a06093913a99fb33f412d8e80ab23185c3098b52ab1f1a2c2324b2d81aa2cb2ac6c417258d239e20b88e6a79703549e5558b88560fb2ac4c01500160302aa3d5470c65561e3079215067a560a9a5c4e126950df61be8598973317cc2f88b98ab0b11ec2b5558388121f22ac0c3e707c20d02abfc6352afb132421b557b803a003c0625579897a34aaabbc105028d55a61029568a77f101416493bf059955d630787c8a65f101c99742699c2a09a46f750fd8a5a43f2ab9cce11c2a098c6fe477d860e1df2ab8c71128f955be9dc81e0aadb113433186590f36168aab5c3f503ad55a610482c8aacf17cc2f88c689f4b492c5394f779eee3e94813513b8a6244eaab2c60f26d5558e33f86830681191e2048646aac3) (q (ReplayFast.packedGroup 6 0x12da009c0131e95413e00993a2a083004cab7501780264f527f3c01326ad3f6e00995549f9b004c9c44fad802654ba7c4c01327713d9600991b685a3004c1684f1f8026539272bc0132701393600993909b2f004c9c34d838026443a5d5c013272d2ea600992e2940f004c8cd49ff80264b524e9c0132519273600991c0938b004c8e9472d80261cb20bfc01302fd04e60098138937f004c91e470b80261c2a4dac01324c526b60098fcc9343004c827499b802641024cbc013202d199e0098666804f004c0134993807e579a13dc6b104f650ba4bfcfd9076e41fa4beccab18361c9c65f49718d5a1e624b4c50b1e3d259620b83f50bea250e9d781d692730e8cb1a49378a5216f42b1492f8232074a492c5152029246e00982cd0592024c7f3490d87d60f9419f4901841e0ad247fc8ff14060e944ff48ff87560ec45b9487da696530c3e4485f90be21f45d585af175121f62da85ab175d217e5038a0b0b4e282231ec0130d124a322e5c00f2129113609991ce88970ee48a24449875e10da223c57b1c71006e0fe867b0072217a009c92f003624dc31e89cd002626fc2f895c31369004e497801b126e105c31e89cd0026111c226921b0b9a21f4492401b8026112400d89cd0b964de200dc92f120223fc2fa84492c2a22bc4088f1b021a004cb0485c1138a240447f85f50c4e006c2254901924a006e00d844891ff11242d686071eca188c4e2487d925e0fd4adf810d2c11112e49289cd0896222c968444b924a112c497466390da19661fa8b768893112431e89cd1236004cab6892f0cb2198c49c87992c2a22bc45c881110da2494af483f516ee25f427ac42702da0ee48a8444990fa004c31e89cd2ada112427a89391c7113d6009956d138a18f44e6887d137e004cab690e528c217c42d385231ca6445427a89b490fb004c90a81bd081e183c17b863d0892111ca8b87c911fe1d5ca9c401ba3c2004eb2d8e570036264c009887d124923ee28a957e90fb5814308887d117221b4967890c90fb18c431a85f30a0226b491089a089ef392427b8e36804b3cecac64013839e240400988fb12c9004e2d280250026582443e8783028923ee480801b0bea22bc408923312e2250c47d927112d2582ca3e810d0e32516c4bf49718bea22bc408862708970fd40eb88ff0142073c2258447234e59624b2c5f52c292406b2f892f120217d4b318f1a92bb145431a4957a20622ba4a8c4291f9524ee1f883a3086524be00d899291ff006c3e9465f81960b5a328c57b1c1d006e3e688ff0f9e2734328893b12a23cb44cd801b0cbe24bc28f8e4c927719443e688ff0f9e273432c86630036108c796899b0a3e581431187991c9a591cb09934c8037006c328402180f603e200dd46111fe008400d80e320c61f3c4e687cd135a1124796851f1ace39244ab8e368ca319444da87cf139a57dc3e789cd2cae1f344d688ff0896111c31988af1022220448689250b7225c449d87190c1613aca3e80a12b7626fa49dd64513425964a3e86e924c924ae1da8ffa8f5716e4b13465191fe5184328895112091946495865900361eac12886510cbf1e1c9778fad2c8d194632c801b0f560944a30865f0ca2198ca7c82d70cb21f3432886d912ba4fcc49d47ab925623fc1ff83c71f12196432f86630ca253e4af987cf139a1f344e985151afe35e43d587ad1b0612646c0492b9256254647f83ff28c219644a884210536482cb29936e92a323fc32c801b1fb524ae70e892f28c223fc482892b12c924be32c866325de1e62495d46111fe241432f86590ca2198ca7c892b2cce51844a88d6e925724ac06a892e92a31c9c4da490588423e7247fc9050f9e27342fa88ff115e2044919895091ff1f3c4e689970a0223fa4dcc811115e56da482c905124924461fd9288920b1004307961b0802183c9e687c92516545c799860f279a10043e496050f9e4a2c4888d97137224129f8c42122e54f36a7a8996a5174a2c30484012c354a2e4cb851b0036244400993cd011a100430481e1132e3ec426d95f90f92156c94553cd880218240f089971f62136c7b287c90ab624443e78905208f107cb094e578b722432482c9cd0cb2198c3cd90470c462414b238e56a08f1124012801b030a167c3124d97939a24044df85f1121a24dcad9897c93731004311855d03c123ce6cb88ae897723ccb2e8259097524e62d989b89223244497790470cb2198c3cc89391f5a591c70e4fad877a05b41c249398846196400d90b9077a05b49e649118f9a411c4cb85010f9e273432c86510db258ec9f896252cd63eb449c89112b2a02ac92595491a493eb632c86510db2004c1158df909364fc42258447116e1f047d6851eacd71f3c4e686590ca2411c36c80130456265c280946100360ef485c82f3205e032c49c962b122159a607182f2a08f411cb1dd2f10802265c00980211f46183c17b80c509b6545c3e45047a08e58ec3e789cd0846265c2809625abee5892b1dc3c72bad589649289512be6230aafbc5f51249411e201920a9e6b185c92549979e6a265c3e7865f0cb219442248663088e00843e6963b0c1a1004b1281e12bee171c0da81bd094a1b64905904721ea189279acf352ccf1f344e944f789ee359a79ac90d0e7a1f3c4e689ad1e69598e40888af2c2b595c3184f35932e1cf4a30865f0cb2) (ReplayFast.packedGroup 6 0x43410382051c5638d472f8dfb1c1210cc0dd81b30cf61a944328ced1b9a0d548ec802ca16b0ce41e649458ca6199490b950c91832514460507188124c4a7bac51327d24fb273dc425071125061fa90ee8e731f2ca508019003e2504071820704121ce417c84110842263c73d89208e73250439c88f78f9e263a39cd4a10032007c07188f71cf61ce24a0cd1b2942082400c8205003e528c0729071058e081c69182d71281346e008801f0182346c0614e7b87ea10d43f7c8631e761fba48fc2d30032007c072820705ad243e7c180d51ee906e60dc83d08e73247c48a890f0e7224626edc60120a923e61d8839911f1259e1d2839912cd251605589449ba7148c8e04d77876e5392698d5171a6244946914d738c2e406a6a7c5b10f221eea690c15f27a925e62d990e4925302ac0e849098b6a4392105c7bb236a10da0efc4a305061282070c60f03bd008e4bc80e11252108420f842307c2196c32982070032008c332820b040a1e6c4998961121206141e1833f036a348476182850f9a1b62484c207069e0f041e1893f121208cc0ac8dd2869f353c6b9834f1bad35ce1aa91b71cf5353e75291b71bb5348600c8023036206124bcc929083e25e2070c929084624cc4948421083e108c1038019040a007c4b6894d12f2258485a90e3127e34841e380e101aa35cc6bb8d79069a354418981b11a9d438e10382050466083c73050b59252108420f8979084600640118185121205644b08019003e0384b274f838c2e4f2a78bc51b267539be248849b0ad1341e7378e8b04b6341a690c207040a4aba68fc20904160ffc1f64d1b8e321034ab44cc3884624a62018f82922f188400c801f203e07dc21480e48fdf1fbc499491381ae4bea47bc417126523a630d815b23a5197e30e865e9183244c057891690bb4c3c99b47efa66e26c232fc4af10b9155e1fc94908677082c102865f06761db42ab84090681155e4b6855706761db432f88e92a5e00440118205003e0c3c04588f70182031430688c1125235c41f087ef0296116c8c84929840e0044011820b0b7e052c3f783e10702162c1bf48c18cbe008c00c855711d2022c46081870416081c87148c18cbe0cec102820704160dfc7818427118123de68f83151a492306a6088c12a72081432f833b040e082c78194c11182552449448c19ac20c546ad455791d2197caa7433b8cbe23a419d8427084a155a3f7c011003e030487680c48aaf081c10282852982095c330865b040e523c36b848b0e66115e6fe8d5f1c322304707433b9c36197c47482572a5e194c00882090cca081400f8d710182347c69290cb0a6e0cec2ad85571a2e349c68d867b08ae452a19dd52f0022007c70d8d7101820824332865311d2197c105820706fe0fb48658d251a42081468f8d2d0676345c18981a31e2e1e0c47b433b8a6e0cec2b0907f1a4e06c401c867b19861fbc85a4d718412082c20783ec8cbf53e4008801f2a5e23a41db83bb077e348c06082090046103ca688f8306ca109c21283692982004400f80c1242a0314011845b0cbe22d42a98d710b3a48e430f92590a361f4a92cc7c12aa535c6008801f018248542a98023116a031422d94c10c1a35c4aaa9259050627e2aaad00729a5496622d865b213135c632d80190a32496414190988cbf103c330865b040e1aa46b887330cbe2582a7cc011003e54bc47483b707760efc69180c1018a183432d80230eda103c3e494d10d523e0c27084db084e10943e994c1126e27e414185c921311326264843691d324fc47494f91c1523a61a588e9127d552606c892caa7303544b055318c2e1874657552f929a02ac0508fa312414cc69988436a1c7109c8718380aa2f385c892c2af1bdd23a61038dfd040a37bc103902f04ae004400c825b19c2449424f808d0916125c6dd8e130376383c706805b0ae6366433d88e8a9f3081c10295311bf952e617e94b8a33f14148cf513d8f0644f2a7ac6af216d539611f8ffa97cf14542858be6a8c302bc0568a9aa2cb14542858a56949b189ca30916514995186284850f1489274e17a89d305dd515e28a850b168d513e17a94571c9950ae3a78a06a7e7005400580c29ea7057c1c9879108363d4a9eac5a9289d4f3695081eca77309cca1753af86060ee41a153ab8bf602b489d53198e324c62716ce2d1c4a1ea471353a3882e4eac9e5539788523c1a8a9c2a322a54b7699b850b25b94e462f985112b894e260ad85af05714e1e290856aa44310a4910538182a207a29bcc7fd01f14d5e2d78630a58f10043018cdb258e07829a6c61321c94be608692e38eee151a96ac5af25a113262648630a58f233c8d38ee6a477103c307813f247508ee913823b258d4a362d385230c5e4a2e86c85468c7b0a6c1778f810c7a0b1a406c1af101a10ca931c7e701f548f679d8f18897f58c425f52218c423c1c00981f6a3a7105c8e7d42b03d947062fc81212c3122ee0ad92f88477225c40f402d805a096c02a88bb04750b0e15e82c307d946de1a8834d1d190d3e6ed834f1ba522460438081004d1a6628b88910d31469e04980430025466e0fc83e103c511a63c18468a28b4da4919510f8c02188420781e119b649bc78381f70126004a881c3d31c1543be08b83a326d20742872c5f10c61425630f90ee8d17011c9a584650d161f227a5c6df012e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c62011c0d9082a142c30a8023202a25a41eb91ef115940ae15d832e9fb72e4c0fd4f898b7228f27b2c76d0f7d3d2e2dc957e9e7f18d43fe8f2e9e3f51f43c193829e2f0c0c8e68347076e429a1f1c29b07c60c241648f81008a009a76fc3032c19206e06b81eb1036465a739c88b040d0b6620c823305b1397e76c90fb1dbd1bee1f881170df51c2e22d85cd0c0a04d490d8b8b214a14b4295870b016a224436584aa9caf1c0c3334e4d881e183ca714e4787320e7c1c98a289c6b18043e44e0984b2412a6fdc043293a051a6efc6211b9f2e6c0fb4dcd91b220dc3fc86c700f63cbc1d991af055e09ba6b8c6350c66185c2d98b4e9adb1c4c7d54d5bab2e22ba69dc40f2ac9342e2ba85711bb933c66788d0b04b639ca678c25904be33c2690c027028a052c059950a9a3f509c4c04d1b9bba37842b88dde9a271a1436f8666802300448d3489180222242676c0112441330e00892c69237004448d40138022004a5d5c011209d196e008865a975300447ed4ba580224d125d0c0111f112e6e0088f6485a300441684b9980223c7a5cbc0111cad2e4e0088e4c971f00445d44915802224524e2c01113891cb6008872c82ff00440bf4139802204e24dfc011137d1c2e008870a936b00444da49ad802226b24e6c01113992e36008916a9157004445549978022265a333c0110ccd009e0088026971725342f5946696eb17840fb4b658dae0a1a5acc7911c392b961078320951b142c80a4a819e2605649db4a0587624b624ffc4292995272610f92f4937706740cc8ce69363449c024856886fb3edc1be49a98c161f221bcc5c321210dce1bc837307d9269eaf581f693470c2490649938cba1c6a37ec5e90bce407437e9466931f14645724981881e55d24b9c3bd0f3925b62ac934a8a7700bc29d4967801e002c0c54961a4e2222c96a495b87ea404a4acc3a5003125561fa886310ca3cec4088f19032e07524a9ce471a750d661f883588cc3142c330494d8c0a3c5a4a4c5c1227911a63038468928f106c690493987e224e2497c5f9125d1be633586f8928b0f9c815493f807a4aa249bc5bd212924ce6b8910e9257107c495492d8bfa24da493c4091b9d248630595a4843319ec10c491f87d22eaa48ec4d51e95246634189928e0f1c1c99149178076505248ad2f713fd23f6212951085b7106416d4359871a0d6247cd349257d23de20a93c68cb7101c8204653873e4e6a16ac41905a908861e282208bdf17c45d6865b0ca62e9c06b850b0a5223dc32d80110ba617bc2eb85b92b6e4904456841d08363cec7dd8b6f171207ac27e84f902a21c74233915308b616fc2b1859f0f2e265a329cbb30ca62e9a47bc5f3173d196e2fa85f30cb623dc47c8a871736281484692f10f062e2c5ba8417074a0fc421988631e764cdc5cb48f991f223dc00889bf11ee23e43e6865b0bea28245468b8f026a105c07080a125ba2e8247cc5f5152623dc3138a0f25e21f4a47bc5f1175923068b382ca8cb717d42f9865b150e28145cc92f11716105c2d69241172d196e2f88bad141e196c3e685ad172a105c9208ba68cb717d432d92f11525196e2fa865b1efa1e0c39c873315022a143f7c3a52b4d1cce09a93848cb717d432d840f026a038405087330e73142c28a8ba48e671ccc39c8b932c9a2d9239cd197115a22cc79d87f913161ce44898b8c8e73105cb26843516b60fc46e78b588cb72a4432d85150e6721ac44691968cb729fcb268a848ca7142c06b935b232d0cee2968564805b0a6ca6d4023882a174c2eb84fd230e223c1eb9314803358b431840118022008c4c740118022006200fc38d05fa53b2008c0111ae210447d180a1003e4b744d8401f8ca60cec008840f0c1e007c01692e50e2255a2016c0111f4602846b88411005a3cb44a68f5d10d21fe43994653802235c42148932867700447d180a1081e35c4016833b07e6194c0088d71005a48ba329c0111f4602846b88411005a196c28592dd0ca6249a32dc011005a26a44a385150ca73cb49e7433b882210d4431886910d63cec3fc888d0676194c4d4892d0a2a571478c80fb0c6a17c40cd89a3087223f2329c411266e24ca19dc8690ff210a4399420587ea105c30b9633086a03b479f4011804600b400887d2803300b44e44011840a0064104802d0ca6004400f80c1123a4ff44a44209881a585a00ccd1b004600b4104833b00321ce43f7861501b2255448a89530826196a3f7c981128e24644b984130bea205a39cc95b01b2269a00cc2090032007c39c88c101ca344a39cc2090032081400f870f01ca35b46ad8d13055e2532104c209040a103438882ce80471ce401184211a3d1ce6661893319862584a6080d51abd1cce4e489b112c2199628582348cc30364b15465b8bea0fd480a88170a16251a329c94d1242491c4d8420787f21372016c7cb11ee1ce46b8802d0ca610a421288f90822081a329c65b0cc21ccc48f8960840f1fbc21b402d8e72196c3298207040a48540168665288e1b6425d893e8ccb06cc48b42d79d923a8476387a5037e3aea016c739242e25b439c840f128a00b4330865b0e66530421c820705ae25643bb8e1a805b1ce46b884250e72485c207843912da26ec47b8739242e199420789450c021f2437492151f46028421c887d1ae210443bb83f1242e259c332865b0f36) (ReplayFast.packedGroup 6 0x1db49015323889e152298cc4a10d72426298ac6411c6547be203896ea3bb1c4c05f8c7ca3af1c4c63e51bf882a306a8dbc4192971468614d840b08524bdc9ae9463230f1cb49e4944ea2fb02bc47b40238e4e008a88ad3c905d2062a887c86b111a43ee4b48caa9fc7142c25f4c97992e2b8a530c2fd234126465f9842322e610045308035188a317c1dd8baf28ee45f44c84c5f98be1e7433cc6791c39294e30a8a529e97037c5c74c898a1614446444cef8802182482d92df03c234845c991fb206d32a67d988a520b602d45cd8848992f32ac9238bf493a312b405094c4938b12b427e49838a16260a4e1c5150a22325a4dec615195526de1cb9352840b08144b249b394b6267e2e88e12932301ec1078cee93071454654497b8d8e480c1d491d692eb10a49cb81f702ca2e4a4b7c60319b60784021896b884e377c0498f06926b48540088fa2921727141f14903883e0eec8b948018c3a1c9c06d90191fc6467a331d5190de202c497983db278628da2acc11d25c513ee14d94a71baa1c74065919e897f0ec47a5443f820e10fa221d215024a3e8c9378849016a0b42220c3b1003110fe037818a829f089c8c189b081db1cb4956400785364c62002d17d1bdd000e87d91b70006053c0034003800643ec3038005133e10fc4e186230a5217b425880ed0b4a16e4485908f267e54d435c8996887f12fc21f4005a1f646dc001855921f617d42208443000a51f44b792e71216461c2d689c31366140c7e880cb24a512fe8db90fa8007000c49a44458cc622e221fc55921f617d422284430b5a4452076d0fb236e001e2ac90fb0bea461a001d0fb0ab217d400191dc800b43ec374843f097e2742001c975085a03b4481896b21f6185c2ac85f509f616e43e98003137e47bc3194003882e240c29b80ed0ade156487d85f5000e001400188ad115e22e479d881110da3c640ea91bf16ee2004091497581da240c4b590fb0c2e181c2ac90fb0bea26443e689d112ea18cc457881103aa04349de84dd133d25d688790fa92d7181c87d855907f216e4485894912dd240e0a7897b21f5053e4de90fa81db43ec07685590bea26dc8ee40ed8ab243ec2fa80ed23ba43ec2dc85ad120503b687d86170ab217d40a7931513060fd420b896b086644ec431886b1e7622340f780ed0c6525ae1cc83a512ea249c4b55315a1f616b44bdc5590bea47720a7d0fb0c2e270c2d6814f12f6131e2019118887f156487d85f5087e110c3748711098d253e19b8f30898f253c05892f3098e2052987c2a11735272e20a93fe8ab313ec2ac89caa443469c3c2485d8846188c9109170810b0214896807f004d076e1d1841710b904fe0ed813f21a200445c7806d20954bee311817f03f5248e7b3801e8ab3156449152c787e22dda95fc6ad2337469c36c4559a33626f42ac52bd89ae40c2954c17325514abe04092a99f46486e05a80bb004d469e33f867d130112fe21f84430be6143c25f92ec89cb56f4272519ba33615628b5d16b2429466e8f085b9121526f62d989bc936f16b44db470b8a361c2a4dbc5b3136d464604981c527c600ec013516b8c4614a4096813f21a249cc0bf802708e6412a868c6230a5218240fa919b21a205fa4d5c55b22d5156627d89cb243617c44de89230ab226ac20789910872242c1d891909357496449a87cd135626cc06b91a6a4b3188c8b884231f464854910c01103ed0a9e30785290f060504153521ba36e461a2acc5591385469e8d387e5116618d28f7c511133d477622284430c2e44528dbc6151365434e29881790256434a8d3c4410886227e30a84f88ab31564491414f888a11040a7484988522e4c0f9455989f6272c2ac8849137915668f085589093184c2f891868ab3242c491889f02b621244de893502ba05444bd8df3081e48545c7806d0ab146467a5850b1365462e3b68f7ca30f111422191148ab310fc2208e2f0ab238e28b5c5611c65227e87d889f0c261104222857d113a22c431a89910f9a26ae28a850b1355227e87d8613088211142be889f229721b4967513d8a2a56da818c40f0c1e1a2c070804b221a1194343898096eb108c5ba90f69093248c21f84450c1e103c87d86130be2212444a9030a21f14244d950fb89f6272a827c11d209d438e05084c0a09f1ddc2a44fe58272009c23185649bb71e0c7be414f82be262c0a7857c99db102c7ea80b303c202e4676499583c2078c804854c900320040b149638dd21db44c04849a3ba078227dcddb0a3a27444d98ddb21c6413c4ca85010882110c49189330822109c214897b12c60e6406c872709f6223c43688492b8e40ca4cad04f1bb6147428c89949bb73f946ed8934a11b11849364ddba1f6376a4cac995211a267a87dc5a50b92173c87d910f121544963bb91c0a21f413c4de843f088a17e408c95dd274943ee2e18fe5126a248c4e18933084e25ec876c79d16b1131e44184c69033206494450e3926a3f967f2904ea11b10fc22193ed0bf6462a7f2c9b3211a105c22084430f96274406b93370a1a3f92853c0d72579266606b9330932b2654283850d133126564ca851313553f5e2ff8fd6a14b0fd48565095869a3a42848c4b30271423630e89b2a09f1f3c4c8504b8c464692820c07b074e06ba2a5c3fd208515262a485d50a95304660880d901aa2d1a608cc1101ae)) (q (ReplayFast.packedGroup 6 0x27dc62f4cbb84920bca655c3671ffa1cb41784ca78b72547a5c1c0170016052a41dcf8301aa20ea5b0c8ad11663cec3fc80fb14ca406c03d8b82932302845d98b61017e26444878a21192b16e479f4b61ab220c445a988b3121e1fe47978a2095f3285403d8b6093ef564418888ad1e762d4c532901b18c1270e08194ca93830a844d6499193ee2d445858af92b6e37344594965a00a4102188d4db0c6506d664a89c31975013e52d8cbc8037006c3e68032803700cc02781b5276e006a0dac033009e330c30790f70ff60c447d88d3b28fe147c9cd90f50f3a06d47fc95d8809f00cc66187fb009e38423fdc983194e32ea027c033009e463c93783110ff6100c490822f0c1e3ec405a90f7135a416c2118cc309b6135c4c0855d0ef2006c5c98849249e018c038806f2576129c6c186cf079e09945d9494394b6390a027c0330c1e3ec43fd80b51986174425c831121ee49bc4a1814b006a260c52d8e4309b6135cac3804e9287183c0198fb121ee108c66180170202332c4d98990809f330c2e8860f1f62028401a865b0c8e296c0278e25247e38cc6fb80cb22ae43d4927887100de1e744188e051c1238723fdc3110c1e00cc2118fb1080634ec97290f5012a23e41f6836308790c463078033084643dc6618f2d0a3e1fec4d3829b1f160c441988cee8ff74d6c65f43119e5a330c2e882631976260c8848e4284c732547084235847e0efca56403386221f2c0194165849239ea019c033197d044e1d292d70d9a20441ec929e806731fc8c3803315c60fd498d405581565002019d18718fe2594188805515c600cc5fa80ab07ea32ac11a850d0852044c5329199272e4d4c06587fb0869044e11a80ab07ea0ec48778437188e2194434947d107a1fe446c86e9146e03dc3a3829101961c7417a40339efa1e0c3b687190c4232ac623811314ca00cc8cc8c1b08520a6ca6581f702ca45b2089c3f521de02846a4405595c632d402a8bf50bf2205c9a991990152299202ac7191efa10345718cb50c420154214829b29961d8c0548a6523324e5c0fb80dd02ca0b447af830c81530ec4051d36927490156655850d13820fd465a85f912fa46fc60d843512860364431886510d2028c054884510221fe446c82dd2512075407c874900aa098c08987d8a5a7146422d85c9094508d605583f5237e306c7ae88f710ca1ba4408947d03a208d4623494395c632d41fa85f9128547d63bb87be9a93116c83d4965997e31fc1889187193235244b28ae3279229926a4cd4915c5461e63f8311003642448c38cab16a653c4a00515f815e5302852c151047e0e22848c42912651f563ea88c4887f10fc1774311862232f2564c9810e9e39324b2cae3230e2d4c8528caa8da731f44a68b8b2b124242188c6d30622325a369c31112ca31fc3698bf51592461c9a24ac988862b22369c31118fe103c8df8bf51eba21ac4468ac9195610e430a897919690c463e989650e1e31fc2068f2d0da63e0478a83108da746fc7968ae307ea17d43694f159efa0824346840d0e1e3e04022829b227e10a48a394cb25a61d8c3968c8f8e0e199a564ca651fc632aa4b2c96518fe2b2464b8ac922be323c64c8cab29722d4a647c40f08722e646558bf52aae323c9a98f14a2bf103c21c91bf19562fd4aab8c8f1e2b18541f9901295933c5456450fb90224fb278acc990be632ac87d95c311722d4c43682f7134e311c8df95a2991f17c42f98c8e9913144425f496592ca31fa188c0a10621259664484bf14c90c46571896516a508d641e83f1082a0a4c18894dc806710541d2843710d223643fc8865109e218c42283f10a1a03643938f15046a1d1c07c82df0d8e00cc8fa47ed8172009a361c6c30e561fb48af4ac99592326457193ed102222bc87d54db8be63262a60c6f10989509636391af284a1ee2a5cc5f32b85329e2868ca6a3470e8c2db86ef0eee04748d1904f05fe0bf419087bf0d2e1e4e3c991568ab316dc2ac54a9823a06aaa51c777023a479aa50c0af0de20adaa48c72720f11d963b281090a692b262fa85f31591523e03d83a70359518e45c945990da531aa27c7170e0a199aa1cc499295147161db821b06064c4c48691c528720a740958026a88f1db408694ec8ddf1ddc08e94ec8d8b1b14377874aa33f185406c8727233d509e17e83930d994ef69de851e934f10a414d840b278e269c4248b9305a251640fc49a782ca04944d354159ece53b29f3c6c727cd4ff61fc81d6a7d34fcc80153e38c424f562e78fd6a79346649a993ff19314c6e655931b16a5443e1f093ba8da7443c21a40858da6021493b53c7881654129a8d53326a14e6e2008f4d273649529e1d21b1f654ef614d87530eae4dbc164864b04594ede3068fb329d243dc05a812505a221228c4c6c707521efa713cdff2312389a9cdc5e126d51fa630b87e91f05325628a8c94a6b73bf439b935aa70704c405c95cca6b725f47244de1873e3782540c41715014d169a28f5ca6a7104c630534590c62d4c79d93371955461e20b8b529a9335249f64ced8c0633b200dc73712fa3862001c00300351f6600187d88c93000c32446f380061bca004c00300111f7e00187de917b000c45e47d580061f523eec0030fb91f5e00187d6a14710841ff829b21463e2a89fc4290e26101414d92f7227e4d7405e9186a677) (q (ReplayFast.packedGroup 6 0x56743ec53238e0a456c4c04e47a68a391c99153459c8e4d129bcc18302f6009a9adc21b1e614d4e23984a6922f0c0c1db8916a68b0ec41d28a26a64728c41d58c22a6370e7c5be5273a646139a917c38d00313cae2cf914300da1fb479551438bc6450a90cc64b0d5a119425351d586060e22869d0d3004d46fe18187971fcd46b663a80d9180d46a69bc8634a30314548c0519588e21b3c25051919342532a868c0b321a1461e89e8a39071a28ba8c0c511193d1136285844c9fb710a47ed513d872e0e8c61451218a2a142c658504b8c6a1ff407d44b58c4614a4a79904b0ef217b435c879b132e290425a95d2a1df25a463a50d393423e5a868c0b902fd39ee14d8e7aa00b00f40704f2f803a14c48bf4e7b88165082719c5b319252d4e5d38b53075e55f2713c0b315f138261f890149a9322e443695a295f305cc57c47ed81661fb24e1c5b318dd26563888f80827f3cb409f8617132a270c6a4918f16c233bc91b863101aa22e443692cf144a0ba451c8399086d352620b8f2d1a9217cc52785b9248232326a4c4170c2e570c6a48631117221b4ad18c3e9a93570c6a3c5b914b133be2d985b914bd270e796840b08724f1c5b089c31eae04cc74092010bc6178405980270b8e05cc2cd806703892d862f88b609387102c21c813f132a105c30b95c3194a30fc2d983f112b12656313813f0c2e3cb463685110be618cc4568f3b1f763e0c603829b19de290c80d85b918a60ba42128c3113860eac4ca83d3294e375438e80cb291a31d2677c13f0c2e3cb463685f30a2218cc4568f3b1f06301c14d88af112a220467782e919e3314c54c8c7499df102c21c8c7b278e3cb463685f318621ddc90a8fa3021a049405080b323ce009c2ee84c50dd2171c515898127ba0d949aa4cbd8b7216cc5284c898612532a4e1d21513865342226c511191904fe796844d027e2cf44fd8c8916812fce10d8208932b102c30481e11c4a1f4c2ad8711130104fe2268f2d0c4604fc4ca8bf328923e8c05080b302fe07d40658cbd076255f45a94cbd949e297c28885b3247d2fce2268995027e49847968cbd24c20f344ca86230c4e0ec42dc8e250fa61c4490a8fa324de26045c180b3224231145f94cbd949e297c51c8a2f0a2216cc1c683f12b95265693086231e5a102c2948609231e416c96f899524e60784690801300da17b42d18c95896e197432a879a98c31444522488793021c443e9413f889a102c4438c7b0c123cac0f085bf027d221e52185b91e5a31b4288863511621f8c40588af109e49843118c611862434ca248c5f188a31d46038887190a1c44ac38f3098c3290c629839f061e0bf408e8777079a36740d787bf063a2e5403a86c1041a0a3a62fc3e928962682622c623085207e40fb817917252fce07281f49763142c2888c66967316cc59c4b3f8be217cc59f444d881610e4796844d167a2d045a785110be635c445788b9109e21b490a82f7021a2cac1d283f12c5d1fee2e393dc889b188c928816f24a61fec2264b5396a618544b4897916c317cc6494b53991a32942889640889b0fa420584390c4e11349174b5182e646b22d0c5a11d412be60b4802694c722c41d486c7230128ae2e3802711224862443c5110c2a467c44391ec94131c9c52c49f78166027c2f28f2a932b4b7c868499380da009a3fdd0d3026648042e39190889b3cb420587110c1e3e8c4c08f1d059202cc34684b723290d46205844c84c700cc3e78233997a08cc0028c96846700cc3e78cbd006608cc1a891fd0536100c90594b10f9a1f3c65f851f04c50d46119829b00663e2c21087cd0f9e001465f85150ff64ccc38c93ce846700cc3e78005197a1f34201899322321e7457185f51c3a32fc60d8c6106a20f1c5d982330d8e4fac6fe43518a2a31844ca96511c162d4c1a89546932b2ecc1ce82330d8e389a4c9c7cd0806264c799899515c5264e57185f5197e306c28a8c6114ca16e4ad995b716a622cc2118837087a264c4ca83c11765264e1cf807b27cd1fee3fd899315c5265665f85151327311c3d58a64932324348d483448037086c7b782cb0f824e4a002c00500663acc00d41b5861625c200dc033000a006c3e692f10c1e3ec405087cf036a485462f93f1037e555c7094983a5ca02541f68901a5763fdc4c085518c9e264a188cf951fed06d62a88cbc800b00cc3e681b50066100c3e7899506222ebc5f98035000a3112188c983003600cc3078fb101421f3c4ca81b513ee26442018311016a24045318a2b14122854002c20f0009298e0508c951765240690a860f0cb6463c18183b5048e17440278d4723aa38148b3917b19e22eca188c01b036a265401995910c1e3ec405087cf13ee2644210840325ca0c4404a88af1166152c41e87f901f62be45a88a631456282452486f112012d467978bb293ef317cac88b53197e14545b0913d14c926460508991197a14545a88a6318322ec403d883a932b00cc3e781b524de48543078fb10036100c4818c5f197e145470889b3200e26549a089810aa6534a4cac01b19de00ca2a8cb53183632fc28a890e836b35240198f2d24de48543078fb10036100c3e781b5132210847c5829b13ee3ccc47e836707da0bc408194d11a425044036851f0c4a40242a88995094526464c88cbc9a9300cc796801b19df240c4fbc7cf036a) (ReplayFast.packedGroup 6 0x199c365911a819312d4ad095712b421c445a98701096a04fc3058f7d0ef61e0428d85c701922c4c601850b138503262e3851b1d02032459290c90d722c8ca9a88910bd602dc274413f8e0204fc5d88cc91849358e29c8c6c999316cc63d4b53896a5684ab8870116a6319e2858c7496a712d4ad0870118ce1c4c28d8c030c4649845a98b9507a2314c521839b1c452c4e0738b131ad1319e3809521027e2ec4612c635115a22bc408888118f62b0c636853918e9252630389489807039c5898d66891b126c240848d093233246b28d631ad6015c351802f21512cde28f8e4296272c4c6018b369627035c06c8b12981b128402084a896ef178c9844b69830605ec8694b53a80e4d6c1f493ba964b109c8df40c982de450c91c87130a364f742748b251d02101406490d307d23d7a592c0b701c92c8e35c86ad09511c0625a8701162b55c4ad04aa78a521664038909c922b16e45274701922a12d420287012b422a9c2fa82050412265410d80a105d22c44577913a9623104c59949158e022a9c10283f5096a101448a9579162a2ddc2248b1115da0c0c1db821b22660cfc3b6810d1e36204c4088897115e479c590c5d912f12456ad08701154e17d4102886510d6204444a888d27da55ac4b480a10e222d047be876d16422d0a380caa70bea12d4202870112d222bc408956b014224544ca95a0922b2a9c1fa85f50e0225a445c886d2af222bc4088f1b021a55ac05093ed096a568460587131efa1e043bd8435086e2454208838b030246fc8a84915aaf210d421b841307164c0c224821b16d11c0625a8405027e5684591829b085244fc97b935d0e5a0bd49df8701122a2d4a591d5a1154e0fd458e8711086a21944358811112a22349f68c8d1efa1db465285f52ad60284590c5b312f218d42ec85010a86113c2734b1d882a304a555cc930232293a553c13f29ca2a9c57085f12b8629f2553caab29ca12d409f95a1227e2b842f88969117221b45534aaba9ca04fcaad95c314fa04fc25a84052b422aac14d8429159b4bdc9ae872d05ea2b1638893be9557539409f955b12d222e443684b5154f10dc202838b154e4c4c213935114812a762d98a791f062a72553c399157529de28a8511159929462f88ad09477182c5d449ef8a222b12366c5b315a113e630a84af0a0613e225ac13f096a1b344f78a3b14a22b0c2fa8969115e2044103916f021a51ac6364a51966e2af430b85f514a220444578633176214544df8c7294a3081c8b78c67148b0434a354a3b93de16fc29486cd096a188c528850b148a17d44b488af1022081c8b79271021a51ac51d9535211e119c35c86070bda159c25687791fa2032c9f84a51896a31d24f7c6cd096a04fc4f78a51158617d44b488af1022299c63d4a5198de2cdc55e8a670c2e2044457897893df1b3425a813f0c4e27bc52285f507f225a4457881114ce49c4a6081d7147e02845534a45827e12d456149ef98de2af42f88a67102222bc4e186310eee17648e046cd896a30c229cc5f50c2a02b4257945b0a7222a225ac13f13de142c56c8aab027e27bc2858ad914ee1b341d284b51026204442888652b460f64226933f288e51aa25ac5bf0a5214442858f1b24e20434a359181148a181c0b79449096a159a366c5110a2a142c1d28a5110222194ad183d9082a1b346068ca31e2a321a528c5f50c4e55ac53392710142321c5288aa78b8e05bca884a7793de28d62858c3e93df04fc51a8a770bea08144f78aa7155625a4457881127da3c6c086946b16812aae1028b48954f17d41028aa728c625a2553d50d168527be2fa820507ea2c8c4b488af1172204443693ed1e361964590810d163a51ac592928913de171c98892aa94ef2a9c1f883a514ee4fac4318f3b27c229f253bc3f115560e943138a770c2e49fc435888d29e218ca555c3f1074a2aac61293eba4fe29f2612c61510c621ac79d888d12f24f8453c4aab94ee2b4430b84170be22aa62d98018954f189c5548a712b8617cc2f88aa729d22aaa51ad4f30bea542c4b488af1172204443693ed1e36043451a946b298e19649308c24946b53cc2fa950b12d222bc408956b01424fb445c886d0c4e4fac5339271258e28d42e3816f2a22324a9f5d4f30bea542c4b488af102255ac050813f0c4e54142e3816f188616cca8893eb28921f4aa88c7190c163df43e9925d22b6146c27484e7115648e2a85d4f3027e189c61f950b194a543653385b32bfd53ce09f862729e6542e2df840d0c0e54140b787d30e22512425a87c8aa0b4984a7cce471ee153cea7994e5027e2b842f88969117221b49639261157553ce09f8ab0a9e317cc56294e9937e1f4aa72c13f15b128d69308a348aaf104c2ab54e38bea17c455f4c0381aa300aa6dc0bd21a5534e63d8c3114ce2b0aa24c40d08523c541048995284203224ffc29b13fd50860229052a7d7556c9f59449284218d431885110bb2449456754c1840e45bc0908c68a97331b461882071585508645c886d115e20449f5944914ce50845515449956230e44e58bfca8431054ad153f194821e6a9f5cc9315c231ec4e58c16a1a7434c05b802681d735a40758d2ca5fb0f1497e53e7817e1c6427353c9882e568a9dbc3cd1c8e38929cdc2cd059601244d05393881607829a2c6172a4d07f606a80d7181901466fa81fd00a2)))) (q (q (ReplayFast.packedGroup 6 0x90405b93b90b8204e457c81c884a705e412980c92ca603b2129c0c902f203b48fe92ef08420a6c1ff86272416094ca8090391f824ab426b830d0c9e3e541b0c22d0e9e0b22129c3ff241647f414d842120c640dc27686b7285e002c9de89f881db03240bc829b01da094c7c58f33077652c2129c0ed019205e438c8fab017a3e2c62287cd0e323eac14d8421255a02f41ff82c91f264ccc1168271206e40e42c794ca81db03240bc842105360ffc0768f8b24c23ccc1dd825306c254047e08cab255a1c343a9875105920d96413948286c340dc1b084d684a703b406481791f160eec79992610696108414d82d307fe0aa4313851f2302532c1b3825306ca428c18489051c06540470e8dc31f2640d402d86a5047a3f04116937b1066414c1648df510524854795902d12da38c21e7c2491b5503b6064817908420a6c1ff86271f16160c2268af3079e0cbc9ae92f701da3fba1e7cf8b08420ffc1e78af504e224143a98e1095eb0a6c7f792f50e9e4ab2579cf8b08420a6c1ff851f2996094ca8090390b1e0cbc19882c7242a414a2c7c42105360ffc1e7830d1f2a241495694ce8b0705e406487cd019245c406e8c450c4610840fb829b07fe189c28f94cb24de2bcc48587170a52163ca59858328ca50d42514af385360ffc741490b8f8a1c148bf44d788420a6ca654253a0c6094c4fc426986160924485417981921f34064826925de039c2e38f1102f20ffc313851f15e63df482c9119283640bcab9803f228e020474090d2891b036457a426984d21f34064426982f203241ff826901ce52ec5f6862308464eec26b8c5f087a0cbc16342699e22189c28f850102f203241ff9171091a107c799843d0e6e2bcc38387191efa52c41f58b6920ca453c86d92970b3e169424d9503014209ac134904aa0cb0e243ca8797218e199c346902e96d3060c5b480bd2a0653f41654c25a9fa40ba246c0c922e23c44313851f097205e42b78c25283648442464c2595e61c641ff8c25213a10f41f49065296142765798c25079e4196a3e8cef1c25309624d84992ae52bce5798c24a0b3182c7be87190b8e120c24790c727ba430c2cf84eb02d2536a822c5b92a553c460bc80c91e22039c311842325de3f748224f9b88e21ab42cf4f1181923c448b885150f9a3e6a7ecc5e121413e6e6088d5e9e23359c8b88b1295e707b47968af2984b1ce478848c18e3223047be4af38be617bc5794a9d8952128c34090349347026c91444d788464bbc93083cf08790b369208c1284e7193c7cd41ed8bea17bc536417981921f3406483ff02f210f421180e7083e0fa41f382570c4e1cdc8d58a9d0a3e12e479694b50e323df438382cd059202dc26b81ed090a09cc22b41ed8ade13640f685c7184913662df89a283db140426c81ec953b1cdc07389f91fb21c64164891922422a727ecc44d1d732c4c6b34dab8f2e0e1262cc52f0f35300e35c90c89757181c294926d0ac604043e0939a964b010401e8564943b018c03391a49347265c23886cf094d2646303944f0f921b9c4cb45958b7227ea21dc7950ccd0afe10d899082f705ec4d14179857e16fc06487cd057e165406486270876147c0bc80e709720f041dd856f1efa13669aa848d9c3a2c4c246417987fe188c8b8944b03ee05e49dd8bed13422eac26c82cc8b2b03243e680c907820eec708850b0a2a165456b8ca3187a509c62c45959e5a460215fc0c90f9a3ae4064843b07820f1c31385950a520afc28f9467143a039c5f6862320fe07da50ec62701920ffc1e38595057e14a475c851f28ce4cfc21d83c10776095c8b88a1d010609dc2428fd90b3e41bc22b4a1d8a52519c99f92bb2a0602f483f814507da4f4c00b82bb18060a2436789968c53425c9f99064857f16542948eb9019210ec1e083bb078e0ffc84e80e726c627e404180890506287499f845b28ce434c95d91951c264f4c39a882f057e2a74285851522ca18a461e92e715ad2a766d58d66943b46047084595943a039c50e8595019210ec1e083bb07fe189c311851f269e4eec14e809b164a0b3426c85ec943b16542808eb901920f041e3825722e207b413b84850e6e115a0f6c1ed13eb17d42ccc5f115c107b6709950313ea028430b87e90c6622b44578f3b10222a740eb81d307aa0fe40f6819714391656064843b213a039c064843b078e0f0475c909d02920eec12b83ff13f2020c13b8089050609f439b90591efa434c305871926aa0b241f5920d02a2115c29885950bda166425684671c2627d465e850b214d416682c91810f82390c72587af1c8942761ff862322e207dc0bc9045011209f462f817f01260b1a75cc0c90f9a3cb43139181279d3a0e7d59421059139a67348e8304ba3ae2589d09d01aa2c4a84ecb4901b22c6a130ce9b1d7209847415065a93a06127e8c0412b1d2eae211862303ee2eac04d85869f830a6c1ff91b31f5536ae7588c1099a336ac0c681a50346334212fce2519ce097c7024f5f9c46339412f8e029e232bfc3f48b6e984b2be40e54c039f8241942cf49f3944a035406c89f2976353ec788814a96a70f5418f4b25a9660fb258ac0270fda027a589c0d7182527de14e89f692cb04742da89650c5d1c062fa92890b6a56e225ac41725423e0a09fc5b91485032625a8b15019212d4ad092f7027e3df43bd872d0e0e) (q (ReplayFast.packedGroup 6 0x314c1cf813f0c6a22c43f1876f115e22040578f3f131a31d493288a90a821efc3dd878f0de5457e1cf83f705fa0474a014f65815e0e7c30792590c4614dc29482a70bda30c425683f705fa131426086e913021db418d87bf0f761e3c3374f118e9e2ea2426c0ed0f9a2132572c3ab07ee2b92741c61518e9273e93080088dbf1b7c38d484d958616e47414009909a00244fd48d5a5ba2962426c84d0c2e00242f980ed0a2218cc4578a6b1436220437880af26522962376c6ed1179213600487cd01da290c50d872987e64e4234fc72f27f5140e90181512bf62132220c7a30f82392a004c441001248a42814009888203b42f988af110200245878b57015e1bc49948b4882af08fc14540098882189c3e9844101da0024064409191621f8c45988d9235e1b1c1d986e91ec9002628888ad1e76185c80d88af110217cc16980090122316c5e984af22bd024645988d90ff222bc4408091015e4a1c378932901ee1d1c5d380cb0e3a48aa048c42111661fe44568fbb1e762fa406b948d03d61c740a8802116ce0eec11f93b325b50026288861711661fe44578881115a3eec79d85f31962273c5fc84af266e035ca4684f9015e0f6c0f580f50d3e1314048815702a601e439488d50011281611f921d07020544afe894488833c4422087cd0a2212fc59e44418a221f344568f3b0c2e406c50280ed0192183c2078fa325ca02542209043097e314a821c4252085110645c886d0be6110409f8bd918ea02bc06b923e940b2814788d2110c2e144491e4a0581da22bc408916b117221b44578811115a3cec07691f7082e3c647888a05153547de3e688af102203b46d54503a47a140c8fb523d8b2a18d27c6c82f1a413d967b2898092ab08fc7c68dd48e13103c212830307da0a84439860f0492091c5d489b50e762e843848f168883105c49d861708822f1a0cec3f5251a255493f880f033a48f2946cf1b07ea25540d1927e9b5736ac561527991fe0e9c841527591b246ba914c617242317ccb3251f78a1e2d1a430d4d7115d210e378850f10c2210c8f248618be6223443091f6a05b222c81651c58c2a2fa275cc80114b1369697980b11b49036e30a862e81933ae460580c91d72036c8e09259191a2d0420e8915248147062fa8ace81b7032475c80db168249640768c8d17c2198456740db9d72107406d8c8c942716e42d98a1294df02bc537511ba23612da8dfcce11b32064c6dd51b395764bcc5e951ab825e050c013517f8756588a8b5cb0f25e629f28a8c6f1015e592275cc0c91d72143c28187cd196144ee2da8ca49d73032431387cd0a3e44ec0738eb8a277189c06487cd0a3e03b492c80c70e6e44ec8a88c20a2773924695913b015e2fe28a8cc13154649d45dd513b8e4e2b6493c8be8a2371b941f6508d8c0e42324abc119182d06560ca8956984b14146124b1593422c52863c40b23891bbe1d886eea15316fc8b546fb87461bea78fc4091e3d25562fa8954a0cb184c8324235884a08d21a8c3c506a1429e2d3934ca09f16dc827416982d24aa22a5c41f0a95377e2138dde931f116c4c74b11882e2c424cac40d1329428e0768262a1430184952509d853637526bbc4251aed41962f8928ca0b3105c9e6504b8b5e56d26a7c39f1a9d40b62fa862ea00b103438887c89e1b105420b8b1a9633105420b8b1881b7302c48a80db250911061f9844081933c3406444418b721102064cc8d0a1603227aec5f507ea0062786c511019121fe3ef887e8f8b27ac9798a1a81933d743e284171e1a28946b683f301922eea3e2cf0d0f8a2c6a7aecf0d180d3cae30a8b489e230fd478d819524fd3c3678884bf1e193c4678885f318d93c4e4cb874f13013c4678887c5246218cc4568f3b203231d2788c7c516793c3678685f3149d3c3652187c513f654a406d8a589dc7185cb10901a948f17cc2f88a469d0718d4457881118da36ae9798bd89adb16e41d895ac995710547ae4c5f815e114a612c72718491f1693087c498b304646164c258de21d1a5b4c17f03ed2d4e1f9903295eb05fc0fa47c5889a03b43e28af3827e46b45ec952318d91f163e285f30fbb12fc52747c5ab361f1430a8969202a22e41f9886d14363c4c5e947c5897e296239dcba101c101261178049008a0382386c03b20091ade3c1856a84d30a6c134436185360d849b7425384a61cea352cc252ae5163e7718f0c8b072874592808c86cf1e54a564365858e0b2404b87c50bd90c7e22f84a4861b31642cf429f9f361b62129c29f274105e606880cd0fb903b606481790536108407692ef04a60c7c6b692ad01da094c0648179063e35b41ff829b0e260b2418691fd25de108417587530ea2400ca088365078e0a3218fc0c902f203b4129830d25de0c7c482806b20061c647d5431f819205e40768253061a032c79691fd25de108414d83ff0e3a1c647be94b11f560b243b6868d296a0f1c05080b7041a2be47ca90030f0a01fc03685290b82166ca96845b09461844086850107da0bec1b385d70bea29f45588ad909fa2224447884f104a0c7c1ea81ee86cf18cc4578811109e074c53e8ab116a64d12186c42105360ffc8319037061a35b43898753016e0b241b38269848e09a41f643678d6e4ee44fc430da0c640dc35b91fd05360ffc7c987191f2a3df4a588fab05921e146ea94b5078e) (ReplayFast.packedGroup 6 0x38b4314806f01063dbc1e6828ca32744f4131879d1b82387472787a31ca944f62cd859f0a5e3e4492d4ca785364bd47c0821b27d2329a86dc7c1116d420e20687c928fa0c92824c29b25ea3e0402282752091118620687c908c21a2c8b082ce88c31184a3e854f228e43cc165432b86560c92824d05305dd19fe20687170cfe1f227f0ca251486272c4f54f2f881a1c5c4e44e2d8312061430f8f2e9c570f4c82183d09c3f086ca538919879a22da29dca0314020e64716405d84ae0a6c2068f81058e3dbc3e0891904fe391c9db805d1c56387c29d8ce2994f3754a7c4c89853610946444b9f9b3214f47094a3f941228924eec9dd147e04845144aab8d8e584251ec3af141d28ce94084aa91ff23fc1d49082935b28cc1cc8a3c917f02bc05689d8909b1fb47ea481ba5be26b48dd80268cdb101433647eba27a464a3eec5d50fd513261f993a8883f142c40d43418b720ec426442c386ba00248db8c99193e16bc1618c6d0682315c1cb88fa86830d740048c99058631b41a08acf083e3f9c5b08ca721c5107e1ae800919320b0c63691b7193e16bc5798c3886830d740048c99058631b42fa92d507ea22bc45c881110da07548c99305021a2aac61c8b9f08121e0c86d42c380120d741618c5721da3262161c00906ba32642d791b7193e189c1618acf089a147c31a8e43012217445cf918f077630e41d58e2285870d7400491b706822d04201841f193216bc31385f525aa22bc4088895232630e41da830326260b0c6498aab1222489c5f0876d226617445cf83b31d350d0664c8341159e056c20f85af0c26327c3ee85d50a2a18d445680911e76226c5cf93210afe0eec91e8c0a8fbb32641a08acf0c1e100c87187dd1162302c405904921ee0e2c45f43418bea4b549c488af07aa2044944919303aa324c4268c38858751f43c186e106820b0c7f051cd831242028dbc35d236e47dc5b087cd18da002464c918f18724734435888d089a465a807c41b0f22403a8fbc00906ba326487188b910da1f349678c6ca39b0e8c21b51b786ba47041ae8acf00120d748db83f5032a326487188af1172204441e886d1e36464ca0c810d168230e45558c57081251f4ab8878306064c4c3748be126160d1a8a5d14b101d46de1ae87cd18d946c615080269e7b3cf45a9514b91363d8289ec11724cd438e3099356a1b70edc8e650c7882a24ea835c15d0f2246da525c07b149540ee1ea84dc9fcf0c0c0a0932f20d60edc78f4f1384e246c2734d13d086d36ae1509042994f452c45c4af3874623ea1aec35d07620d74004842d00661444abe92c4937b0fcc1f88bc6931b08fc6ea82f30d3e0a8c7894917961e32ac58d46f386060edc10d833f27ea44ca1f1c71107c519be98793128cdb086c7f7462f87ba0c5a1aed2292b4217cc0049229006616bc92f85110c5e22c43f1880b11661fe44578811115a226c42a873d0cde2f646d59287172a1bcc48b82d3131a314c0ae8791073e353c0d6835d2a3a19b403b903a931b0c0c1db8d7725b641ac3c381511ec231ea48bd2290a2219bc57946f3a45219bc5ec8c310a2217cc00480330b5e497c31788b30ff24a1c45788111b5622c43f18881075602bc4c68c750de64ca245fc10d23ed1bce37489810eda1eec3df878d0f121bca337c5f3001248a401985af24be144431788b10fc622bc44a88110c4e1034388866f2ae231ec2e88523117e26043b687810ef6353c2a38c53021a0c0c17480e1137a02e405984272626431c5cd8fe705762e543658e69067e436c48b8ca6917f2b0cab0892e8cdf1c4439e85f30b5e497c288862f11621f8c40588b30ff222bc44a8881102222b47dd8f3b297230c44c0876d0756353ca7087bb0f7e314c3c68789252e31d48d684af004213e445f81ab021a19bc87180e0a52f102c7c080b3053610941f18269167a577c17742b5815e1bc43a582b526ce03ea946c7e3276149d6417814a87c70a6c213840b1f0202cc13483ed05de037c1f1523d8f0e2812915c15b035948a63e685110c4e4f3a908c7911711480e0ae87910afd47de2d79484a30349d4459516b8eda353a80dd26f20da48527b2c79d1e432d646294a119b8a273e0ae815b166515de2bb884a937b2cf460387dd18fd245630989bc8fbb10749c4419d882e2d02004c19d001211343ee48f380f646a20cec199001231b20cac3f50bea185c20b819d0c6200640ca82b89153222c79047ab8a2a49120ccc009149e066492c80090f9a327c28a87aa833300245a080090f9a185c8c088a900121f34313851f230203b464f86172b6e22b44598f3b0ff22f846e68c8d272a035c0f58199173e0eec74c48a98b7218d44568f3b2036315a426c10d0f06580a3d5c0ed00122f8448a91c1159e1dbe479863488d3284492289de8193314c63d8c31072252a2004c00908d203243b78c450f56491c93789ea8f5711a452c476f81da286a234c44d097e1dbc8c0876f001217cc23492590f5602bc64286f1109a3a0c319484d915e22049328c748f5749640768bd888d31dbc0768627018e11a4057945e88d303b42f9946115361eacadb8bc7115e204449781d317e20434234476f889a21344e7873d01da002431180c9085217cc92c8bd918a604fc1cf80af0c6a3cfc45788b1109e220440587e31eca31ec3b781ab02a207ec065923e8edf))) (q (ReplayFast.packedGroup 6 0x485421c8887021a2b4251ac0ff13662ac4207842d0c4e28d490a84391f4604343e98a91006616b456889810d521d5c79e8e13037a27e2568c76d187e310c55ac50b20c92a467d1840f0872494c9308d3b0126039420786a915134d543fd4a778a1630f251ac0ff13c728bc51a84be93670fd46d79579214621ac2d6888d25a1150e2d6803281ff03fc8518613082a26cc17b854313c616b468889ef2b4e0e2c1d7839914ee2a241818d9515c12a266328023156d29de5448023152127be28a850b15ad278e3c18f7d13c5150e17b841513de184c2d68d112ae2569c1c583af15c2150c54949ef8c2610542d68d110eb9278e8518613124e1e0c2d68d1114ee569c1c583af0732502c10d8a82936726cc07f48c18e2202fc9c29407118126ce076842d0c4e1f4c313957113651d762858ad88a874b046ca40ff81fe0bdc3ae8543082a10b449389490066184c2d68d1113c6569c8cb839911662adc55a8a950ff2317a4f1c50b13dd1d7607f82f7266a150e4fa84150a861d74688901313b30fcc54d475d8c2a368a2a1c4150b662b841fa8f29238a2a345f14353807641ca07fc9d9082a03fc7a942038a16328a07fd5a913b2463c25c84090e7a1aa43b680ff0be2297c25f811b8a16329207fc0ff238a0d0450d40ff882a0fcc1498cab10c62194433886b112a202c3f1888d12d232f48098a59194a17641d885470a86216c10587bf01fe046c3ae86971eee409c525887106a6080a4ecc42d15a200240198613058610544f1947d0b5a1ba468889d922fa277a568c42d0c4e1bdc4f1c9e31ed222e44368cab2af210dc1fa83b113b1278e2fa85f113c63f8c5684f6992d2368a37bc4090f061bda7a9c2c3231e291c004842d006616b430982c320260fcc50d4f3d97da1e7a75cc0d928dd396e40b9247163936d644690a69b5f17d41fa8f292af221ac44689691781368e56c8f2917d1365610d8405067e44cc086876d20c934462fa895a81b7142c06d48599ea62164a5e4d0d8c0a3f92669c1672911333e11891c6961b36846ca819b199d235e038818683472c3446b8b26833f34340cf81a3034a334a0cfcdb5033e3442686cee11b5e068468647a99c3a36843d48da2809f06440274e5587d20fac1df837e9c5b181c3bc900499d3181c8414aab88920ebc5554ca7823217e4a2143cf88121aa43bd87810e1e1cb41e79153147530965d09214933718643c88f608dc71b8c4cd4b69861204a48dc4af58c462bd23eec11703561f743f54a27a50644122d0c5a11d4924ae1da83032ac61b6494c86ad125528062db91f493b750fc60f47dd8fba201a4dbc3ab1b51013e2d8804e92ab104c4db491b8962265a48cc783267d242e1518f9e920f28cc4cb48d7841e2bea33cc79d0cf2318a469c249215511861d28460917b1c5451d486f87463da449d47c9884a25523d6d0c107110126207860f23d201223c5c76d20091cae1f3872387d60c1c4e94139804e04e48464395895e0e5238fc20f17091bae427886516a51b1679e90188d87083c736469d8f82433212fc3f504bd19fe1fc941e8c930e34a55458d824e04dc013453b8e461c7c32442218442009a261c5230b524492230c3af16f1088e111802688a30ebc21843958c32487a1b2c3a923c50cae3118b6885330a641ca8fec853328041d08a26852f17f42b3427987ca0a84972427590c63cec9f08a5880bb29a43e5805c84bf299c1d090d48163418c95695011f81029e2fd86f101624bcc8c291da80bb29a43e7805d14d6290c5278a1b014e097c33189db195621a446c8c2513c1097e05386f11f46028447b8a24814f290c0538a4f21220b4c50d89fb0de20fccb2684170a2602bc4328869280220f444087f911b2528426180f701f61d2c8d78747052e034436140a7949e286c33189ea80bb29ac527805d14863f842068a250a263ae44fd896f14723f541cc80a128de032c80f90d121da001202eca6b149e097c02e8a4319da1804169840d0552241c4fd8a0f147a112436384170a26218c432886910ce3cec46c87e327c246bc3a486c5284a1bac34e872b11a6235c45e878b0eba28e41748a2f07e21f6c14c80cd014e51ba12fca6b04be33b414d8a4313f6296420b861d01ae500499880a1074a3dbc517425f949e017602e821d8a26384202ec6010c76190410e849d0906123c33f805d0db24a6481a86ad1c3a0a6c20682f31f3a38ac2148a0f27d2097c7c087a50f5a481202ec29b081a1b3c02e939708520374a65904912161da4a27405d881a180419587050e62017413f82791fde4fa4179405da94e1f0438286010cfe103413a828505e60b1481c8ce900b909d6a53829b048209d47168fef27d22474956913d174a56041318dc1276d0cae12b840d0f924bd47c0904904ea09fc10d93f3293e10947238185219236f47108dff0fe2387210ec6410c76180410e829b081a38ac86d840d053638ac3e484611f020c94841832b27e6527c4c3904308a21dec25380971f6e17b435285350b1a14ea10ec63b053610341b2939710de10a406e94cb03ee041c48d8b931216022410e87690512090ca2743658c820a6c2068ca70f820d949f48f6f1232529c70fd2910c5338747bd8e550f52396a1b2c40d194e1f043828f2f0c8218ec14d86011baa18a48c9928f05e6090c93d86671c3e14bc1b2890a8c53) (q (ReplayFast.packedGroup 6 0xc3c32284fd22e2169448c8e5b01ba032c25c817f0b12162ca16802908be3874220849f214618d47188ce51c6e22bc02b86a3102211b44fe887b1f7211548ab86690cee37d494c8e4b066e3d7a220c4a52862396c27384411c8913f627e91710ce513f648c8673214613f41fe81991426384a186c30d0b3513f61878645123214041fe81990b4a120424c8635115a3eec64c861501961404305862307fa10a40fb85870b1612b425884cd09fa560c5d4871d0d7e0b8c814942893fb55645498d630ad50a2e8d7828a8ad728342b589fc9ac7358c08c8bac9ac72a4c0ea83fb16cd32f60048d628d6b0bbc7ca8f930d6a247a509ca13197a491caaf46f58a162962339c0331d76568222cc6730db6116437a4ebb80121024354830f0c8a1e043bd872d22a626d4387851b2825396e28a8ae917f236be9238cb09b4b0fec6d2462b9316057c79d88ad232e567c2ea862b201d368e2f88c7a9ac70b0c5324cab8be614446b84c99915e204452c8ca515b224445f44c3d96921c9c5ab4c19915e204452281d494930b0c5244bc98be61fa628887e8972f16cc6524adf8b662c22568c5f50be229e253bc5f1169d28ee28a8632944314543f449e98b7216cc4f4894915bd278e2fa85f115bd274636689490b7227824e1cf891292270a4dcd0e5194925ce88c8b6e910b057c807485d82be551a3d0cb132509191607f82bd81ce2c4c6af419f857a0aec27340ff81fe067c3d08bfd0c8a301a3d0c19f17fa1e84442819f13c628944b98a2110ba3cb451089d12146376c4578895154617d460b918b28d121764b9885d1372274631a851515424b5460c49b9915e20445519257177525ce0768973184226e45dd497387fa14e455148858f9a1e8242ecb9710ba2dba3d0c19f01fe301a16cc79d1109067e3d080ed05b2067c07f8c3108460ffc131843d223225cc442ce1d0f2230a22b5c5f50ad51e86442819f05b24bbc4e88a7704c62ac43d08a3a94ef0b649778005242a3e8c2d692ef0846575c4b981b3037e332c87a806d1bb128ee3099245178d22160cf80ff18610b660cf80ff147629dc8518613110a312c5178ab10b72145416195b70bea22b44578fbb112a3df438c876d28d2310c16c8c3e94ef28bc79682c29477067c4e88a3b189628bc5e38ab1137314544dc92569477067c517819f0b723e8c61f80a1187928669238c3e93a3067c07f88858f9a30c23f9d06d1706332a3d0c51514ed1d2625d9123019d1986035924e857f04ec20283c5057d15ae28a88c28a13142464c42df8bd60b7a2aac5152bc10b7e302845b0ad50b6e28580d909f90b6606c8c3d0e4e274427e428b93d2492c50c4265a26e09920cfc19f01fe191414542d58c2616b49258ad08517189c3e982df0516428c2fa959f115e220440888ad080a31d48d682d518a6109c18183b902da1554a0b93d30d7655c43888a3b1ac631ea16ac79105aa4bf45ca42d590aa21141ce82db05aa0b6216fc2df051513fe5e485b324950f5e59187a085bf2f643308c748517191414542dd911a221479b862c85170bdc561419f85be03fc3138cab033e27ac8c792590c1e43dc6778a5f0ba2299408687cd12ae29648b287370be2148c8f68a6b0e4e0f5c45788b30782225446c8ee1287a151a0cfccab0f9a368c57484ff15c6184c161860b0f9a2ba428a95b7116623644568fbb108a16e42048ad90e6e03643938c3d11e613f48d482dd2b5e1d240508a93095a01d411886e90d824e2c1e0801b033e0a2c93589a889ff1454adb88b3115a3eec422856f01da2a6c6e6851515b2294c06c872709fe524416e84190fe5368e161918f24b233bc7d98b97000a028442e879d1c3a30f43c88c5a9957290c31382c3158604fc37b8c7b19561f4a6cac72718e932ae20486a90eda3a0c63a8979115e225438785f1187a0284070851b021a4e7c2734c3d8a16036491f41998a72066242ec423076a54cc92745398c1a43dc42e81e287af18545078a6b0d8e2824284874911ba22343168cef0b5a1e0c532933f03310b7e07f8c3d05be0b0c2fa8969149e22b445780ad1022220493285390dd251f452f42df8c4e198416f8a1b148603b48518f7d0f9a16b43c1873714d617445048eba85bf19842fa8969115e2254204862705be1f3435486f717b21db463d946921450b7e2dc87370bea25a44578895115a2114330862719560b7c07690a31efa17443b68e530e4e51a465c42df81b2142c330861517f22fc4393870107ae0f5416f4cab8a161e0ca3e8f7d0dd22fe464cc7272b5d31f60508c7c987b30f41618a58987b03fc61e8c5f8f9a31d261eccb114b2145461e8be924ae20444578d470c6930f68518f7d0eda1e0c652811920952dbe3ce8e1d18021e4460d4a218b7216b45104a15a5e628524d9c60b13652b6e2d685b315b52b465fa879117a52a4664c879118ad294e30a8ad893671e0ca3e852906be3ef24abc61314a5230614e8f9681ff03fc5fe80ff1366428c46082f7085a189c3e98711154616b42fa92d1115e22e4408886d2ad61124050940716dd23064d9842d0c4e255c4f188c10fa5255e851842d0c4e1f4cab88aa30b5a4b4445788111e36255c5124a35a4864fb24d9ca3505ee2eec4d98aa2946b289425f850b1825278e1618a24936717d472d40ff81fe10b431389b31562103c51a90a313c6) (ReplayFast.packedGroup 6 0xed61da831f0c4e1bda1dac31f00522cf453e80a9169d0c9e4088a7d24662c3a18fc7cd00af5684799805705860024175c14314c90b9616185770012564431882c3115a22bc79d881105ca0bac527898b23650bae0048a49142a2792172c9f113aa4bcc4f642df8f2e3fea0e9c5f52492074a151cfb7285e1aec2cf428d8c96193445e424b8c6e1cc20bfd0392a11015e02b817f0c4e1bdc799891904c616bc0a1417f80ae0a8c31380290dee3ccc1318189049651f40a1862502fe15342668e111b76056ca2b417f80520c3c322862700ae1bdca168f330546098c0a1828d0f3a116c3be947d07fa24843c18421231e0b7c8ff953b13a6032c839909b0a0205fa16fc78328fa00a418786452a021c8c78f81f92a050a3639c8635115a3cec57f85ef02b60a32151c91900ad0a3630b95471702035c0f5428b8c1a3d5432d40578c4e015c3e9424b9422050a02bc05708d9061613280ce828f1c0c21f4057861e19140a38057285a0c3c32293c1005240e40c2842107fa0ed4a9991b1208506161878645084200a40c2900105d64ab47d9418580524f044c4830f0c8a50a47d98455126a191c95381851b7633f48b2945702b2145463241858e72384202bc147061e1914210802928523ccca16805720020bac4708fb700d6284c30580cb1cb640e49568feb0c6a061445788b31932167c40888d90c2a4e2c4fe86e911e60a2a02bc30f0c8a00a4a1681471426032c72d950100ae262412582de80af396ca8080571312092eab98e110487126470941479e66051c18786450b0a4f04a36828d231a0bcc8a983eb04960f041208243136a405a125c30f0c8a454ca3693c10c160ff47db91650496115427b8a5884971a74a1d8ba904962e82146c30f0c8a1614a3693c1028e1084677831f07820b9417782a3051a0c9c0419016864f01d4187864505ca00a43c0877b064e459403186350e7622cc05087f914b213b407a431f8b0a182c1878645084250a47d9921508aa191c95384d506621c5418f4585828e00a450991650c6a32646af84ed81ae27ea0a3c30f0c8a50b40a3428da09a0a32172c2e504823eb2193c2ef03160fac143833d241a009c120808303160a320a3c60b061e191421083fd064e26a438a8723219a0ed41f682a1028e4f0432d8fb308aa08ac27084d5063e0bcc94c8073049650bc252431fa06a0b9481790451c26161c2c292910e7238dc70e8dc30fe2380a0a3c30f0c8a0a844d48715063e08ac0608347028e1acca81431f93521c541878645001607e427682f325323edc18f84db2a0513b650989a90e2a00a418786450d4a396c02bc6351116015a193cf330ef61e043e0830f0c8a10841fe80290d46191c19c8327066e284c2c5920d09da1adc34f90351cb618d4457881100ae40bc17283ec89db284c2c5800b09da1ad4a3c89f88d6b247c00585010c6a22bc40880570d4a0bcc41686bd0b3e126c8df46a5a06a0b94352405783da015a2c5d097222e337c150858a8d470c3c32284212bad1a7e8c682f30496247a2bbc5f50be6277a2b5c877115d152e7f490b688d3178c8e141f9807e2bc20c5c2f305de1aac48f417f8b5e23ca0a1c56f0f3a417c70e40298ad600a4187864502fe0ba40a18d3b05861ad430980c708d222fc6914143861e19140bf82e9028615ac16180290c2610a40fc818b0bc2152c35a80c708d222fc695454b8ea632ec351418b880e10a418188732342183c38482f30e5e3c420bfc1430ad600a42b7830f0c8a05fc8d0918f058610a435a84630ea639320bfc30f0c8a050c2b582c30d6a00a4309856f0f3a38740bf80cb031611a42f98633115a15dc52c418b85362b120bfc409061e19140a1856b05861ad42a580290c2615bc21481f903e617840bf89672692508c0608469117e34ac3ab86a328fa1a7c0c545779f76184c23484af0aee13e235bd1b109d91ad62858c608d471d5c3a98ba905460bd2339cde90af63bb22b5c30f0c8a050c28d84090e1e1aa430587810ef61cb43ad91530d962ea22a5c7cd028511061db92a2887f1b3c36a866683e33f0c35a82f283170f4421f41438c4e1f4c0a1830f285a19120a1c30f0c8a110406f80dd184a189c3e9818b061e1914220851f05862934014856f085250a41da879d08c638743c1947d0c0e07c40fb8dc321fa179c2bd8575172638dc72181432b0907c618786450882037c06e80cb03160b0c014856f085244540f894ff05be289c171957289fb183c471898088c7189c2e889428883189c3e983fd031600a42b7830f0c8a10a422083b521ea05fc439942308c651f494191692bdd118e31380290ade062c1618a4d0ba2296c59b44418c4e11043e9418b8c4e1f4c1878645031619cc21484fd0c0a43f45c9814308c607dc2f386b685bf15ac4eb41f187fa3f342a5896683170c3c322867301be07c41fe80290ade10a421e8f331ff2062c27e86050f060b7c7b54673861e1914a1680290ade13f48c78441076a43d44b3934929fe376c2c5c0c12a05162654e82f289fb00a42b7846d94b6189c4cf44559f66136c3234441861e19141fe8eda887f259c811817f87d610fa014c6730f9a32f4014826280af358c54940298c460c3c3228673214613f48b880dd01be015c1fe81991426396c0148e4280af46ac4d94029861e1914311842903ee428c33983fd0332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c8fe8c7a82c316cc79a415f8be216cc1f99086826f47f416f4123962210d2015c057005610240af81231292181c1318f570329048e02b82f700ae00ac204815f02c2048c09b87cd039a01d42d981ed13a227a49648ab883db16cc0f685f5051507b603a826517de4b245f141cd8c2e16b42d98adb17d61eac659413780ae0584091802b0812057c2d9813708360734a71817318dd073602b802b0812057c0b081230b6604dc2a18617040a0e6499880d713a104de09b8205157106162d98a96824705840158075007e2b7c5689593024602ac92b8b39102a1f343fc945701f5058602b82f7039a185c0c2805702c210243e6844111661fe44568f3b0056057c03a81ed1532492c56c41ed8c2e492c19b4185839a185c02b816108121f3422088b30ff222b479d802b02be061454c8be8830b01d41934161839a185c0f6924b00ae0614015840902be0c7c0b095410836490455e41ed839a2a6c30b82052ab9073602b802b0812057c01f8ad1039a1f340f6945705cb18d44578811246629f20e6cad115de2c3c59e914514f9061602b802b0812057c01f81cd0c2e0b9492581850f9a11043e680750682098a220c6350c6214544f14341915a22cc79d87f913160cde6329395156d06160198185063f0b541d7839d2a810b960e68057005610240af803f05ca1f3403a8263063e22b44598f3b0ff2262c193cbd1272a2f2a172c033030a0b9418fd2d1214e2a5a172c617115a22e479d886d13160b941d7954082bf0c0c1dc815e839b00fc568831f037200cc309924b039a29b41d78a72863f00fc5858aeb2b3e22e4436844903722c0a15cc969160d0a2e6528173248e106c55c42658b662f320f6c03f161d06e68fe805682bf0cf4a394123885a11041d78122824f29bcaa18b048057057c02b812707860ee40158949037207b409b841b05ee538c0b989c283db015c09383c305ee06e40af86172aba2b0a0dcc15f00ae00ac4a482f7040a1664093838b00ae0f0c1dc802b05ee057c0b082052b8627420b0c617082e3d7402b8949248229447ae8631003222e41f9886d05ca4b2c54a415f80ae00ac4a482f7024e0f0c1c5803f15a2048c0e6815f086e48c20afc03f00ae252417b8ad1064e2192091d5931672451456f402b80ae049c1e1803f006616b402b82f7078600cc30983b907160614015812302be5502091c6132662338407795a6805704ec29b83c300660ee40c8830f1c26366467081b9005636ec07e805302461ffc40190ed02c1061630981cd030a538c31888ad1e76262c18f8c4e830b184c20b8185086e3d744358db5157107365688631117221b421b8fa51605057e20d815f110a175415c4185a81e262a0b9c50b01ae4d1209bc5b3189d049e01f80570516072c0e68127026e07b4204833d04ca05cc0c290b90c961ac49c68df883db015c14581cd1e9e00fc204833d03da015c099803f0f9a11520f6c057039a04cc0f68f4f066e0d0422084990a161b3410289c289db3edc85c86b109510d06aca83410c6113362858b96893356542d98b67248a2a2a22ac1ed0e7235c41a0c8ad1e760d02220c5b315ed0cf61818bff1b561632132c18f067a01bc13243b580d25172145c057076a0bdc2e3828a876b0ed402b84251f0e56821e7c6171e550ed602b9429076a0bdc2e38336876b00fc02b830317fe10246d5858d1dbe4e3c3bd872d084a360c124966886832bfc5c48a99174d0cf66fc80cf00de063c85c800f22810b565418399150900fe02b82f70852015c16a830302da13d41dc8bff1e0609249288f4d24aa179c06e858d0386042c424803f21560d120e4c5c7010e072216ac2d50852015c9288337832a00ca18fc4ff15650b965ae8b5b0cb229fa16fc5b317a90b562148f8700ad0a2e13181958f3a38743c882d51575015e02b830f0c8a0ba402b90a3028600a61618057061e19140148627032a03b414d87131e6210143548ddb05d20cdc19e85d1239906561618057061e1914313829b0fa63df438c894f2851015e02b8195058616b40048a64832b0b7c1458fe703290b7e02b80290516463c172428b80ae002401495910586291c187864514b60c7c5218631115a22e479d886d13f6299450d8417246e0ae44c583f30196054451c927f088228f20cac057001200a4ac882c30aee18c445788110f8a293a02bc0570c4e0a2c677862700ae0654145c7cd0ded06560ca805700520c3c32284090f9a1aa4146877b0e5a0b7cac88a4306824474196833904c60a2ca2a814286830d0420b8d1113d50b7e20480570d520c3c322877b051a1cb48a989b5032a0ed488e833905be102435483cf223a0ce451c851b0dea0e6471142df884a1c2416f43cf8f9a290a1dac0570f9a06545218341082e081492089e0868300a44fd41958b720ed430b8057061e191422a83b1032a101c8c7911d021a23a48e9815102b20d042f886a918ba32d419c83ce8683185c1a0419588aa0ec41da8417032a185c18f862713b2006437b859888ab0ed418f8057061e191422a918f223a368c30b95b30c6222bc44a810d080e1aa41468c5318f61db43bd832d0672109438492271b060e043cb8c7e88ab0c7c22a85f515851156313831f076a185c31888af10221bdc18f8bd91586244463d43c1884a091c8ea43b580520ed48c78a7700520c7c59e8f2b0681) (ReplayFast.packedGroup 6 0x162c09a80e101421a74ad188631e7607bc34fc0d719191a7620b92dd1865162e32c8617057200ac34f858b0be20e9434e93308b1700ac34f8e330b151a7e1f98c350be216cc843469d81ae321a32cc2b9003e2d02326c9230c9917be30985ee8b170fcc20b858a8c9b104cad5462d803e5644015801f057218b4b2688631e764f841f99391191918b65a08b2b0be6144434e45ef8b5a25621b2cb2b2c3e2d3a155c3f708360bf41c98a99253a2074050884f0fb6038415594ae85730ae45ec801f026e0ae4ad0923106ca25e43858c7a86cb04dcad0870b057231d415c8c7b0be200ac09b95a1003e17bc91888ad1e764f2c603864d18620fdc457884f081e1aa43b6817315320f64629862d06ca2e52326c70b006622cc3fc88af112a103c354876d18f617c47b1810d01c2028463a80d70a1603da316c425077e08fc1b3922120e9055e1df81568bdf007c59e82b9826e0ae438595a0857318b4326801f0572185c2f788631e764f844bc8be28bdf185c9e4802b0bdd0ae658485f105711936316801f115a22e44368b0f1e76105c9f0862d0056568c5e0462d8c9a04dc32c862d0c9a59344318f3b0c2e21ac44693e1172e26e232cd64d10c63cec9f0886b111a00cc32c85ad12ba1c2c6584659ac9a21ac44688631e764f848538ca48c9b568409b801f00561964326802b003e568409b8f2b16561a743858a768d3b518c31946598cb2142c5a446598be214dc6b888b928b22caa326c50b0e162d0a316c13528d5182e20e8c068bdf25e45e1458782ce2da22a1c5110a8504de09b8ac318ea491c5ec4137803e161c2fa85ef026e2c3a2f7c587040a161c00f92471691161e54d85870b8359344318f3b27c22b622ccc5f52b3d163600f8b0e8b17185c4ac4587803e29f22afc55f029916169ed8fc8832b407427387c12b7904e630285ed09663432089c5c10a52188c0b7859b213e1ae47f884b1132e4cfa00fc195003e4bbc131401f82260654019801f0c4605bc84f85c10a52166c30385930b0a29045b4806d013604e22c2c62302de427c2e085290b36181c2c986b90f36197425b809b24a5044e00f811325e2065408992ef192d044e0ca803324c2007c0ca81130065065600f91e10329143e2888be089eb2044457959e832b0654287844c832b143c30984f5032a15de2fa802b17c22f1c2a1ce730c6513d63099245032b13d43e6819489eb00ac27a8ab08a1f065400f870f08a113fe0158bc689eb1fbc56144518b9a1b4a0cac19523c2007a0cad5a108460a2c0ca861302c5112e92181d4832b15bc1a58194863f37ac78285731ddd044e311816f0b8214a42cd908f18064cfa00fc1131f46028490a810d08a203fc00f8c1709ea001418f9261089513d600f8113194a114460b80d90a163e8c05084cd8b5a48fa24ccca5182e31ec0118cb888a3044c0158441888610a490a860f1732103c09292e505420fb48b68ac91201007e089801f0882044c00f8005242a043422880ff0b4e184c2f8844d08ab111431644518a46169c30985f10056113431688af112a10a490a860f24de3e8c5cc840f021a0494972854705421db41f6898128562402220cd3b24a5007e2f881130056183400f84510ade4bbc9289261088233247418bd918ea0f84629877707ee142c0f082fd072618b4086886088a3007c0898005122a555c22180ff0be248540868451115e18b428a850b18be32c2228c8952c3d007e089860d0be2115492895ed24c20f8420880ff03c2078c08680a108a218548e28c13003e316a228c02b137a1144266901488ab044c00289152aae115407f936109ea126458e44f58be2114224cc77715691156221811288a300ac4de901288972fc400f8c5c888b4364b0f401f85260fc41c686eb16a6007c432876d107a50144c0432794ce204445785b316424492132c77704c9044e193811317e2491c652432795c2044e193811300560cdc40888af214e17c413192ef21dd110661892ef188d044e19383f50be200ac19b8441102222bc4b4811317d111060158a19178d0cde53392d7178d0c9e1938ac325de131c0ca8ae2864f0cdc193841515450d061df921c866f17c4af68adb00560cdc5588ac30be257b448a8adb0c6222c43f184030f9a482c574877723122a4a19bc02b156257b448a94630c610c9e07f83f114a617c41d28aa8863f31ec9778cb485bf1e4455d428b877a575a132c393297907b62f991c083cb0fcc22841cd8f5629f20e4c985157506e6378850f230218b20c2ca2117f1058e0b18bd280630c3c322402b861e19140158031299a015a0b1cc650f562aea0afd241194904deae18be8811f486c0f2405985ee015a01fc30325b500c602b82f7007e057c587815f00620614102815f006204dc02b403182be2a6c0af840903720fd430b85f50c6222e4436927f071622bc4088f1b2ad600c491b808f115a3cec78c80fd021a054402c8057032211140b1856f039a2f4a0b1c163100a252c3eb41b982be06e45ec415f82be09940f6803f02be2b4416f803f05162d2c0e48b11102d0b7e01f8f2b24950a2e3e68b3c84cb00fc53e41edab5207b20e4c05708120ee419e83031b562ffc74081750392009a0f6c15f007e015c8fe8b3c839b0c0c21293af0896234c1bf415f839a07b40af8ae083db08140e6c1cd00ae47f456141cd82c2)) (q (ReplayFast.packedGroup 6 0x17d45b080f7081a230456748e1821a111246fd2c106a1234ea2792f4844710141dc8dab067a0c0c8898bff0445230605087e8917f3cb401548bd8b5a2cb20c2c5a70309222e1ef8093299122162f890a70a46169c945487b9fa600ba43bcf2d005d136626c933e814b116c05240d38c0e116c06948739b3636849fc83cc90c3205c2ec8899294520e6082814a8fbf0bec83345858be20fc44848019115e0f6442794ec888b17c422289788a770efc66987ed02e2237a004c00901da00ba265c3f922de075c08680a10b9a53142c284cb1c8513e62858d6c862f184c06b8169095e13e42bc883882a716fc74d40a59a9e194c2c6876d021a4e1a029c3f70a2a56dc45987f9115e213c4568f3b075616e430b80d7248203e448981eb07b2064c03c8053014a054c18b831b0fbe0abc29d95ae90b30eec11f8e9928723a6a058c29b0161214e851802e81a71c9c33282db0e8e028425686e927b617b203bc07701a646a2421c727138903e628580d701f120b62d7922a904740b45334817874621b442991df1275201690d81e2833b32340ce92dd1681200e54c93e118a51ffe561872918f51ff616f8ae281b719943fe80da8fe348cc5338bf08fd31824a8747db81ae1f6607b8cd703d51f5e79293fc8f8b363c6c685711b0d1ede03181868f370fe485644b587e20e8c25a478187e20e84217475b87e20e84819474987e22ed239dcc291ae62caa39ccaf9241e009a394c5a71ba51c8e29185ad22491c264ee86f518b11c0e3c88c528def0b440fa46f5822e047455f46d58e3210347c046d392c22b0c49c8a7c8d9b184c48485f10eee4364a7046bf8c9227aa2f7c3f10bdd19661f886588d6f22bc90a889525f11ad65078fa114351a961618a6a8d47299c6494419980e1064629469d873230a232cc4150bdd19261fc85f50bdd18be0b781c48c173c34ad145b38e2233a219ec3b906790b6e30a82da8b1b16c4901457784ae1d222b5c3ab14010ff61fe892a8a730fc4324450f8bf251a20ccc401033113fe20b860a89db100429c441f8c8a2fea014c19100510f7e05b88c086bb12e41ae42c383220b0a18ac5bf17550b962f88964840710344c841b38d7248620b4c613083d04d60d9897e822b2a8c3938ad8805f0b9430b8135005e04549788169026a1f34101802f003e04540158315178e0f7c30b85f517ce18cc457881117ea29148b743df8bea00ac5808b0716160fe460c8968862b00ac08a802f040617d4acf88af10222f1c8b793fd08b6173408680a10b0a1f042b442e5822a1632101c115026a00bc9788a9a822b04d43e681151b5e045410186170f550ab65678bc91545045608a802f026a100c2e6820325e200ac5748ad910462a8c9788ab12416053ca778a92844f254c6fa4203822a04d401792f1003e080c09a802f003e3cac97881cc840729ec9238b468403089c8c185cd1361058e51986d9095500be0178bf1022a058a0dcc511248505a654d850f0aed058e0178bf90b6608040dc81350802058c01787770c2e17c409a8169241625e45318b66840300bc27f41b9805e13fc193802f153506161fc820082d306145dd4163805e16320b0c1631bdd00be01781158f9a04d2017c02f022a14541014115826a00bc08a802b00923e8c0b081690142243c2008c17241653bc5d64169805e13b20b0c02f003e2d3a08ac1350f9a007c01781610c2e04520b1cc43041e2eb20b0ca79248e2d0a08acae10f5632e2028c31506264192017c1350f9a17c400f802b02c248540868163005e2d5c30b85b312f222bc44a961f000a171c709402f8056007c09a81610092058c1fb8fa30142485408685f1032214540b486171ae222bc45988950ff203ec07b80cd01a216cc3bb8455022a53bc2a4800500a200bc2b587d9037226720b4c5150056007c09a816102c60fdc90a810d0b661ddc22a897b000a171c7d180a108062bfc1e3808b2416072c58d816910862d020b1cc4b1f4602842f88515165635c445987f9122630fa0b0c01f005605840b1832715d1058e015801f02c217c428a82e50c2e28843d58633115a22bc458888d1e76213c3f185b30eee462455181350842185c1fb8a93078e022c317816308360e4c17e91f1240e0ab41ef462fa4ee18bc50242e5803e17c428a85b305c9058632c8aaf02c22ca232cc5150cb2185c3d58ab08cb317c453885b30edd15ae90a81251f4649bc05a921b09b628ac3fd8981077a4d5222ac5f10c261152293cc3d163508062f88121040113b60158c42857301ac27642018c2e15ac3184137930a30a209ac13517b204dc8f08135199204d463d86590056007c09a82b92ace568491880af0c6222bc427883d115a3cec59e87e918621ddc1008c0719e24cac5ca41158eee149c08a91e684030ea410792ea83731444057863111661fe4457883d0de206e4a5080fb01ee53ac10080d10fb1196615c813518d918be3c387b68c5b1ddc1c98858826b1a7431686170be604d432c84171a9104d62f9862d026a18ba34ec62d082e04d415c802b177e568c4318f3b266e2f6a32cc5110c6518be01595c3178118b62c681358c5a1ca409a462d8056007c09b862d026a2cac2f980af0a22531c432886b1102223431985db0982113c91a8caa8b1705d47a843198c5e0ac20f2c31907b2079209ac2b9026e00ac32c8617082e) (q (ReplayFast.packedGroup 6 0x2f6408e88850a8a145414983f70eda1dcc03b89810dd253ac159874700a21c8439281ab02aa000a066d4dd084e1f7a00fc01f037207340f682ad14861054521803101fe189c3e986bf01990ab600f81b9039a1f345358737141238620f6c01f037207344f5803101fe0c9c52f41cd805e0734851803101fe19642fa875d0fdd07360f681cd0062108c9ce802f214603fc38c888b298a028405e82d121ea032c15685f509ea4ff2156c02f21461d7426641cd805e428c01880ff0c4e2b0c2fa87190fa60734457881118fa4ff20f6c03101fe07b4018802f2ca227d4851861301da03fc7be87cd2aae1db431888b10fc60ab43948bad231232e2156ca9323122ba20f6c02f2146462c3ff41b9803e00c407f81ed03a600bc8518659006203fc00f81b903a707b400489eb149e255c2a141b9806203fc01790a30c2606e4018802f2ca211340f680ff0c4e1f340e987370a3e0ef47248e2307522ee43938ba683a700c401790a3001203fc3ce959f1c3a22bc16f881107f2137454841b99586558463685f503724ff2087c61313ea0024aab879d0c62387445782df10220fe426e86a28047184c5618c7b2ac204842d381d2803f00c407f801f10f6043c52c80d90a160ab41f880232af229ac434870f0ff231f433242ad94863e8c27680a1099a0012087c031003e21ec07f8009000a184c52785f30a2218cc4568fbb021e290c52c919f0f9a1a92087c4151c11007e01880ff021e007c1f8887714b2297c2f881698c2a1054546401f81fe0c3c796801f1486534480d94bb21e9043e01880ff00122d84002865916c200240028613089a18cc4578895115a3eec0878009000a485408687cd089a184c01880ff0c4e1cdc28f8e49088a32e43938ca4821f00240028b61148631ec6368c750c1e485401785a70a46467c08685470f163212066c9bf14c900c6018810f163500c6018810f019a29f40b485f50f9a2c3c7948b3c82d3428c3098031021e033453e85f50f9a2cf42d68f0d12b500c6087816913f60b0c0188b2b1262033439e840f0f9a1aa459e85950eda3cb490a8fa31e1a245c4de83a31ada2c3c08680a110c6219c43786eb0642203410588f715ca21143f182ff0cea03bc3df90790d2e467436d87d482d3043c01790a30c260ab45a78733168217cc28881690c650ab601790a3214e05a645c886d005e043c06687cd167a11243058aff11be2caa087c0cd02d2043c3e68aa3040a301a087c10f019a0ab43e68033137e0022156c0cd02d20afc01587cd05590afe0b4810f019a428c3e69571055b185c7c18f3b115a07349d1820507e22ac20e6c599158505a608780cd02d2073451287cd0b7213fc16641cd805e1ccc97890a309fe19146058c070be617ba0c2c03908b105a67c18f3b10c62f24207810f0c0e03340c281690e1e1aa490a8fa30ab61584050883b121e01d42808637120d0616017873325e255c461c93c918d9057e0b98a58821f033408787cd02be00bc4fa861719de2cb4318864528c6301a0afc9f50f9a13fc85180ed2aae2cb43228aa30c92301a087c0cd021e1f3445f870f13021db40af802f09fe33bc0c285f10f41061652f8c1718f612d4621415f89fe428c0769385021a2214aab815e821f05a4087802f2146073432282ad030a305a0e6c02f2146556c45e410f821e05a61618a4f17922892087c60f0012001430b8b612aae18c445c886d165a2382066c0cd16ae043c85180cd161e05a41e781cc82d3033408790a3161e00bc01885150092039c58987370a4e165491f8d75055e56ba087c2bf021e03340b48b2b1bb600aa0b4c0cd16360afc087816913f614542d78635116623643fc88ad1f7615bc313862501a62d220b4c0cd021e0afc3998a7d0bea14543098633115e20449fe80a1005e05a459e88b10fc61c647be876d0b5a462457f83c722550afe15f90a3005e00c408784b9019a2c6c5a78b2b161e27ec28a85b50c6a22c43f188b311b222bc44a884f023a0fdc3bb94a3209e457c1d594bf064214943c987ba857f00c408780cd0c2614545a78b2b214e169c29188af1046225453e8877294627ea087c2bf021e214c65e42bf8012564416180cd168227ec1b292ed116623640178515057e51f452a8afe86cb0b0c5958b4113f617cc9768169115e2cf440892f1040e29f2087c0092b22033459f8a3b115e204444a8031021e2caa0b4cf0d11d1043e59f8b41040e29f49b08364819b10743228c2112be23cc20e88c11842175c60b851512be191430b84cb0baa17d45518733144a16bc0ad8635115a22c479d889b10160eac0b4924d0afe15f441681ab01a203343c6846b00f2043c43f44cb9182107461085d7182e181428a86450c2e18cc45688af11723cec408886d0b5a2c4c9268a25005e238438c84cb1545175e4af86450bae23ce851802f177628940298c128baf191428a86170be218cc457881114ce2a8c7968645005e1b34512441d883a23042eb88f30bea17c45748cb90e6629ac2dc9241196123ce20e81731961175e7c188210fca035430b8a210a2a175c2fa890f01424f647d18ad88e671ccc01748c19182002432282c30c2e302c6108a2518364bb445788b9102221b41038aa30c1e2382474c3f112492386322860b180e4bc487b88e1182d23067c188210ff203545e482c3193e293c5108515005e) (ReplayFast.packedGroup 6 0x3192029c0092b6e000c00482c3000e22b479d8d7312ee2f4c0298c5a819300242d7856f0586064431380b58802183487b8e13268215744c040318062001406980090052000c1618007009202d45ab85b90c2e18d445688b31e761fe40b98bb900f603e465840b58062001406980090052000c16180070092064405a8595075656dc0488aff077608fc74d8285093e0a1a05ac617001200a400182c3000e01242dc95b7012222b479d817316ce24f40298ba6806300242d786351162202c1618003016a0eac3668cb900622d5c0ad948f10b22ee205ac0090b5e18d400182c3016a032401883ab0122216457f40c9801215bc0c8846c816b00242d786351162202c4568f3b0ade00a400182c3000e01240ad9433291e048c5d3405998a60024161860d0052184c2d7815d0c6a22b4458889b10161f8c05280c8806310046544009801200c402b8a2f00b202d452c83a50a1610dcad3886b000a223431a89bf19dd02d6ad48059801200c402c89fb00ae28bc0018a431f6649bc90a87cd01a6459405a810d000a050c5cd85ad08aa21240968a5e801305540188a4f0012144402b8a2f0fde00120aac60f0062293c2f9800912ae144431988af110200143138a431f6248543e68a590a3e028453591db08c61ba42d689810ab6390a02cc0590c1a00c420781551486078c20b80a111a905560188057000601640038a1b145e1f34535815514720aac52c41558062000c02c800714361f3453580570092103c30b8a2f02d200140aa85f114be248452c80d702be283c35a933f0b7e51ac3b6829f021a140a0afc3bb047e0a140b9807528a105560b480050062000c02c800714361f34535851500ae28bc1fb80490c2e18cc0af88ad115e0f6c79d883d109e05540b9c4210c1a0eec11f8285050e28141b391a70f2e247c21f8497093a0bc436e863682d300c40018059000e1f34535851500ae0124517856f0b5a465c45988b1024623643f18a0f235e258c8c44155941e083c15882b301421ba40708981021a4cea091c8b311b222b479d80030842185c1dd823f050e281436090bd1a3d01660188009000a293c2f986170a2218cc45688af1f7617cc18b8a58806300c4001802f134e01647968b4080b300c4001802f134e214c2f986130a2218cc45887e302aa2cf445c886d0816183c02c8209200a265434680b3089203fc57f8b3317e64b1c59540598062000c01789a710a617cc30985110c6622c43f18155167a22e443688ad1f762d5c02c843716560e841f88aff024613ec5a44155805e269c8fe92f11d662cac5a78265166500c643b80310be600bc205800316c24bc43f48c6d014200bc4d3819c8063055401895c310a618ac001802f0816265405982090c1e40143468c5b01ff0a6c2128ffd0e5a03fa0aac0312b86105c429861305ee30fc4748cb0819b31b4629851110b900c6066803081ff10941348f9c819b214c0b9850b01ae25a420d9551115a03342578c6d1d66315a066cfbb0c26212c2bc889e8063317c01892f118e900c63078853005e000c313844d0a3e31d465285a71f1643dc0df8e42803f1c44802829b294e0c92001c1690f9a03340aa8003006203fc5518c13184217d400f40cd82aa05a401880d3000a16bc0018c130a1618d445987f9058603fc1878191019a100482d860d1f62486c0508b6f288a493a0b4c0031826301c7f1815582aa214c0018a2482ab000c2b78155144a000c01783ff12e50556ad0815502d2000c512802f00062a8c01880ff0bea304c4b488af1022081c60593fd0142475a0aac15502d3000c0b4887b144905a6001803101fe305c2f890a70a46169c35b4155800600c407f8c170e462a8a069d2ef0331007e45492708007000c3e68031003e000c0aa816901fe448406995b722420b0c45688af1f7620449388ae914a62b6457180d90c46210c7f840d3a2420b0c30989610b5e2ba456c863501b21c9c06941698f9a0b0c27680050b5e181487b810d0802416c7d9921b0142448431a85af116622c43fc880b0cca32c428a8653247e316c065924e82ab000c3e6803101fe007c001830f03220b0c06680db214627d472d815512d244ec31a4155915a22bc7dd881100ee49c42ee8ae915b21c9c16d407780ee27d40c88811112a49c4570955f25c5036e4b086cd15c10336211860d08023ecc87b88a50fe5000e00195a101b6033400f803101fe258456194630eba4b12066d5a10006033406dc01f058626fc01940cdab42000c00f82c3006203fc207870f01b61054863886310ca21ac42a888d258a142c8ee894d20d62fa40668c5a81b70b0c38785af18ea46b42858c7d247d034e91f95af05ba22b445980a10dd223747dd87f9298a17a40694003803e064401880ff061e000c0a48d9900ef047408b8ae08007000c00f819106ba0b0c01880ff081e1c3c3548cef0eda01dc08e805101b60fc4863881710ca23b444c884f2345036e2f882c31d0631d448480db115e028444a851b24e501de63d8ca5082a0fc427c4051823a2212001c01f006203fc18784990e6e17c42da8003214601240288c8519620fc40b440518a2a18d445988b90ff221b48638bd918ea36542848665055e39b2001c11d0586148c442918b0b5e000c2f88c7b15e632e2001c5af21c622bc45988b1117220f444a88d9101621b48638c7b190a)))) (q (q (ReplayFast.packedGroup 6 0x1c4c4088c7d03ad00b6016802f8f9a008a016c02d0bea008c001802f003230c461f8969115e2044ab580a11329008e02895a1005a17d400c8003189628bc0188515058618d43b788b1178e1f8c01180591851014600c95a110a600bc07683ff22320b62018c5b9145d00b60048ab1003300b402880190f9a00c41fc8cef0b5a01dc851808e80630024018408f811e18546a3408f8bea0024047946b021a396c225408f97ea1eac884407780120b0c0e9402d805a0062029c77f0e59014600c805100ee17d4029927110222194457815321dd014e00c805100ee17d402988532146290c8c39145143501de0048abb15860bf41f892c7071a2194427802d2abe27ac16185af0121014600c85b900a2014c4298a6524c227ea029c5ad0031014600c8051005a08145214051801200b4018c5b913d500b62d68852805317446d04019801200640168029006201dc00490a312c24b4482f81d3147222c47be8393251900c600c802d005217d40188053230e451450d855717a500a62fa8003005e214c07692d1115e20449fe80a100523eac3ce8719040e2a4470e4029800617d4014402d803200240168051011e01de05280772c4d02962fa8a1b0f9a45943b7408f8012000c851802312c2074a028c5f50062014c047803324c20814028408f8c2625849258a1a8063002400190a312c2074c52182052b423c544fd402d800600640179653000600bc2fa885325a222bc4088029a7fa02844ca95a0803300643038009005227ac16180310f9a00b44f78abb075618d417e88af1162213c3f1805915360fdc047809181f22b8a047c63511621f8c40588ad11360b0c30980a480b30b0c851916b1ef900c6004802913d62b0c3ae84be805b002400c802913d60b0c00184030f9a2ba44f786351166008c54d8dcd1f522a4a011c403004500a60048003005e214c14d8031115a22cc45c802d1e7623644368abb258e262c5618a7d0f9a594457489ef005100c6004875d0c6900b6016802f117221b40048003074a112447d8a9315d23cbca538e2d0e5900b6001802f0012594c561402999d22954549402385364744a584019801227d401483f1004600b44299187003201644088865258e054c51c401980122aec2098a53003100b61f8800913ea184c0188413245d008e01483f1085a00244fa802310a6428c0199261005a016440888af0c62185c028c9fb161e0e8c8a2402da10e29f2011c029085a00243138023029200b457089eb023a1b4c1d18872805b25840164023801227d43098631115e20440148023000600bc206829b0e32014479c93fc80a300bc00489f50c2618c445c886d000656a478a93c914f900a600480230052014485180530f9a023c40888af1cb618d2047c0230052014442990a300a61f34004805915c227ac55d8a9b13de18d4457884f22bd014e0048ac317b23a0c9254051801227d430980310c6222b445788b11e7620443f1898b29a6036c0288403000600bc14d8f7d0e320c941329651169d00a600489f5004600a48518053102222bc31886351d0601de3e68e5a80a7008c01488530012534c3e6805915d2014c2aa4059a14600244fa87f080a700240a48ae113d62ba408e80770a2a17641728a93077626da014c00913ea000c2b786130c6222bc40894d301b600a4028c9eb005b1c8c52f4029880600bc14d8f7d0e32497419289c9215608d43c240238012556c161800303a600bc42986130c6222e4436802900464b1c01895a1132a0824022844920a64274016403180122aec3918c5c805b00245498723175900a600482c303a6214c017840d2232043a004c009006200a461f850b005a12fc618402d8f9a00c400480291896145425f802d0062002401482c30322189c6188c4b01a6145400285af016900b6018800900522cac001800900a200c40148053058600b45e3964d10c63cec9f08c3e80a700c4004802918621f34028c62700a210b43e940518062002401482c300062cac6188c4b0a2a001c02485b92b6e02444568b7b1e761cec4568f3b0c2e0024161800302e6048a018c0090052000c1618031005a012420786a90e1e1cf40c8835d0192002416180310322103c354876d0286014c1f88cef00b2014431a850b194a0474430890880a30024161803100a2103c354876d0006014c1f883a30c1a22bc45c884f10da10cc0a983d9148253b406f810d011d01661d18b4f079e04742c24051881e002416180310d521db40148003005a0124387873d00a606441ae80050b5e014449087790e5a0162028c05102361fba0a9c0291cd1050e004803100a624e40028143137e0b0a0a1c0530012185c1d183f124fe21ac446890900060b0c018802d17e2076c652413f909e03e2047c17b011d03e6a3594d9267d032649087790e5a16e402cd2150ab614dc4d58df71ca20614729405380621f34633800900620b0c0c8813f000600b45ec8635115e213c0298c5300b2457c00289bf18f5014e004819100620b0c09f83ab081e1aa43b6863511621f8c3dd8787000600b45ec8003084a18d4458880b115e213c1fb80091f464854050810d1e7e0c6c0d58b9505f64292018d5a1224200c400180090586001c20081910192001406980530b2a2ccc5878635072222bc427915f169e48ec0a9921520b64d0470988b51301014e00480531dc6) (ReplayFast.packedGroup 6 0x1401a89cd0816180c9e38f2d08723f5430f85c50d164c8c00a8031000a12dc3fd8473010206cc25391a7174900d601a8023134e000c5aa80f38006312402cc00301e64f2201ac031000a008c02c803502d101664439215024a3e8c3f6840b087249845444035aa62015c79d88630069015e00193e12796303a01ac00327923122018c0030062485c01a403180ae1f3c0ab803108860164595816100ae1f2c20b8fa3014201646259401187d055e02b87cb02ad058602c8c3082af015c301803102ae09e42e78d3b00b215bc16c840f006215bc21283ed128a384c6dd81f10ae6383a0abc56f0062015c2e789cd1fa640c4991816100b2055a0b0c081094628cc7e1806d2bdd055e6768fd31faa02cc99184b70142273404080170536102c2e786030ade140431d85ed0a6a1da47ca83ed076a104421281cb0796090417980cb1656186cb1f41558c4225d202cc0590f9e015a098c79d1c39016602b87cb02aa016402b8031212247840ab8b3302622d3a0abc7591f460284018909116223194a008c5a82ab016402b803121222cf48f08c530c5a31ea098c265236a4b1a02cd1e100ae466402c8b5700b204c402b919902c248547d18049021a055c5878aff02aa2d3a0b0c031084a4664301856f08160a6c7ea81e102e604345a783a50eee0584472884f033a53b20b0c5a90eee462457f405982620e941f8805924fe218c79d93e1196101667d18131030a015c02c8bf10092055c0b040598262061420b83a507e21ddc2d4843110ca219c44a87e30f7e1b042d48057242a04340928549089e01640bd41858062109402b86030ade102c14d89cd1faa3cb40f0824702e604340cc8185033b0beca6541998c360e941f88f43086e032c6498bad10d20be428986c711b24cb20c2c417074a0fc43bb831b109e4a7a098d1e118f604c43bb85a91f46015c90a8125009249bc018856f02ae05ec90d8247030a06fc0dd8cff172906162128bff2a260fac18590e1140d05ee02b804902ae4854092840f00621094301856f26d609e49728e4d05de23f47fe809721c2092429a85ed233618e42c7915b0e61055e018856f225a0efc0bd921b00fe2ffca8981b502ad05ee018823f225a485420784252332180c2b7936b04f24b9481882f91ffa025c87085350bda0d048b186390c7645ec251413180ae00c44e68fd518f61ddc2b78173048e005c212840b05363ff49e39411140e3e4c09887851a0e2e520b9c425294e3db429d40578246000c2b780570cf105ae0018bb682d3000c5aa415f8192485202bceb300ad05563bb85a912f5054e0018bf6826f0e9410781e4826308b4022813101c1015e0188057134e110202bc00300ae320c5aa8bf7074a545496c80f390c63cec9f08cae8123143405786f10bee197a02bc0030062102c14d8b550fa6221c3888209132a1d64192821f016603fc63140318122054c90b8bfd02a6024401892f11986485c75980f2806304dc02b856f02a64664048879d242e48548f08c43185216a43c88399006104de0a9809102a9015e02b8153242e02448f080f396564c8440f889d026e310a02bc153012205540798153242e024459589bd00ad03ce0a980911faa02844e68171242e2cac30d80d526424cc4410838b0ff203cc03a85cf0395055690b8c3082a702440a1c11b0247000c624411b800600d2087d01f03ee03b61f0936a81b7180c31088f5221e0782069c00318c5024615e80d319864664048921523c2043460383f1182e30043bb864c81a7000c60f80918122034c15e862127aa0af490a81250f963e8c8f0840f0c0618842b780db1a764b9480f80970bda13f42a8853481b74854092926f1f46478430191990c420c3c2b789cd264602cc0b58737096e1bdc2f6806b00da14d43b084150ade1e7406d82fd071a0d3c96381bf10c6376442a879106b615cc75640db98ca316c1d2872705ad034e04882bd233215bc3ce8cc31e4102460488003057a478421687d307e20c3c2b780db01a6023c9d3903310ce1f8c00193b5196d034e90a810d1f46478420783f1061e109c0b69255199601ac69d870f0d523c743b6925d221642ac1f6838505f60e2c06940db8006485408691e10c1e10b43e983f1061e15bc802876d24ba19348558c63000610b43e9860f200a1db49378fa301660b4490a81250fda04341f8830f084e198429d838908c20bec069d4152065024604880cd8f9a008a048c0030ade0242064cfa3081e183c4c1409181221f4a05ac8631e764f82028c00300a1029600180d701aa303a048ceb30cf1023e00187e080ef000c60f40598a324abc2e784aa80af186c9d140518e3e2f3a018cebd037e3a92017cff72b1500b60018c830f962cf460380d5190a039c39b8d951b0900ae0018cae8047000c641401980061f2c641400998e2000e00480190046000c015802d227e0a6c2148405159900b600c8057000647f4ad04023803200ac02b800323fa189c429861301da008c2fa802d05d21f4c6ed879d132a555c70e80a10c62356c381402d804617d400c805710a6184c00191fd005a2d0459e8511146900b601185f5003200ac02b800323fa214c17482050199008e00c805710a600ac004800314fa0ba43158aba803300bc0168009004600645588c31145e17d41fa82c3187e1854285924712d21c045e388af1886)) (q (ReplayFast.packedGroup 6 0x301a282c50518e9155e2f290568aab450c90945518b621542202c4050de515463ee85d30fd5052e2948531029515263938c5a8a8f1c0c63f45458c02190a2a1c591192a17b229dc4171e8114961db803e8a431d0c6e54517841e048a28ac0ab02a50c6640a88131082214418c430b822e1dc418544cb8a263c8a21ec6b31445092e7ef824a865751840558ace85af056c0ae8b30820f1c348a640b9a4b20cac3e68cc301723cb40a98cc3000a00c421e90f5084607dc05c8f2d020e13f41b385e11f62024c072806b2c021cdc0918049075638a41dd86c302d5041e05c8f2d087a43d421181f70bc23ec45ba8043000a00c466184011e962e4c7d49477020e0c2409582e3071242242e892bf05ae340442f40b9887a43d421181f70bc23ec45ba804308024dac05c8b930536041a05cccc3084607dc20090f50bc24dac7d894bb017110f60028031084610040be8935183a17847d890f700862e6c04a83ed060210f2195ccc302650b5e67f816a820f108c20082d703ee041c1f642d7884610042f0882f21ed02e605f82ab0a3e02e41c58f8b05ad02e605f84230fda0aac28f80b301720cac2658e23019643d44fc924f1c81132e05f82ab0a3e359c06f82d78e6e13f472442ab9dfa0b5c28382aa86170bf408b949a82db008c08d83a502450216212823f02da4b0c9518e55061603748f980850e5912fe25f84cb0865144615690190011119681e88a108c9142e72785731c751426ac1947d11c509462049313084e188430083030cba195437086e50f32560ca3e85ed11c614d41c191d5002e0edc128450387ea4ea2001c003292d13f600193de89f7000c4ed405d8006017227cc0030d310e3e001838e89eb000ca8a44ed8006537a266c003290d132e00193a6897f000c9bb44b58006285a24cc003162d11b600189c688d7000c6454465800616ea231c003184d11860018c5488b3000c62844578006324222ac00314b911360018c768897000c65b444780062cba222c003164d110e0018b3a8883000c635443980062f1220ec003186d0f3e0018a2c8753000c620438d800630ba1b3c00314d10d9600189e686c3000c5e7435d80062f921a8c00317bd0d3e0018bd68683000c505432980062eba193c00316f10c960018b6c8637000c5b1431780062bea188c00317090c160018b9085ff000c56042f580062b2a172c00315590b7e0018adc85bb000c54742db80062e7216cc0030a2d0b5e0018cac85a3000c56a42cd80063282161c00317450afe0018c088567000c54f42ad80063012155c00319350a7e0018b448527000c61d427380063302134c003193909961fd8928827704ec3c18566847717242b4423580e2018c252421f80c24dc2102c093291507c63018f57005d07b62e1861f1fad079648f82f483b7186c0ad85ab117608ec3d391ce83af075c53f80af150d075e0558b5e83a71a0c94a41cd87c244a20e1c00318c60e4c6244133800619e203fc05700620f141a88133000a0c1490093c701661fb457c807f038506f630192fe837301b487f41b39b82111c70e41a380062b9a0abc45b275a03b63e08562819300c4002925301da494205ac0b52c99024630e8998805f015c01880051f46024401784411bda494a017c0b10062001430f85c51fae02c490a80910362103c7d186030062001430f921300ae49bc80385ed0a5e171469d92e5012a032401784852279032690a80910376068c0ab805701621f2c90a8091036206ec69d8fa3081e068c30192e5012a478492e915b006200142e286032426015c24287310b3e23c42bb8456812300c400280b10c3e180c90980571f4649bc80385ed0a5e148490a85c50f9647842078501037a06cc36091a70f0a38d437484db144e162c0648411012206e41d2869c837b00c400280b100ae494c9f18d3a837326f4218886310d23cec46c874b19624f845ab41b38162478401880050c06484c02b8fa324de401c2e281d30371024659e8c7b18da2f64642809118e902c60e680b1034700c40029215037a06c48d381a30eaa06cc4c041a3a34e068a058c031000a171c7d19215024a49bc0e691a7081e1f4c3aa87510dae1b2c78e89810162199c297875f0ec61fec84790030e722e3404a83ed1f9e0bcc01a41cd806200142e39215024a49bc8f08fa30c1e07340dd81b908e6009c04b81d38b26384c7fa8e14839b00c400281cd011602c470541cd9f4649bc90a81251456025c2e391e10c1e072c85781b989524af42534035806a008a0dac003185e1ddc63b4199800606620d9c6cb0916125c2cf923521921e543c241a381160a7a0cec00317ae53dc617419996aa200c657417b8006068a0b9c00329cd05869128b528163000c2308c2f07522e4202bc015270600c400292ef0816058414d842124163acc0bd80b1033205cc3a78f910592015c19483ec833310841f68311242905ce327865706c105860b0817b02e600549c18f2d006200149788eb304e611943e692151f464afc09280b30fda22449a9416182f600549c18031000a4bbcb258b5107ce05820c2c00309762eda0b0c1610e7105ce00a938300620014977817b00ae04940b980310ff600120bdc0310b8e00120b9c02702c3039c4fb41579c1638543d88e1a80af4f1c20581e103ba389c8a1403582d254c421b816910c63cec02b40158062) (q (ReplayFast.packedGroup 6 0xfb41b9830120ba26043aa8b65030905f605d840f0c1e078c39e8059014251fc1f1801982da09a400c807700560364283946e81771cf402c8427081e183c08d86a9057649748ad80bb170605f4070938503f60bf443e88ab0ec63ff41c1838923f6442a17ec70f0a36554a0fdc17d0016005c8ad8427081e17a426984cf1fb607ec99c806d00c23ff43c291a7094902ee08d840f0d520aec92e873d00b2109c1b382fd0bd212cc18890ab01760384185882f02020c240fd838905c6039205dc4270176373a188c73d24c20162185c0e10e1e3c2428d84e685fb1c3c20786a90c1e046c17e862327de409490d944d0f090bf608d840f0d52497400285d1009e42ac80d8fc51bb10aee207873d00b2183c15d817d02ee201215dc40f0e1e0aec5c780df129a1cf402c842727390aee39e8df300b10abe04d8992852b3ec4017424fa2964a22126ce110e863862119c4f11c7d08a60568774842b527ca5b420f9b5653520ffd2e907b636920e1d461158e02ac5ee413f897a04fa0d3c39b184506660cc83ad074e0e320ccc30507460c9a001c00306ca0f3c09084548007000c1d482e4802b485c00a4173811a019c250413f84ba0854157882b119a1be208fc0d32b62023a069c2f700ad023e069808f0fa603e639e8058811f047c21181a3027e050ca13844b06ce0164303808f0c4614a401585ed283a023c08b942708960e4c17e80f91012069c03a807b02d605cc13484b108b613620b9c3f9015a17ec26e80a7061620548808883095d03e61fc8811109e081c07c8268811f0e4c119808f02ba154209fd2ef0265047e0d1816901a6047c08d8123284e112c3ac823305fa0fe40e184ed2a6200ac0f790ad103a04fc134411f81ae00aa089c17b01ae03361618293041e0d7202cc60d06ce09cc3e6827300b2033408d811300ae047c0a7c14f071a0fd4172414f87e20fe417f411f80b209cc066811b0226015c08f838f064e0c4416d82dd060a169c26e411f80b209cc066811b071e044c02b8711029e0b2c4ca811f104e093c1e58e9f1d2a12f4230414f871e1c4420693f3293e053c10482c9049a0a74a4583cb2b81053e1c78711104e011415d914719d205341e58da91d2a3a8c2a0844a823f0f2c69b41138236044c3e6802f071e05cc07e80c70b8e047cb2a912319ea08a469a411f869e0d841a88a9b08264fda089c11b06360b6c3e6813681fb107409b843880a3014423140cd80b209cc3e680fd02360e3c0668199086d03f608d87cd01fa03341c7802f02263c540794113899a0e3c0b9842f10ca204430540fd819a1f3408d802f0e1e044c04784510f9a0e3c78a80d3024601dc2cc816a80b309cc312805902360fbc21480fd24a2023a07ec7cd0c560fbc78a817302a610a4169816d04ae0d6411880cd099a10c4431886510aa20440d1812301a60cdc05588a3029e074422580fd05220a5408f811305de07fc3ce854b1d5905ce0b982ff07f20e321acc02302460d6406943ef8c561f340b6811b0266044c2d780f38b72068a02cc2730c4a1f3408d802f0e1e126431883ef0eda540408d8023097e082410680f30a72016422340f381e6111229cc5391ece4b1a25fd073244634c40a943ef82361f3435483ef004612fc0ccc8631e760662318c51b011627e224cc0e7053f357c052c0a5053e1262312c2730c56189214fc0d9053d189613987cd0c4918b60b68e0a8c571f342324627818e171c6924625804605b426682692756068a30bc8110b69183630680230236048c08d83a303223dc230ac09d07d90ab600480d90559184e0638d230b8f51842e383508c1b1f34139460b83460cdc22545f582ba472221ecce1087a36622f9c117015636647ad8d228983046c103838c895f12bc28384c08be30a84934809f05de3e4c7ca86e28bdf273c82f42d785ae32fa2f2cec90e823ada2eecae1023a2ac22ebc64f2ba10fde177890b05e50c66aea8df085bf3afc3a08ec0840357546f741d9884a1eb20a7c413258e0bf442d8862826f05b40178137071a08041724137826e00bc0b681d9040212e415480c7015e1ddc0a782de826f00bc0b681d904020b741fb8319107e20f44288865026d053e01782dd041e0aa40a74319805e05b40ec820105ba083c1fb84b90552031c05782b107b61e04432884f25d61ddc16f814f8b9a053c69942018bf645120ecc2a9005e05b4057819d05fe17ec0ec8121089a080401780af0552067425c80c71a6507661fb831903b1107e192841f07420ab22e3c0af01560bd2195c2a9065516ee38486f51549012e496804b1e910dde2de893706ee469220ac023082a01da29ec095004d0ea608c83a888cb0bdc01744578a7a11920eac1d50bf2115a2dcc3f500ee048c2258415292916d60d193ed04d116be1c682ff08b2509c22641d587ea4fb40ea841d0242115a230c441057e4e6423045ad8e2a395a2d3cf730e91166653088570eb516561db95e28b27295c5048a1e8b1f2b5c2c5cb1907ea10bc43188651e7620449d28b4d182a4064651455d8aba327a2adc55b190916167298ceb0336372a2bfce531c520694675457d8bc644d22bcc3b126350d1e1a3830307a115de14c9085145115a66858ed68acf1d1439f8e488ac31e7470e92111765065e5868197032606846e2419799ce065c66a455d98161c9c646455b9b2a) (ReplayFast.packedGroup 6 0x95c28e851b0e7a031c2e38d3f1a6e1d4c3ab8d431a821a5433587b50f621b2469e8d451196126c2408387051e331469c926b00fa3462260c6d70e7a1d4c3ab8e151c2e19ac70c86db0552095c34a88c881eb54c407a802b04d2524c3fa44bf8a3a03e2109c49b042512f668480ef1d6d04260849138895f109414d94108453461411444998932363218fc31f0ce615d42b88de287230e4425785750af63622257cd571aa50e466c58d930ae635620d3c299034e2df41c88b72834f42140d344999b0e15cc6aa403180620012237c2a10536030222cc5c51f4d0abe2fe8529234a0abc2f6443b8f223192216c61f1fe10f3e04581268787039c0728069119d0ef6277800086630da419843a78b62384a1b5cd1b06d63b342bd8ee486d715cc2b44343874e338a194c6190bbd05ce0b984aa84df4dfc88584e883e31df41a195770ed50706288844283770ca4b1a83168273116c0ab81390ac612c40408906836f146480e41558b3e12142374127806e1f3c04e87cb006d027e1fa84ca813b021c01b81b703820e2c04e861f0a8a140404f81552042049c2ad8e18824f407c065807527a1027e04e80370c3e07040db81bb03e20ef424c81ed01021514242859b0a6222442f58501061615bc043838b032201d409389a1013e028459e9263086d027e2b781ed079e027c06593d1027f29cc0568b34824f049c06383ce813b12641de8037036e07040dd8033013a38740d9842d090a11fc2be85450bc218842b29099027e0ee492e8628827f15843638b56813b00dc04e91990f3902760e084590f3a02741b583b921d6126401b81b7038206ec24888270afa09bc4488f6d0786039c04c82f0813b0dac0e081b7093200cc1aa90eb01020ef401b81bb094218ec31f8f6d013a39bc19d900d0f8222446db83c3200610ec09f85731c0a510412e8afc827f372c68e8db91b7e04fc6e4443b9c5e34a47008e3d027e38fa1e1d37d078502761b583b921d600cc04384990bae08b404e91f920720bcc1e1c3c31abd027624c81b7038206ec13788910bda026c04e82f9078610ea24cc037036e0704245849d0afa57c401981b30bae43121e7cd171a5a34bc22b8d26878740bc1e743bd806e1f2c0f883c3158607040f883bd07862ba40db841700660e2c21b809110c63cec24c930c87870f0c1fa81c1077a00cc30d81b70716239c82c88631e764f8465884998066126470e84590bae2e9c86286c706a912662ba8e1287870f0c6424459890a11fc245931887870ef401981b703822e541e181b31c3a122c363842d9c9e15d46e343c3972a0ef404390eb0f3a175c1dc822d218a40ba1dec1f1006e0e2c1de8ac301222b621dec1ed00ea0ef46368c75015a035c28380f50fea1fdc79d881120764cda1dec41703da239c9d588631e764f84646430b8c3e124423f857d0b3509bea9b8e63079507c60f88037836e07040dd838b006e0ee41de8087005e09bc9308f4d0066179c7318849029e068c09184150986008c217844b10ca519c30b426f871600dc1dc83bd005e053c137838d088a105c185842e84df00dc1de826f00450d562858dc684df05ac0b484170f02218c79d8051a7c200aa01bc49901f200dc08f8152806f09cc1e1811f224601440b581b70376145c363838b00ea369c6e88e6b04de09ec24e88371cc2125c2458df511d60d547328e670f7219dc01b88d080a310b422c811f078601448918dee885b10b424cc11b0795123630e87da803f0ba400f435186a23a7216ccfe905b111ee9f684c088df17142aa425184a2046a234c0b90fa509e614d8278875b1a9c1d64295a6020a521bbc61f06ed118e0c892788277181c09d43738c0e0dca0e9c6b103a51066acd841888c316443b244558f96046a19bc3372b050ad628982b4862b103418a44518e1611421d6c05f08de08f21cbc3ad07460e5c5b84299853215dc50144478b9215f4a33443b9b02541c6a844399e5a0172218ce991d3e1d1474e41b383663aa21f7d11b0bd90f6e25384a90a3244321e7c3cf091a2bb21e7c0d501ae2daa195d46106550b7e75883cf05bd09c6830837880ff11a48e584e90b3a12c421d401188f211fc9af8011225e013435e80730d1e09c4049802700fe0f6c9b983ef2176402c7e243ef8a6214cc0dc8c8e87b70134897801104e201fc26f8073012602fc32d907680ff01743cf807f20a50f3e75887430e8a3b121d4c6bd00e6187c7e2427188fe11e44fc4011a25e09c40088e0a874f3a6c0cd8dd6802311e423f89f908f600440d28e128023004423c847f26bd004623d912f04e211fc66889bb00223352195c32b17c10e7603194371e4e061a1cdc7370ab6151c787424d849a38521c9cb9f1c190e0e2d883b103590dce3bc932686cb149c0ad897c86a30d4474c43619c2e38643a08e1086bb1d1470843598f8224b21a8c7431d410cde300811a85b33f0c85b82ee80030b6427c889300024aca188c5b122fd0c2e4318f3b27c20a4a17ec1910b750aee20b880c83f71f2c07c41858172023a0bec17d07660ebc1ce8a3082fb15e4a9e404f809e0d9a042c3bf01090066207860f03c61cf402c83e301420062023c0bb0e7a0164818817d1f46061402380b31035011e05d817d1f460614023873d00b2109c3cf81f2830b011c39e8059084e103c08d817703022e6c3f680950092))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf400180bb008e2604134876d015e4bac108801f00ea129425585a50b7e082c3df8033009e1e343c486c900ee231c3768160803f00640a98269015e21a43fc819901f5006600f802903221f4c38880530032068a029c0290046046c09184151276219440887d30006073c37d8c7d0b69007e3e980030c0e4014716840d00a6007a00cc0bb0031013e05d8003084e0f8c4c681b91c9900a60b687d3000600fc0118029086e219440885b50e1e11440118003005205b421b8865102216d40d187d30e1e181c1fa8587200a00242e68b8b0dfa154c09c4029a31e00ba001c00301f21f4a001c4270516046c05c814900064984027802881f31f3404240f38b9e00fa042c11b0246008c0428367089603e4042811b05260474079814924c200cc2d5802881e70e8c21b886710160a4c225811d01f2109c04280f30c460e8c21b88670fc6202c432884f023a02ec023860f081e002437785b70ad60bec0d786c1019201d42528581095503ce1498015010a013c2e881af00ea011c0048fb4810b046c017808f0046046c017808502da03ca042c11b005e068c1498085036a048c225816b14ce097c1d0881307b2214433f41b58526021408d802f03460e342268a67102621440d1844d02360e34090814f02da06d4190820d04120672149c11b055a053c0d1816d004613d4217886310ca3cec408834727c20a4c53382cc868f2d3c5338444855b008c017921502da53541a3800705a62ec409184f507e210cc432889502d24e8c2e985d9055a15642254347881e183c387961c81fb154c8ae40c985920fba058cb1307210056064811b002a032405880bb08d102c605c80b08193005405c80c9223e00ba064c0b9081e25bc1e8838e802b02e407e8347002a180c0644347869e03f607e811b01fa47bc1a380b9071f05f4705434781fa47bc1a340fd80ba02e407e83c908c6382a07ec0fd084e24ca0d3c397034d03f605c80fc821f180c310810e870f054c28b816a869f02e41c3434781720f421a0c4a512da12a2092c1250345061e9f9949f030d0cbe2ff90e6863b17fc1e1831b8136024c27541fd83fa2d3a17fc4f309de359217ac34707a50b96172858f18e50b962c58a9b14f61b1455042dd8a0a31b2168d40f2b190b3ea408071032d0b2630a85ec858710ec65f42ab879a15fa0f5c3f513b1064e69b8d3f0f6a34f2092c117028503fe0868594800f001c3e6802302d205b4048802a800f1f4c03b80070236048c1398981024a054c07f811b0092103ca778193005605ac28683ab077608fc7119075093a0a120c9d1d1068104961398fa3014205a42769401005503fe210811b25e23acc018921526aa057c09287fb2785001e4c0840f000e1cf402c8fa3016601dc07ac2090d1a03fa003c7d300ee046c02b89810eda103c003829b0842135c7d5805d05920bec05082ab255a083438e8169005609a4091953101ae0eaca4680f51112223c4278825063a064c0f542bf9fbe037213ac75f298507ee2b98e4281bf0a6c21282e924e90376210829b07fe418c48292ad2a023e04163832f1e2500fe161836700ba14641688a6b007e1cdc51f8e48807f0afc52182c304ea27ec0fd842706ce24cc4f582ad0196017406e80df007e51bc05080ab14360a6c38c840d191241ec7f982ce807f07ec13a89fb057e290c1c583a5075e00fc5178a0f0302102416d42c386ce296428682c283f70b740fd8a6a85bb09d44fd82dd06ce0b9484889ea85cb0afc52183f51472104c1728399085d0b9615682dd14b21434065805d10d21fe407b80a101561b5450d42dd86ce1f2c535836700ba146452c8a3f0e6e143475a42db860635dc11f866f27ae022485e8f46855b0d9c15682c38f9629aa156c27513f60d9c9cb8a250e7a296451f873701b235ba13ac2bf14860ab44f582752c6d0ab61688a6b03ce0b0c50d805d000e27cc15642d18f960d9a161c2bf148602d452c403f857e290c1c583a5075e0e645178a0f007e28e215fc7cf06cd0ab639e80e70e6e28fc6b7422987c242fa103c60509c907ce1df862c83ab002470881998056141c13441379c2615c4707407d85b60b0c19382dd0452081a004c7cd00fa147408d851b001200bc07ec05d0332440a004c51d0a3609a428e807d0a36120407e80090346046c1c5814f263d002608d8501060a1104004838d05fe0acc2fd80ad055a1f5c14d80cb01ae110c214895105de1cbc8b481f281fb147428d82690a3a03f405681a281fb120428e811b00fa146c0ea82b301fa0b6c09b831a85670d3c09b844081fb147408d851b00fa12040ea80fd0742189a0eac51d023601f428d850102d6075415682ff05a20bd417282b308a61f9c3ad42ad82360afc220838d055a17ec3eb42bf8236053c20e87f901ee10541c78865102211ec23580d9057d0e3e1c7842f0f02107c2298292883b2054434847b071f10743ad82be83ab147428d807d0236140414d838f01ee1fdc40881a308f611042d981d4871f147408d807d09360e3c705449b819610943a98fca8903147408d807d0a3601740cc8e0b00fa147408d83d280fb147428d84c100fa184a1c3c11b005d01f603e851d02da0e1c08d802f1ee10e1e3a984c10a360e1c2128e4c870f147403e84c10a3614040b6826902a6008c0158077015e3ae203ec4bf120612fc1dd84c10dae) (ReplayFast.packedGroup 6 0xa07ac5ff000503a670b835d1c29037685b8fc305e502e667d8cf300bf017c353823c814b000c2ff86ab216618dc39a408f800617fc355824a80ef57d400140738f3a0e6a037c1010662010c29e40158bda153441c40138906430a005c0030c06102c0f080030026102c14d800b084a20bc426400b800602e400a803707a633b400580a50006005403e40598fda0162009c003002a023c5c180370172004c12380a5079201cc0058ced0b9201da005c0030816180c0f080030026005406e800b00e601bc5c1814b0b7a57c206ec003109a000c05c8013002a102c00780170a6204b408080dd01be42e206ec0030c3e1aec35e85a281ab1f2c00140b98006004c120823f1cf600dc00a840b053633b472383cd01aa02e42f583ed05ce2c54298807c8173000c6768037002608fc12080dd0f3a170c0018013081608fc6768037048203743ce861f002a180c05c94710b3502e60018013047e1e7430f8037017200541e68e470b2e1514242834281bb000c00a83cd1c8e102c3019471000601f430f85c30b39035600180150026090473d840b05360f9c7c6808e819b46f400140bb843e400a05cc003002a10e2052c1a70531026e7128dbd0ae63882049c06721fd023e001840b237902162e1800280fb00cc3ce8ea5031217bc6eb401380060054009803729f101de01981890f3a0daa009c00319120054009909d126a53440018c891cf64274a53840b0f960a6c2128ffd00920b647b6838500ee2e3c001840b0c06018497081e303c20b142e483db130101de13f86ab11a5004e9378003002a004c90a40599faa000a028d2d300050126001861f0b7a0aba009c03707a6000c205860303c602cc14d84251ffa005417882ef00260e141bf830901be3484036837721c100de3e78002806b12ec17080ce804739f412d8cf8800701dc3e680350006020c0244003809200d431682770006046c1e68037004601dc042805120060a7c30482291baa27040f040519f4600da024c02300ee02140b6800306ce00dc304803502360f4c0b486b30092026c01940498ade14a42df8b25011a26248a6806700c635846ff8e211b7a035406b8159075900d6001802302360d9c0b68077010a00d41e98ce3001201ec7118327060a0c5c07783f1082e49fc0dd88630b7e3cec9c08342806b014401b80030046046c03b873d00121b5c9af807d009200d402c407d851e0a241e6823f048a41a2028c077001227e201bc003023601441b38023024a36640a2903900ee000c1b38023024a00dc08d83d31b3200241e68143029e068c9b180a11eb6074484e880f082a3cec37d81c080a3000c1b3812500ee3664004803d00864d7a01bc00306ce04940b680771b3600dc021803d1a4a338c07880091c4500de001811b004605b41b381251b3641fc6de8051006e00ca028c077010a26fc0ea402380ee1cf405c4003823600bc04781f30046000c01781a302da01dc042873d00fa1c4402c8587275609a430380090b9a116c5bb8fd90271000e011802f01260f2c001814f02da01f421788631e7601440b44093805e01dc39e8093014a02e60018058814b05b40a78077010a189ca3d8df102f6105c21788631e764f84066409380ee02140ce80930565026e3db815b1b7901f627a8003099901de03e803f0fa6131c03b4093a8f637ba03ec07d02d21f4c001818480fb1f4c03b811b0322024c04d812508064744052843d017201ec374871900f902e6092811b0322366421e814900f633a414d8324814b046c0a181a3032217cc0a9409b83ce09cc16980d50e6e13ec0744093800e1f4a03bc7d3000e023a02bc4ab0cfa058a029c1b1042500de0ad8168805716c4131401981ce27e2003c02b00a6006414d84d701721f3c16980070e3210843e692151f4645cc08187ed0a3e037415f941100da1aac1a040198056183c200936b01721f3c02982d3000e1f04210811b003240e401b933f29a1014e05c80e7005500663e687cf003204ca015c7cf0f9a09cc05c805305a6108400395db00ae01dc38d802b08024d1a03bd063252640da02bc4210f9e0b4c05c80070f9a1c5c38a8f931c9900de3e7811b0f9a3acc01b8715023e057a01bc7cd0f9e183c8b992f1052a0f1c9a59215268600dc0df816280a71f3c3e680b90e6e09cc27d80a51add006608d82730c1e3ec426880191abe49bc3cf840f23a237bc9a0850d0199006605c840f0236474400c40359f46183c207816d01661f4c80280f50069013e04d80931f7d011e29895f080533b3c24b8eca803f505c1f486e7136900660898dee802b485c02b4003802a45dc08d80150006100c303801923d60e1c6f74019803e00a400c800319d20a6c03b402985a613f4a06401f8f9a005200cc0150f9a005420191190032007c00a80b90346000c28a84031a4650c406384e109b624840b1803f0b4a050c09283f903a2204c405904102d5007e08d801501720aa408f801f024a1c640148d23042a3662014c0150172068c0568268803f017438c84b48033411c00ac0030fa605b4011801902a6007c374870f04d202bc0ff8161034601dc00a840f1e96263200fc01902a6008c014811b02460fc40b6843710ca2044023801f0029011e0d181251251007e3e9816d0052006401184370dae095c00488670fc62194427883d02a6046c091846d0322)) (q (ReplayFast.packedGroup 6 0x16e7e38f6d0bae431445b83550f821ed4a20405381aa00dc0298c85006e007c029813302461b1c02d80878a1a31d202dc1551c89014e09983cf003e00dc0ba803302460ebc023c3211c49007e01b846502660f3c0e3808b0676055445b910d0136064c00f80370266022c043833b02aa0f3c0e388b722ce3b0c02387c10595011e3af80fd221a00dc23280c3012e1e6407c86b90bda040c250401f806e04cc0458087067605541e781c7116e443404d91671d861194069807501aa049c02984670f861f0414c80470bd60534196805b172a007c3cb8b1103260b2c05080fb0ff221a421b843507ea0b520c9c0c703ae348a00fd0c91e061cdc00f409b811604cc1e781c7116e459c761875f010212ec88886bb21720dd41bd809b02be1f0c12582371b05026e09983cf1d86022c0e388b722ce12ec35d80370066064c242809b06aa099c6db4193826642620aac49d091609a46e1829903f600ca080c5350375034e0968245033a04b40fb83e102aa0404069936a82ab04b40d18133049612140aa856f0679055609680d5026640840d189a501164cf401b824b093a0f3c0ce820503ee00cc0aa878701aa04cc0c98f99039a0354099855d04c216843da8ec0839b518405681cd022a1f047634341825a269219ec79d03650cee06a8304865f25f43c882c30a923002193ce130f6a3852145c12305150c9620b8b48864336f404d8575091611fc190402b868600ac242809b053e098a015c19900550c8698c8e1c863b127c105431798ea2f645618c85014e31b2189c28f1f8a01c41c442ad855a3872186c0f509d10bbe17789708297052c317430b85863872182c3050a0e144c6584305993e143464641fb83f638da177c52b0ebe09ca070c523023224bc2fc95dc818b4e4c06280e0855b19446dd42a5825a59820fac1f503ee10a45f642a3842208f41594271884606220f8d3d703e104be0a1812f0675045608a8ae884a71c9c55142198d56094a071d1571f5e0862035c06b01c505e60bc883484b30ec41cf8c4c846310941fb421787a647541e841f38a5255da089d47d07a503b6089811b01d9070621381f282eb057c1224127811600a202dc14b024e071c151833d222100a60a5815f0496121424e805b1c7606442b7814b024e00a40d881750f6a38e20bacecb1d9a3b3c22b8dac80b7052c24e8485024e071c02d916702ea3b341568ece82eb070410b8ef080b7052c24e8485024e39c4014814b00b608dc32584850b3e0024093817504623b34747825d0f5e3b543e08ed121923a3c34d8ddd0cd20d2c1a48f93106243a476942378296121402388910b3e12741519111054223c43e187c70d2108c60a58485046208dc3da8e90846f052c24280471122167c1519111054207043e188f08463099c334814b090a0024118869b05de1ed41a58de506923e4c0e088311dea1f0446290d71de505d6242849d1c75016e0a58485008e224414c852f0b3e0024014849d00a6049c0ba82711dd23bc47678de70cf600e402d8e93054644441bd82a12196085e3d98efa80b7096402d834d042e452411b86a105a61cdc77c4217906620a410b9155061e1e1477d427182961214004812704e20a9471082ef853214bc2cf8f9104ce1ed477a82ef170e1ec439f8ef70f823bca177d0951bc90a960a58485008e224414c852f0bd6178c2cf800902be00a4029812706961e5c5d282a505de07043e090cb0f0a007c212873685df19c47658ecd1bba3a3c01c825d06921ebc4198ed5105245d43c24271829612140238891053214bc2cf802900a6049c151911106f60a8486581c1055a3b320e0c7b5060905d60a58485093a049c738405382be052c0cc852900a6581a014c02909220662014c04100521a3c0e082708053057c0a5847f092e00a473b8e7504163f443d78e788053057c0a5847f089e049c0ba8ecd0052082c7e882ad8f5e3b520bac30d0616125c0af814b08fe049c248820b055a09a47e881b102ea0df41a28efb1b620bbc749430d8f6a0c2e0af814b08fe125c778820b1fa20c163d88ef6816f449c8b080b705650bbe18982590a7d09861308e9b2a4a2dfa170cedd0e861d0478542cd82be0c32162ce8704b6340a15fcb13256906ee07a8f7e809f03e40dd4003809e000a023c04700050ace1978002855f0c74001410f821e000a079c0f300050ab61858002853f21d4001415582aa000a14cd5f1000506de0db8002852f10b4001429588b2000a149c35900050a3e1d480028517111c001428987b6000a0f6c1ed000509fe1ce800284e70a5c001404b8096000a138c271000509a62be800284bf155c001424b8a8a000a0dec1bd000508ee11d800281b7036c0014247a122000a122d3d50005090698a8002847b25ac001421392de000a108cddf0005082e7eb80028413263c00141ff86f2000a0f9c9330005078e9cb800283c324b400141d59e92000a0e0d5cf000506fe77380028377484c00141b599b6000a0d3cf070005068e8cc8002833b407c0014199a126000a0c2d08b000505ee83d800282db4154001416ba0fa000a0b4cfbf0005057e30f800282a718e4001414f8b92000a0a5c5c50005050e2fe80028267173c001412d8c42000a092c7d10005048e28c8002823f190c001411b8c82000a089c63f0005040e31d80028203180c00140f98c02) (q (ReplayFast.packedGroup 6 0x44252806509ce4dd4169834b097237bc011915710e220c402280b880cb0004091935f0002004402881230946095c026804f07a20f4c1818425094a19f48628389207e03d426a81530bd9013e027805f809a0112027c04d009e0ecc01f404f800233da022c07b007d000607a804d04ae048c02286b300023f740ff827f0339011606a8257009a07b40008011008a013c02f86b30f6e048c250845b0e6e098c01f80651c9e394c3a18e4280cb16ac5a7815b06aa14846e1405f809a07b412b86b30f6e000460880450022048c0278c0d229a3f7401f84a104ae36046a88d7d1aba0b5c2b988272c0200ca027c04f008a048c12680010e6d013e12b804d00023f7424a8045024600446088737097235ac6c28d7b1afe0ef46be4045892e048c24f8045009e127c0008257009a07b400890a1218a014e35982630f6e02c2027c49f092e014a01ac6cb0da204da000c0350002010412b8011009a048c8a6808d1312125422e82f300c61cb40938033036608c4a044035884200040208257002201348a6808d13121254092806307ee167c0d98262800300dc0088257009a048c02784a1010a12e401a84e700764284952914d05e608d400090e103b100061e8817d1d3a3a5474b8d791d3210c42788000806b004412b804d0246013c250808505a6019401a806b00c20554a7e842909760f441a580b707ca0ccc178874f097237bc040915710e220c402f825d1d163db43d18e8c80bf017c75540b784ae0134027806500d60184a7e84bb0ada1f0417a407d9cfe13bc744406b809a095c0278065006a08a403583d1060601f404687c103f101f612b804d0246004402784a1010a019403583d105e600d411a90e1078101ae03282f30452004412b804d0246013c2508085097645e495394fd095e18f40be842900f900d612b83d3006901960088257009a048c02784a1010a00cc03580b704ae0134027806507a653f410040b780ca15b4a7e80b7068a243434289d30e56552a05bd0eb07a20db4156406b84ae01340918065254a58e42f4914d001a15b4a7e8011009e1284042814f00d623bc17182e7016e033c1e8824904a9033e1a286851a26432c35d817d08aa0d441618ea4816f095c02683d311fe0c6202fc05f1d0902060678ea6809f048c24b8081009e02dc179827b0d6210940f240b7a14258e42f4831c810319f427390a1254a019417986d1011d013e396808e809b00440998123009a0204251404d816e013c12b9127104e013434780f50266048c0b680370022067c04084a9031e10ac091813301aa0ee439b80fd16461ac41c2816702e2434a0c7c1230266004412b804f0d1e03540cf80810952209c0268737031e03f418183b916463e120c7c19f04ae04cc0918011009e1a3c01b80d5010212a489380b707be01340c7873715f203f40198b2300b5067e09981230022067c04084a8833f013c12b8827224e0ba405b804d0d1e04cc091803701aa004424b818f226216220c7c18f00660f5c0d9418fa18a167a05bc45b009e095c8938827009a1a3c07a8133024605b401b80112072039c111829b010212a415c818f016e3de40cf82ed01fa2c8c7cd81b1836600ca0cfc13301aa095c54e82f0831f013c12b8719224d013e040804e82ab000c7a2404f80220554099812309461a0406a8257218a035409984a30d02095c94c86d9153a03d40b6804f01ce0afa027c133006e0bcc81c8169009e00cc0d983b5031d05a6179842505e20fac1508f7902c9055600880810266048c25440299f8a0b3c01f4011805211fc008810a824f03d40ff40cf84ba39f2022c25f02d100a6008812326be05a4091848904bd004606780110052011406780110052049c680402984ae048c233847f091200ec0148172826f03d409b40cf88fa1abc09180f504ae033c09bc6670c6e1bfc36c4127851e082a067c48708fa014e091867d00a500a61e780291f8612ea029cfd9041501160428fc31a01004612b8045024e11fc0089572808b095c09380530246033c23a804509560f3ca7e404584ae192c2388475008a4a9c244810b82464d7a022d159024603d40bd8fd92aa62ddc022811f096608b41158133004e0c8c815810b06d209c41e840cf84ae048c067812700a603d4333868902f63f64160811f026602147e290b7026e3f0c0aa819f206e38aa0aac68902f6048c12b82c102a904de12b80f50246049c02980cf0cce1a240bd8fd9023e021485b8fc509120b048a7813702ab211c19a80cd2b1104de12b80f502461a247ec811f0266033c11283d3024a06fc95b873505be3042067c0f5019d049e09180f50d5e11f43418667019f12c431b92a72c71014e0918257019e019c23f805329f9033e0938123095600440674127891202147e180ce81fb199c383822a81a7065c01f40a78b6e34b204ec0370012027463c8c6917aa029c637409d83d6070c04e8501102a20443fc886501ee414421a80cb169e10440d3409d89ba324a04dcdbb0336384a040c13301020c9c1e78e0a810300dc040803301361274708409b81aa05d41824081893a384424b849d0116122c06a83050266035412f95530cfa431402dc1371c39014e099803701aa095c255809d0942119c09393191d85011e0d8801f806e0354099808101160f3c00f8175024600cc02980471772016c761848b0365) (ReplayFast.packedGroup 6 0x14e08180450032057c01983d300a6016c3e0877b00ba00040748bb880bb017418285b11c85016e02d80678d7218a202dc33702be426485b847f26965512029c6af25363ffc19b404581aa04b40af8033008a06241b8805a808b040c0af8033036658f47b6803f02be00cc09685b11c723714058815b1691005e06a8153002e00640af812d008a040c7d1934b03be4a3c02990991f8a03742458071007e161404d836519b1014e1478fa3025a1abc05d82f30579011600c812d07a60f440de8407036a014c09180450579014e00c801707a6101c0da934b037a04f41e8815f025a015c0b99453020e019c8d390c500fa014a00bc0170032191c80d40178032057c01985e90bc2005c09184e302a648543238981170609d492e8fc50365005e08180170c8e0f4a00bc01901060edc0a9815f29a240c4207898124de007400b81df245a3f12041c6470799006606a8103003217842f3814f02be04b42f4815700ba0c14062811328fa020c1e6809302fe1edc09b949f26c5024e0af8033025a58f46e18093016e0d9472440c58bce17842f48103029e055c182801902be00cc09687c10ac609cc23f917b2c7900660a780c50032040c255845b01aa01741828e431b86066c67240c5820600640af8033018a53d40d9815f018a53d4251812d2a0240e407380d502be1ab43cc865d0f3a0dbc85e82ef0d023db486294a508b60edc38d89810289031600c815f006604b42f085e7018a1e7485e836f0ac6035423e8f6d05e6116c1828b130931031600c80c502ca11f40a541658bc2179c2b190b50ac9052e0af81b0818b00fc0af8033003203542f085e7018a1abc23e85631ffe1f240a5830502ca16c46c6414b8bd21f0410440c5863e128c22d83048033057c096818902fe0da41b1836d06e20064062814b029e040c251868101aa03140af8033060a1f140b2807d80fa0bca0b2c12d1625052e096815f03120da41b1837100320144062c15f0d5e0c4a00cc0c5029e116c00c40c5829e04b40af817f0b96178408184a900e2235c77f801d018a061caa2401982be04b42f085e70aca0064253413782be04b42f085cb22f61edc00e80c4824f3dd406581e313963002092c03718b6315c6298f75019603640f18c00824342c470f41118ac608ec29680471445042e27b82ff046635ba080cfeb0bd9019e03393c481fb050c294858281470224041802681172f645f880a3153500d601b80d505522b0c574808b006a2a4c07e8101007e4c146e6886882032ba40af816f24a640840fa89a5048a2b643cf82530656350a045c0f90a0207fa01ac03515c2040404580e5007d022e0af80f902de022c14a814b24a607d44d283c50abe546c86f4101806e03f607e8ac2806b00dc561803501fb170453e403582be00d44f5816f0116052c92981f50252012201ac19101aa0aa401a8123018e0cac69140358a5203e4154803524da0a4c0f0947d24d63d6c113403595d20aa422d8035018e0cac6408ace81cb16dc068c0851c2501e606a840f01ca2d241d885b707e6021409180790142077408682bb01e23aba03cc40f01ca048c04283b1086e219c3f185b7196201e437489a90eda1efc3a28eae80f30c945a483b1086e219c4058865109e20f443188550b6e26bc1f991e5056e304c14883dd0dde30fc8218c5b02b22a041ad8357149606b40d580d10f1e08e403c811102f103965a483b1086e21a43fc88651102213c41e8cb107e60c1464680e501ee1bc42fb94a1098a2c4c14883dd0bb61bbc4aa8c3f2086316a072c0af1919037e5a780b51949033e30d815b0b6204642fc81db07aa008cae487a7049d02e60a792b080ff03d487384e926f201fc3cb9238816f10947e28fc705b20fac0b240b189de372c2b98e52814b4c6431440818f3a0c2a03ec7371f2a10940c5406b85e608a483793591f2101960f9829880bf04b40fa404f8266011c255404d8086566406040458086083c06f936c80734f9492640358d0e04b42f6835f0dbd008e40c850e803301c477f4011833a2694036831b01c9002608e812113a9000612b8011009a0004004803701aa048c02884a309521a0422f8a9d0db24a640278b2307a200648938cff004605a407392b513e616dc0fe402387a204b42138217173605dc0c0810080330f4407a94a502da0062004c03700120004ab9804d04ae013c1e88085006600441b690dd0559002612b8009009a011412b9107006e013402783d30246124c01a800100220a3494c8cfd00ca341467d84ef0b26048c0008cfd002212e403586e9004632c201ac0390dd21a0c000804d04ae002424986d903a640d402f817b024602143568f8f26ea179401a803f07fa24141979208806b0134035803e80130024249803480bf1a0c000804d04ae124c36c81d3206a00fc0bd8123010a1ab40358f8f26ea0ff448282c3055e011425e8ccc8073017c12b80011a064a9c000810a80471cf428084a50102095c6f780230cf6455c01c887110f20b14882869300fa33ec4688cf280fb096c73f807d24f9020612b874d206a340c743868304b637ba035c12301ea18dc27380110002129403280a5009a095c02783d3061e0f441c58051097201ac6f7802301c60aa4137864708120d8470c855b26260b92035c26b1efa4dd2032c1230002095c026804f07a60f4421283031eb2)))) (q (q (ReplayFast.packedGroup 6 0xbc01f804501ae187405f812c804300bc02280d70c3a00fc05f8007025a00845ec8055005231b202ac04501ae4c9405787f7280220f48a8404b88b6015449080fd00b900a6017803f008a035c30e8fa301421f640ad81ed000900860038029000e04b4017803f008a035c30e81e71002301c025829b0016200c40e882111021fe43f28021291a2e5438e809b04364ab4050930707ce1ba43e090cf265205042fb8c7a80f3011406b861d017d016e672811b19cd011603c8177030205dc02d818b02ee011463a83b105a1016e0c780df00fe2fa40c8804b0016016c1538c7518b6329421b81590b6e4d9443340bf87624cc203fc0df031e2fa40f380e709fe31d458983b1086e2a044318c5b1e7607a404281850a020cec9f380bf0e32117422f807e830b0ec49e8819b1ad101e60c2807902ee01140c784c918e9063e0bb818b95b200bc01f407980f231d20c3d26f200e3e8a03cc0df030e079c03c40df82ee2b6203cc02f01be01e401f418782ee14a407c82a9033200d49378fa3200e041a0c2c1770303001c56c417f8266048c22d80b114660dcc2d6417d9c26046c708417982363682067cc7b019e00ca0bbc17902ee105c9ff8c8c82f300dc63a4177816e04cc01f808504c6053c01b80cf0a0631ba00bc017059103f600b80fc81ab03541974011802e00420b9c0170375023e06a808e802b005c00a417181aa0b0a064c017019101ce06a807282db03542f8416b81aa15720b4c0170a11059e00b8542822b035408a4165802e092a0b1c0d50ab5057e06a852682af005c50e4153802e2a9a0a5c0170a9d051e00b8cdc828b005c9dd413d802e4d3a09dc01711b504e600b816a826f005c812412d81aa3212094c0d51971047e06a8730822703545ab4107802e17b2081c0d515d1040606a8a7a81d3035439b40e181aa327a06ec017023d034e00b8100818b384c70581a519c1012e174800a804b075402581e126f2009205dc7af1cb902de00b820a80ab116c091933f00aa246c14b40b1802e03d4091845b16ee04e40949606803305bc00c40a5802e061204dc66d00150186030947481270edc16d408383220aaa040c30703e101f606a808080e316ac07040678e3a0b8202ec0d502c5016e12c89ac80af00bc80d4055810a4652029c1332a7d014601794d0809f02147cd4047803e0712022c00515a500e601b8c6c803304cc00c402f85ee00dc01740318f3a151c70e402d82a20a92014cf2d18d9009623c8064802f00dc00b802501aa04b45ab4017805200b409680251692143400b80311682272c7ba93ff0cc64fb458d80cb16222c3c408909d10ca112457f40178206005c0998e42806304b4012801701aa04cc0af80330bd2179c2d48123169e4eb4a33845b008e0dcc02b8147009d00b60968025167900a600b812d004a057c0188a7c804b0094096815f002e00c406a84ff0c222c4c0f78f3b10c600a439b80e71ade58dc08a4029825a00b2012c15f002e00c406a8033004a32c46428ae901ae0fd429d402582be005c018813301aa00941ea841718ea2b0c06b850d00522f6418b80ab1186244c2fc87f7008a31ea014c025082e31d428680d70836314c1748c3102be005c0188ac3025a04cc01985e90bc2179c2618c7b0206359ca8081572ac2414c695402582be00cc014803918ea01545ec802505d23d92012c15f002e00c463a9337103a20440998c3129a60fe43cd802518d901164088024807300a41fa812d02be005c09980330c2258dc9ff8f4310c6219406580d70d3e3cec408898b00722fa496b802501bd00e662d8425053642745d38001081a3ff2014c15f002e00c409980330bce2b0c56c80d7266e02d429d881f15360fc444e8ab102760ba40e48ae0804b048c37e4019803e072a00bc0d5005200fc0af803302b6005c0968019004a06243ce8039076236f201ccc530e06378200cc03f002e04b40738737162600642ad8d6e80330ec400c4025804a00fc1d88025005200fc0af803302b6005c30885e9190a31d428683ab076650cc6188b95103a208440f82e9047e35dc41e87f911b222745ec8787056a3d846368c7b091a02840db4025805200fc0af803302b617a40228039004a1e1c7b694a705a232145ec8c750a1a035c2469011014202bc2918c6d036e31ea022c03f02be16c40194039884a005c0af812d004a08fc90e8d7721e20e042e5817f05f20c2484e8f930f6e08bc142402582be00cc014803f02b6011403d8039035a035c403802518e901160148611174e26645ca4029802e057c019812d167a00fc2d883b1003200a406a8b57086e21a44338837101601140288aff14961b1c03d8ccf04d90146096803f076210dc43488d90ff22194427883d084a057c11f921d1aee0e040bf8b2b05f60c2484e86ef0f6e235c5878b4f056a01445a04045825a2d5c21b88670fc621a446c87f910ca20f45a4850d0032057c3c38f6d0f7a1b1c57f823f294e2c3c15a8b410246388a014c03f025a057c0c4879d16660574b074019825a039c5898d60802f054c06a8045002e00640af805300b61abc141802880b7040c00b80450032057c02d805d08fe00a402d8067008901760af80a480b7040c0af80330f82016c7ec805c80b7014c02280170032057c23f805b029249747e2807101a5016e0af812d076e0ce40c4819705d5) (q (ReplayFast.packedGroup 6 0x440412b898705950156280806f00ba00ec11e403d839e001c00680330b62003c0a780250086064400d806705ba01bc6fa8f01130e09f472f401b829e03e43e08111047604bc01e801b006100e6120833b1dd5009605681cf0022558200dc427060601848c84011801e01d400680330b620ec421b8867101606bc1c1811702a20574206800f008630e462b878321fa109c181806103f24642007c00d006616c4003800f0086004403483b1015210dc432881109ba0094649814f00360ec421b88671016218c42a803918720c442fa8151054a315a01cc05500b9006e0e780c7015e006a012c00700d20ec421b8865107a2044431889b0152003401980110086003c2d881cf004a01ac04580ab007245141328c430ba6175408684090b1a31741819071052228dc15886e9041a0cdc19f876d076e2aac5d6406b804a0ec421b88670fc6219440880a90b623df43b68d4f155631745d6806b014225040e880ff188501ae38c812302f60acc22f821080d30044007800d006601ac0348f7d004a1db40118c7a80d3073cab08043001e003401985b1000e31b4289806f00e201a403bc00d006616c40e7819118f637ecaf24071839e06440a78c7b1bf6046408d8d9e803701bc6a58cc70a021d0c254801b03723532035c00d006616c40e7806b018e02bc19d806f9a5a046c695406b8022010c00680330b6201ac08c84c32512008c40a88130eda21044058d9d0ca62f646188b9518a6102419b83b7084e0c0c374931680d7003c63d8025824602e2008c3f50086003c006803301f20094091806b0e3201b405080bd00de129400882a308ee3c82037c00d0066113c22d807118f501b67be876d0e32048c1fa800d006600a41868c7b095a17e408c832918e901ae1fd83f517b100961fa8c6d015a0fd4021800f001a00cc00380691eca17ec1fa8043001a00cc21381a701960094b21880f072a31d2034c5b1039e06440a78d2d00ba031c9f98427054a0514048830113fd010e0018043169e029403183b1086e2d04032d0fb10c9018e0018b3c8087000c021405d8f3a2d640924055884e41c4174829d0279003e00680330b62090c007404b81261492007c00f000e029402580a9194a1434708404b801e029463d800f014a02dc249808f0096121c0068033000e17e42618c7518621434085828d19ca3924065807b172a058c46186cf0852454c6cb8bd88097000c5a7804381522cf2007c003008604e45a780a9001d010e021833b03c6069c074841100963922021c33b039e06440658139004a04646cf8dfb26bd00960038c931eea31ea00dcd0f01de03c468a400f8006001c0e78191166a04fc5a785131a5604646fd8d9e801b07b407c81cf0322021406e801b004a010c006800f090a11cc0cb950303e6034a007c003039e064414f806500b9003607c81ed00360214012804301ba0644006800f2a02540c2488485014600f414f80772101010e04280dd039e01b4294829f020e121404b81970086030a012c2a5068202c200dc08503da001c0e78191003600940319261024a0e7c03480c700aa02c410d926101f2021462289ff260e003418387c10e0a059c21f862880d349840588e0b079a19b40578d2280c7006c04281ed039e000c07c8ce11c2606842db8d99169e14a408380632a06010c879406381f201a406940258006006c04280f901ba073c0c88ce11c2603140d085b707a20f4c6cc9261030601bc1988339169e540c04c80248037000c07c808501ba07b40c8806309221274035801b01fa24fc04694fd001a01dc45b8ec304021f040b382cb1a624984575407780060f449308393169d01ae07c81cf018e522c1028097020e14a42c8806d0c523b0c0d3900d0f824b3200dc08501f2037424e84850922018c0f681cf00d622dc76185910ebe04ec03b801b0f0602bc053809c80ef0a1c3469075062a1e12035c089010a03e406e849d090a07b40e7819100d641fc3b3809b0f8618a2035c27704fa018c0e783b701623114084813501a601ac03b40b1883203a40258e18815f02b40558be08123024445b409b800607b407c8191079a1d9c930836906c61ea406481190a522d3a048cec319a211dc144407f8176396203cc363232101b600181cf032237ec02ecb4f0b6e579202ac1cf03220f3410a818c8097058c9ff816a808b048c042804a800f04b400380a9025100e605589408053116c091814f0329009e3c183370dc2053c22d8ddb114e081c237910a800f04b41d880a501c24da49f64003800600dc003812c800701e40014007800e000c03c8055006e31b40f680a5019d000e022800327c23cec4319637000d000e00180370259000e01b8055007e00e407a8133000e011428681cf01ae009c001802902ea098c2d48c7b01624cd40bf87c10221009e02a803f0072048c01b8007008a143406b845b18f617e44618bd9004e05d413140278266001c02280d703ce130c2d489471862363462982e901cd000e09181e7207254040018155004e01b42514055800e0114056891328021fdc1ea931c800f001c03f8054800f001c02e407f80fe001c02280d70c3a02d420b8f4315360244a0083f1075e0284558866d152501fe003810280bb00dc5614055800e011406b81e701ce03a408a8d6e805335a408d8d668043371408d8dc2800f001c02280210a1a) (ReplayFast.packedGroup 6 0x2007c00d000e494c000400d806e0024001800b00021e74019807d1c3a151c3fe8791024e2a42005c00703460002004c02f000d000e09180088003002409180370006001c0178b3d14fa2d0403280010006002c01f802f293229f2005c001000611242088b111e1a00fc57f8437077e44b41d28b2b060635dc2928bff0016118407c8409002e0882005c001124e00fa004c00502c9001e000803e800b03cc000c037000a00040c8814f000e463c0e08e47079a42a412380330f3a03a42d88ee501aa3b82003c0090676001c01985b102f9001e0048001000a0cec0a7800703222b0c1d8800b00ea03f4044843727a221a406587f901f6028456c80d9154610a40b692fa8017001c561800b006a2a6a005c0090002001419d81430a52041c0a7819124c2002c02d93b728fa24744d180ea801700141d8800b24c200040a18529020e053c0038191001a0f441e6947d0f060484076891d091e19b408a807e801b00149308001028614a4083814f00560244247801306e6381a005c139000100260528000800b000c59e8003000e29f4000814f0286037400180010286001429481070322103c02282a7029e0ec40c38fa320b6002c3f6900902be055c0a98e290b0a0dc404140058002053c1d38032800300040048409001a003c1098005010a046c3ce8e1d02e208745484005801a0004818800f001210241098fa324de00440de812b00b2384c05985a50b62001457a90d108e6087c02782cc80230024006800f037a3e8c2048213000203e40c8810f25ca23e404b8085020e118400883b11c26387470587a50672386a008c00f001a3e8c004840904260644000810f11f2021407c936b048e31ec2db91ad1b01003e0018b3d00060ec4007843710c63eec5a785b70002004400a803300062c6c5a4815f0c3258a200ac003010a03a40af80e716263642008c0031681003e000800d0012102407c800f04f2410a007c003169e0004007811300062d042db81910a260394019818902ba0082007c003166500360038ac3000e2b840038103076210dc433880b10d21fe443288950b6e00240068001000e2b3c28980d10bee16dc00380330036109c15281a702a2032c52580f715261014a30400d80060052004c0030002001c0c8800d169e16dc0078a75029204045388513001205e46cf400f800203e40c88fa3242a0144a6a957b020a4c8c25b8106801b0034123805700a252ec0ce400d81f20034007801d001e046c00881ff006500760c88149000e17746d0400f800e16dc5704001801e007400080228023001c2b78011005a006a011c00703da02dc00d85a5054a05440068011876200442ee81aa803b000c0078015800e29f2000c00f000e064409181ed0036109c8388015034e0264108801d066e1dec0008a92803b0c0c14684090e321f040fc935f009a3c5a00dc0070ffa04c200ac1ed081203e421382a520e2012c0d3939d02d2094438c93388023202c4338436801f000c00783b1081e0044109843710ce1f8c4058865169e16dc07c81910226048c7968fa3019a49bc06e8b0f014204346ce8aff003a2cac00a87770ad6006c8ec84b11c96159c92e811e803b0edc705401b876210dc43387e310162194427883d0b6e0474377856b035e0f743a280f1146d0046001800f00222d3c0f680110066000c1d8843710c62ccc5a4889b02ba266a008c3b10972064412380db1f46028470583cd066a0c3c3238def0dd213840f68e0d16de0584071400f881e018c123821301d2058c0f6879d0a8e3b22006cac3000f000c003801b015200441d8800d006616c40078075086e219c40581af021a0a2c5a7838302ba054462e8df301964f442868ca4803700440078075001a00cc2d8801d00360eac1fc8117098606bc404881103a202840148c7a803b0044007800d006616c407c8007039e0644204804300460094013801d010e01ba013c1cf001a00cc2d8800f0022010c01280231efa31ec3b68ca7125d007601d9431009a030400e84b302e602540a391f90a6a0fb409b808104fa5532012c123029e116c0138ddb0f0600a4838835304764ae487c8072804700440508029015602845ec8011001a00cc7be802318f5006e008800d00660294616801b014202ac5de8f7d00471db403680228037000c007801b00762c7c0088075001a00cc2d881cf032230b417e892f1026202c44b81af0352143c72381510eda37cc7be90728037003401985b1000e30ac286806e8023003401985b1000e073c00880c7015e006c289806e803731b400880af039e031c0078075001a00cc2d880070152027c03785010272324a008c00f00ea001c008801b0152027c649401b8022003c03a800d006616c400381cf032231ec08c801b18da02b428996431026202c44b81af0a1e1ec40378e4f1bf6046c6d9401b98da003c24f8011001a00cc2d88007015a144c03b806e80231034007800d006616c400381cf0322053c01280110036125c1b98c6d0a2601bc01893f3293e0814a45803b130e42744d080970d9e0a0410c82028023003c03a8007013e004200dc14f00860094007800d006616c400381cf00aa006c01c804127e6527c102948b012e0cec0a580311db2109c03c8df280730b74037401b800e003401985b1001e00940a78043039e0aa429b8055032200e401e801b041a))) (q (ReplayFast.packedGroup 2 0x6c00880528003007400c8001001200840a6400f8002003c004800320a5008600c800f00220034000804880270fa4009401f87c2004a00ec011000e001402340018022017c000401b8022007c0034019801e52ec00bc00d000e57b40004015801a000400c800680270034003925100010046006800702de) (q (ReplayFast.packedGroup 1 0x146fe400b84b6002a006c01b19c1002e0088dee800f003c00f801300220b1a002c001001600340028017283500060008007078a0052008c001000e) (ReplayFast.packedGroup 0 0x1a00140058001000600240038192800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35493 : (runProg 6 (evenMask 217) (s35493,get4 s35493 0) p35493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s35493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4940,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7414 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u100 Z176 100),Z3672,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1031,Z5075,Z1031,Z1031⟩,⟨(R u100 Z1849 100),Z5743,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2551 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,Z5209,Z1278,Z1278⟩,⟨Z2030,(R (R Z6823 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2764,Z7799,Z2764,Z2764⟩⟩,⟨⟨Z557,(R Z4522 u103 103),Z557,Z557⟩,⟨Z1408,(R Z5355 u103 103),Z1408,Z1408⟩,⟨Z2217,(R (R Z7111 u24 24) u88 88),Z2217,Z2217⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,Z4973,Z923,Z923⟩,⟨(R u93 Z1581 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1865 100),(R Z5818 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2588 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,(R (R Z4186 u63 63) u127 127),Z478,Z478⟩,⟨Z1333,Z5238,Z1333,Z1333⟩,⟨Z2083,(R (R Z6933 u16 16) u80 80),Z2083,Z2083⟩,Z2791⟩,⟨⟨Z580,(R (R Z4620 u63 63) u127 127),Z580,Z580⟩,⟨Z1424,(R Z5391 u103 103),Z1424,Z1424⟩,⟨Z2240,(R (R Z7195 u16 16) u80 80),Z2240,Z2240⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5007,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5633,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2478 128),(R (R Z7459 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3774,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1138,Z5143,Z1138,Z1138⟩,⟨Z1946,(R (R Z5865 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2628,(R (R Z7674 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z504,Z4314,Z504,Z504⟩,⟨Z1355,(R (R Z5284 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2156,(R (R Z6977 u24 24) u88 88),Z2156,Z2156⟩,Z2843⟩,⟨⟨Z611,(R (R Z4689 u63 63) u127 127),Z611,Z611⟩,⟨Z1450,(R Z5435 u103 103),Z1450,Z1450⟩,⟨Z2272,(R (R Z7298 u16 16) u80 80),Z2272,Z2272⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,Z5042,Z998,Z998⟩,⟨(R u100 Z1753 100),(R (R Z5697 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2517 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3854,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1173 u24 24),(R (R Z5177 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z7714,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z533,(R (R Z4418 u63 63) u127 127),Z533,Z533⟩,⟨Z1388,Z5321,Z1388,Z1388⟩,⟨Z2182,(R (R Z7071 u16 16) u80 80),Z2182,Z2182⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4913 u103 103),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z7351,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4946,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5554,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2362 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3682,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1038 u88 88),(R Z5080 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1853 100),(R Z5790 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2555 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4118 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z5215,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,(R (R Z6827 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u126 Z2771 126),Z7806,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z561,Z4535,Z561,Z561⟩,⟨Z1412,(R (R Z5362 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2224,Z7138,Z2224,Z2224⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z931,Z4980,Z931,Z931⟩,⟨(R u93 Z1593 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2440,(R (R Z7440 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u8 Z258 8),Z3738,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1095,(R Z5119 u103 103),Z1095,Z1095⟩,⟨(R u100 Z1869 100),(R Z5824 u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2600,(R (R Z7653 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨Z489,Z4198,Z489,Z489⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2809 u63 63)⟩,⟨⟨(R Z587 u16 16),(R Z4634 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1428 60),Z5397,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2245 60),(R (R Z7227 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5023,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3795,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1143 u88 88),Z5159,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R (R Z6733 u16 16) u80 80),Z1950,Z1950⟩,⟨(R Z2651 u36 36),(R (R Z7683 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z508,Z4350,Z508,Z508⟩,⟨Z1359,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1359,Z1359⟩,⟨Z2160,Z7011,Z2160,Z2160⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z615,(R (R Z4706 u63 63) u127 127),Z615,Z615⟩,⟨Z1460,Z5443,Z1460,Z1460⟩,⟨(R u100 Z2279 100),(R (R Z7302 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R (R Z5050 u63 63) u127 127),Z1005,Z1005⟩,⟨(R Z1787 u36 36),Z5718,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2522,(R (R Z7505 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1192,(R (R Z5189 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1974,(R (R Z6787 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2734,Z7735,Z2734,Z2734⟩⟩,⟨⟨Z542,Z4428,Z542,Z542⟩,⟨Z1392,Z5328,Z1392,Z1392⟩,⟨Z2186,(R (R Z7075 u16 16) u80 80),Z2186,Z2186⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4917,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z7370,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4957,Z901,Z901⟩,⟨Z1553,(R Z5562 u103 103),Z1553,Z1553⟩,⟨Z2382,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R Z218 u13 13),Z3689,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1042,Z5084,Z1042,Z1042⟩,⟨(R u100 Z1857 100),Z5797,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2574,Z7598,Z2574,Z2574⟩⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,⟨Z1315,Z5223,Z1315,Z1315⟩,⟨(R u8 Z2045 8),Z6865,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u126 Z2775 126),Z7830,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z565,(R (R Z4551 u63 63) u127 127),Z565,Z565⟩,⟨Z1416,Z5368,Z1416,Z1416⟩,⟨Z2231,Z7154,Z2231,Z2231⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4991,Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5607 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7445 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R Z1116 u24 24),(R (R Z5126 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,(R (R Z4249 u63 63) u127 127),Z496,Z496⟩,⟨Z1345,Z5254,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z593,(R (R (R Z4646 u63 63) u103 103) u127 127),Z593,Z593⟩,⟨(R u60 Z1432 60),Z5404,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z7259,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z5029 u103 103),Z985,Z985⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u113 Z2509 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3818,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1147 u88 88),(R Z5165 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R Z6752 u24 24) u88 88),Z1956,Z1956⟩,⟨(R u100 Z2666 100),Z7700,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z512,(R (R Z4368 u63 63) u127 127),Z512,Z512⟩,⟨Z1370,Z5299,Z1370,Z1370⟩,⟨Z2171,(R (R Z7056 u24 24) u88 88),Z2171,Z2171⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4719 u63 63) u127 127),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1464 u124 124),Z5450,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2291 u124 124),(R (R Z7308 u24 24) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,Z5060,Z1017,Z1017⟩,⟨(R u100 Z1799 100),(R Z5727 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2526 49),Z7513,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3868,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1196 u88 88),Z5197,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,Z6799,Z1984,Z1984⟩,⟨Z2750,Z7776,Z2750,Z2750⟩⟩,⟨⟨Z546,(R (R Z4468 u63 63) u127 127),Z546,Z546⟩,⟨Z1396,Z5340,Z1396,Z1396⟩,⟨Z2197,(R (R Z7079 u16 16) u80 80),Z2197,Z2197⟩,(R u60 Z2950 60)⟩,⟨⟨Z768,Z4928,Z768,Z768⟩,⟨(R u29 Z1501 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4962,Z908,Z908⟩,⟨(R u29 Z1564 29),Z5573,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z5097,Z1065,Z1065⟩,⟨(R u100 Z1861 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2578 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z472,(R Z4158 u103 103),Z472,Z472⟩,⟨Z1329,Z5231,Z1329,Z1329⟩,⟨(R u100 Z2067 100),(R (R Z6905 u24 24) u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z2780 126)⟩,⟨⟨Z573,Z4607,Z573,Z573⟩,⟨(R u60 Z1420 60),Z5383,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2236,Z2236⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z959,(R (R Z5001 u63 63) u127 127),Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5624 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 Z2467 128),(R (R Z7454 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨(R Z1121 u24 24),Z5131,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,(R (R Z5849 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z500,Z4256,Z500,Z500⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨Z2145,(R (R Z6973 u24 24) u88 88),Z2145,Z2145⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z601,Z4652,Z601,Z601⟩,⟨Z1442,(R (R Z5414 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u60 Z2261 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,(R (R (R Z5035 u63 63) u103 103) u127 127),Z991,Z991⟩,⟨Z1737,(R Z5683 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3829,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1169 u24 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1964,(R (R Z6767 u24 24) u88 88),Z1964,Z1964⟩,⟨(R Z2676 u124 124),Z7705,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z518,Z4394,Z518,Z518⟩,⟨Z1382,Z5314,Z1382,Z1382⟩,⟨Z2177,Z7066,Z2177,Z2177⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z696 u13 13),Z4906,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3642,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1024,Z5066,Z1024,Z1024⟩,⟨(R u100 Z1845 100),Z5734,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2531 49),Z7536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4074,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1200,Z5202,Z1200,Z1200⟩,⟨Z1999,(R (R Z6819 u24 24) u88 88),Z1999,Z1999⟩,⟨Z2757,Z7783,Z2757,Z2757⟩⟩,⟨⟨Z551,(R (R Z4510 u63 63) u127 127),Z551,Z551⟩,⟨Z1403,Z5347,Z1403,Z1403⟩,⟨Z2204,(R (R Z7107 u24 24) u88 88),Z2204,Z2204⟩,(R u126 Z2978 126)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4932,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4941,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5534 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2359 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3675,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1035,Z5076,Z1035,Z1035⟩,⟨(R u100 Z1850 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2552 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R (R Z6824 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u126 Z2768 126),Z7800,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z558,Z4531,Z558,Z558⟩,⟨Z1409,Z5357,Z1409,Z1409⟩,⟨Z2219,(R (R Z7112 u24 24) u88 88),Z2219,Z2219⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4974,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5587,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z249 8),Z3733,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1083 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1866 100),(R Z5819 u103 103),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2589 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z483,(R (R Z4187 u63 63) u127 127),Z483,Z483⟩,⟨Z1335,(R Z5239 u103 103),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2793⟩,⟨⟨Z581,(R Z4622 u103 103),Z581,Z581⟩,⟨Z1425,(R Z5392 u103 103),Z1425,Z1425⟩,⟨Z2241,(R (R Z7196 u16 16) u80 80),Z2241,Z2241⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5011 u63 63) u127 127),Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z7461 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z295 u72 72),Z3787,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1139,(R (R Z5147 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1947,(R (R Z6716 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u60 Z2633 60),(R (R Z7676 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z505,Z4328,Z505,Z505⟩,⟨Z1356,(R Z5285 u103 103),Z1356,Z1356⟩,⟨Z2157,(R (R Z6978 u24 24) u88 88),Z2157,Z2157⟩,Z2846⟩,⟨⟨(R Z612 u80 80),(R (R Z4691 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5436,Z1451,Z1451⟩,⟨(R u100 Z2273 100),(R (R Z7299 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,Z5043,Z999,Z999⟩,⟨Z1756,(R (R Z5701 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3856,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1186,(R (R Z5182 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1971,(R (R Z6782 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2719 113),Z7715,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z536,(R (R Z4419 u63 63) u127 127),Z536,Z536⟩,⟨Z1389,Z5322,Z1389,Z1389⟩,⟨Z2183,(R (R Z7072 u16 16) u80 80),Z2183,Z2183⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4914,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R Z5481 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z7362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u100 Z187 100),Z3684,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1039,Z5081,Z1039,Z1039⟩,⟨(R u100 Z1854 100),(R Z5791 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2556 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4119 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2039 8),Z6832,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2772,Z7818,Z2772,Z2772⟩⟩,⟨⟨Z562,Z4536,Z562,Z562⟩,⟨Z1413,Z5364,Z1413,Z1413⟩,⟨Z2225,Z7143,Z2225,Z2225⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4985,Z932,Z932⟩,⟨(R Z1604 u127 127),(R Z5600 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2446,(R (R Z7441 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u8 Z261 8),Z3756,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1101,Z5120,Z1101,Z1101⟩,⟨(R u100 Z1870 100),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2602 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z491,Z4200,Z491,Z491⟩,⟨Z1342,(R (R Z5246 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2813 u63 63)⟩,⟨⟨(R Z588 u16 16),(R Z4635 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1429 60),Z5398,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2246,(R (R Z7231 u24 24) u88 88),Z2246,Z2246⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,Z5024,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨(R Z1144 u88 88),Z5160,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1951,(R (R Z6736 u24 24) u88 88),Z1951,Z1951⟩,⟨(R u100 Z2660 100),Z7688,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z509,(R (R Z4365 u63 63) u127 127),Z509,Z509⟩,⟨Z1360,Z5292,Z1360,Z1360⟩,⟨Z2162,Z7016,Z2162,Z2162⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z616 u80 80),(R (R Z4707 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5446 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2281,(R (R Z7303 u16 16) u80 80),Z2281,Z2281⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R (R Z5053 u63 63) u127 127),Z1009,Z1009⟩,⟨(R Z1788 u36 36),Z5720,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2523 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3862,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1193,Z5193,Z1193,Z1193⟩,⟨Z1975,(R (R Z6789 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2737,Z7741,Z2737,Z2737⟩⟩,⟨⟨Z543,Z4447,Z543,Z543⟩,⟨Z1393,(R Z5332 u103 103),Z1393,Z1393⟩,⟨Z2187,(R (R Z7076 u16 16) u80 80),Z2187,Z2187⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4920 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z7375,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4959,Z905,Z905⟩,⟨(R u29 Z1554 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5087 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1858 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2575,Z7599,Z2575,Z2575⟩⟩,⟨⟨Z466,Z4130,Z466,Z466⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨(R u8 Z2046 8),(R (R Z6886 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2776⟩,⟨⟨Z567,(R (R Z4552 u63 63) u127 127),Z567,Z567⟩,⟨(R u60 Z1417 60),Z5369,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,Z7156,Z2232,Z2232⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R Z4994 u103 103),Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5617 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7446 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨(R Z1117 u24 24),Z5127,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5839,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z497,(R (R Z4250 u63 63) u127 127),Z497,Z497⟩,⟨Z1346,(R (R Z5257 u63 63) u127 127),Z1346,Z1346⟩,⟨(R u109 Z2128 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2835 u127 127)⟩,⟨⟨Z594,(R (R (R Z4647 u63 63) u103 103) u127 127),Z594,Z594⟩,⟨(R u60 Z1433 60),(R (R Z5407 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2254 60),Z7266,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z986,(R Z5030 u103 103),Z986,Z986⟩,⟨Z1730,(R (R Z5662 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3820,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1148,(R Z5166 u103 103),Z1148,Z1148⟩,⟨Z1957,Z6760,Z1957,Z1957⟩,⟨Z2667,Z7701,Z2667,Z2667⟩⟩,⟨⟨Z513,Z4374,Z513,Z513⟩,⟨Z1376,(R (R Z5302 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2172,Z7059,Z2172,Z2172⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4720 u63 63) u127 127),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5453 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5062,Z1018,Z1018⟩,⟨(R u100 Z1800 100),(R Z5728 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2528 49),Z7515,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3875,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1197 u88 88),Z5199,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,(R (R Z6806 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2753,Z7777,Z2753,Z2753⟩⟩,⟨⟨Z547,(R Z4482 u103 103),Z547,Z547⟩,⟨Z1400,Z5341,Z1400,Z1400⟩,⟨Z2198,(R (R Z7083 u24 24) u88 88),Z2198,Z2198⟩,Z2956⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4929 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R (R Z4965 u63 63) u127 127),Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1862 100),Z5807,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2579 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z474,Z4164,Z474,Z474⟩,⟨Z1330,(R (R Z5234 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u100 Z2068 100),Z6907,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2783⟩,⟨⟨Z574,Z4608,Z574,Z574⟩,⟨Z1421,Z5384,Z1421,Z1421⟩,⟨Z2237,(R (R Z7191 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,Z5003,Z960,Z960⟩,⟨(R u128 Z1639 128),(R Z5627 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2469 128),(R (R Z7455 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z291,Z3765,Z291,Z291⟩,⟨Z1127,(R (R Z5137 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1936,Z5853,Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,Z4260,Z501,Z501⟩,⟨Z1352,Z5263,Z1352,Z1352⟩,⟨Z2150,(R (R Z6974 u24 24) u88 88),Z2150,Z2150⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z605,(R (R Z4670 u63 63) u127 127),Z605,Z605⟩,⟨Z1444,(R (R Z5430 u63 63) u127 127),Z1444,Z1444⟩,⟨(R Z2264 u36 36),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z5036,Z992,Z992⟩,⟨(R u100 Z1749 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2514 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨(R Z1170 u24 24),Z5172,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1966,Z6770,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7706,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4402,Z519,Z519⟩,⟨Z1383,Z5315,Z1383,Z1383⟩,⟨Z2178,(R (R Z7068 u16 16) u80 80),Z2178,Z2178⟩,(R Z2889 u88 88)⟩,⟨⟨Z714,Z4907,Z714,Z714⟩,⟨(R u29 Z1474 29),(R Z5473 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3644,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨(R u100 Z1846 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2532 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4080,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨Z2000,(R (R Z6820 u24 24) u88 88),Z2000,Z2000⟩,⟨(R Z2758 u62 62),Z7784,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z554,(R (R Z4511 u63 63) u127 127),Z554,Z554⟩,⟨Z1404,(R (R Z5351 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2209,(R (R Z7108 u24 24) u88 88),Z2209,Z2209⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z776 u77 77),(R (R Z4936 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1508 29),Z5516,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3424,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4943,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3677,Z181,Z181⟩,⟨(R Z1036 u88 88),Z5077,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1851 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2553 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,(R (R Z6825 u24 24) u88 88),Z2033,Z2033⟩,⟨(R u126 Z2769 126),Z7801,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z559,Z4533,Z559,Z559⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨Z2220,(R (R Z7114 u24 24) u88 88),Z2220,Z2220⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4978 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5589,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7437 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z250 8),Z3735,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1088 93),Z5116,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1867 100),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2590 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,(R (R Z4188 u63 63) u127 127),Z486,Z486⟩,⟨Z1336,Z5240,Z1336,Z1336⟩,⟨(R u45 Z2089 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2794⟩,⟨⟨Z585,(R Z4628 u103 103),Z585,Z585⟩,⟨(R u60 Z1426 60),(R Z5393 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,(R (R Z7197 u16 16) u80 80),Z2242,Z2242⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z5021 u103 103),Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1140,(R Z5157 u103 103),Z1140,Z1140⟩,⟨Z1948,(R (R Z6719 u24 24) u88 88),Z1948,Z1948⟩,⟨(R u60 Z2639 60),(R (R Z7678 u24 24) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z506,Z4334,Z506,Z506⟩,⟨Z1357,(R Z5287 u103 103),Z1357,Z1357⟩,⟨Z2158,(R (R Z6979 u24 24) u88 88),Z2158,Z2158⟩,Z2852⟩,⟨⟨(R Z613 u80 80),(R (R Z4692 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z5438,Z1453,Z1453⟩,⟨Z2275,(R (R Z7300 u16 16) u80 80),Z2275,Z2275⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R (R Z5046 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1763,(R (R Z5704 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3859,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1187,Z5183,Z1187,Z1187⟩,⟨Z1972,(R (R Z6785 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7716,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z539,(R (R Z4420 u63 63) u127 127),Z539,Z539⟩,⟨Z1390,Z5323,Z1390,Z1390⟩,⟨Z2184,(R (R Z7073 u16 16) u80 80),Z2184,Z2184⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z722 u77 77),Z4915,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1486 93),(R Z5483 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7363,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z4948,Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5559 u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2364 109),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3686,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1040 u88 88),Z5082,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1855 100),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2557 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,(R (R Z4120 u63 63) u127 127),Z459,Z459⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨(R u8 Z2040 8),Z6835,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2773,Z7820,Z2773,Z2773⟩⟩,⟨⟨Z563,(R (R Z4549 u63 63) u127 127),Z563,Z563⟩,⟨Z1414,(R Z5365 u103 103),Z1414,Z1414⟩,⟨Z2229,Z7145,Z2229,Z2229⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R Z2456 u64 64),(R (R Z7442 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u8 Z262 8),Z3758,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1102,Z5122,Z1102,Z1102⟩,⟨Z1871,(R Z5828 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z492,(R Z4222 u103 103),Z492,Z492⟩,⟨Z1343,Z5247,Z1343,Z1343⟩,⟨(R u109 Z2116 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2817⟩,⟨⟨(R Z590 u16 16),(R Z4636 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,(R (R Z5402 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u60 Z2248 60),Z7239,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,Z5025,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3813,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1145 u88 88),Z5161,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1953,Z6746,Z1953,Z1953⟩,⟨Z2661,Z7698,Z2661,Z2661⟩⟩,⟨⟨Z510,(R (R Z4366 u63 63) u127 127),Z510,Z510⟩,⟨Z1368,Z5294,Z1368,Z1368⟩,⟨Z2166,Z7018,Z2166,Z2166⟩,Z2867⟩,⟨⟨(R Z617 u80 80),(R (R Z4708 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),Z5447,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u100 Z2283 100),(R (R Z7304 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u24 24),Z5057,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1789 u36 36),(R (R Z5724 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2524 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3864,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1194,Z5194,Z1194,Z1194⟩,⟨Z1976,(R (R Z6790 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2744,Z7769,Z2744,Z2744⟩⟩,⟨⟨Z544,(R (R Z4466 u63 63) u127 127),Z544,Z544⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨Z2188,(R (R Z7077 u16 16) u80 80),Z2188,Z2188⟩,Z2946⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4922,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5489,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7398 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z4960,Z906,Z906⟩,⟨(R u29 Z1555 29),Z5568,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),Z5090,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1859 100),Z5802,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2576 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,⟨Z1322,Z5228,Z1322,Z1322⟩,⟨(R u8 Z2050 8),Z6894,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u126 Z2777 126)⟩,⟨⟨Z568,(R Z4591 u103 103),Z568,Z568⟩,⟨Z1418,(R (R Z5372 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2233,(R (R Z7173 u16 16) u80 80),Z2233,Z2233⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z4995,Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5618,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨(R Z1118 u24 24),Z5129,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5842 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z498,(R (R Z4251 u63 63) u127 127),Z498,Z498⟩,⟨Z1347,Z5259,Z1347,Z1347⟩,⟨Z2133,(R (R Z6959 u24 24) u88 88),Z2133,Z2133⟩,(R Z2836 u103 103)⟩,⟨⟨Z595,(R (R (R Z4648 u63 63) u103 103) u127 127),Z595,Z595⟩,⟨Z1440,Z5408,Z1440,Z1440⟩,⟨Z2255,Z7274,Z2255,Z2255⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R Z5031 u103 103),Z988,Z988⟩,⟨(R Z1735 u36 36),Z5675,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2511 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3821,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1161,(R Z5167 u103 103),Z1161,Z1161⟩,⟨Z1960,(R (R Z6764 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u100 Z2670 100),Z7702,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z516,Z4378,Z516,Z516⟩,⟨Z1380,(R (R Z5306 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2175,Z7060,Z2175,Z2175⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4904,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z7323,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z1019,Z5064,Z1019,Z1019⟩,⟨(R u100 Z1801 100),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3881,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1198 u88 88),(R Z5200 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1989,Z6809,Z1989,Z1989⟩,⟨(R Z2755 u62 62),Z7778,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z548,Z4491,Z548,Z548⟩,⟨Z1401,Z5343,Z1401,Z1401⟩,⟨Z2199,Z7091,Z2199,Z2199⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4930,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z4966,Z921,Z921⟩,⟨(R u29 Z1567 29),Z5577,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1863 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2586 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z475,Z4170,Z475,Z475⟩,⟨Z1331,Z5235,Z1331,Z1331⟩,⟨(R u100 Z2073 100),(R (R Z6917 u16 16) u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2787⟩,⟨⟨Z575,(R (R Z4617 u63 63) u127 127),Z575,Z575⟩,⟨(R u60 Z1422 60),Z5385,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,(R (R Z7192 u16 16) u80 80),Z2238,Z2238⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,(R Z5004 u103 103),Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5628 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u128 Z2473 128),(R (R Z7456 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z292,Z3767,Z292,Z292⟩,⟨Z1128,(R Z5140 u103 103),Z1128,Z1128⟩,⟨Z1943,(R (R Z5856 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,(R (R Z4309 u63 63) u127 127),Z502,Z502⟩,⟨Z1353,(R (R Z5267 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2151,(R (R Z6975 u24 24) u88 88),Z2151,Z2151⟩,Z2840⟩,⟨⟨Z606,(R (R Z4671 u63 63) u127 127),Z606,Z606⟩,⟨Z1445,Z5432,Z1445,Z1445⟩,⟨Z2269,(R (R Z7296 u16 16) u80 80),Z2269,Z2269⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,Z5037,Z993,Z993⟩,⟨(R u100 Z1750 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2515 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,⟨(R Z1171 u24 24),Z5173,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1967,(R (R Z6779 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7709,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z4408,Z522,Z522⟩,⟨Z1384,Z5316,Z1384,Z1384⟩,⟨Z2179,(R (R Z7069 u16 16) u80 80),Z2179,Z2179⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4910,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z5474,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z7344,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1029,(R (R Z5072 u63 63) u127 127),Z1029,Z1029⟩,⟨(R u100 Z1847 100),Z5738,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2549 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4090 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z5204,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R (R Z6821 u24 24) u88 88),Z2001,Z2001⟩,⟨(R Z2760 u62 62),Z7797,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z555,(R (R Z4512 u63 63) u127 127),Z555,Z555⟩,⟨Z1406,Z5352,Z1406,Z1406⟩,⟨Z2211,(R (R Z7109 u24 24) u88 88),Z2211,Z2211⟩,Z2982⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4937,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3432,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4945,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7417 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u100 Z182 100),Z3680,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1037 u88 88),Z5079,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1852 100),(R Z5789 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2554 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4117 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R Z5214 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),(R (R Z6826 u24 24) u88 88),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2770,Z7805,Z2770,Z2770⟩⟩,⟨⟨Z560,Z4534,Z560,Z560⟩,⟨Z1411,Z5359,Z1411,Z1411⟩,⟨Z2222,Z7137,Z2222,Z2222⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4979,Z930,Z930⟩,⟨(R u93 Z1591 93),Z5593,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z7438 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z251 8),Z3737,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1091,Z5118,Z1091,Z1091⟩,⟨(R u100 Z1868 100),(R Z5823 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2591 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z488,Z4194,Z488,Z488⟩,⟨Z1337,Z5242,Z1337,Z1337⟩,⟨(R u45 Z2090 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2797⟩,⟨⟨(R Z586 u16 16),(R Z4630 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1427,Z1427⟩,⟨Z2243,(R (R Z7203 u24 24) u88 88),Z2243,Z2243⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z5022,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3794,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1142 u88 88),Z5158,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,Z6724,Z1949,Z1949⟩,⟨(R u60 Z2646 60),(R (R Z7682 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z507,(R Z4338 u103 103),Z507,Z507⟩,⟨Z1358,(R Z5288 u103 103),Z1358,Z1358⟩,⟨Z2159,Z7009,Z2159,Z2159⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z614 u80 80),(R (R Z4705 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,(R (R Z5442 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u100 Z2277 100),(R (R Z7301 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z5047,Z1004,Z1004⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3860,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1191,(R (R Z5186 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1973,(R (R Z6786 u16 16) u80 80),Z1973,Z1973⟩,⟨(R Z2731 u125 125),Z7730,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨Z1391,(R (R Z5326 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2185,(R (R Z7074 u16 16) u80 80),Z2185,Z2185⟩,(R u113 Z2934 113)⟩,⟨⟨Z724,Z4916,Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5484 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z7364,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R (R Z4951 u63 63) u127 127),Z894,Z894⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5561 u103 103),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z5083,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1856 100),Z5796,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2558 113),Z7579,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z462,Z4122,Z462,Z462⟩,⟨Z1307,(R (R Z5221 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2044,Z6856,Z2044,Z2044⟩,⟨(R u126 Z2774 126),Z7828,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z564,(R (R Z4550 u63 63) u127 127),Z564,Z564⟩,⟨Z1415,Z5367,Z1415,Z1415⟩,⟨Z2230,Z7150,Z2230,Z2230⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4990 u63 63) u127 127),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),Z5603,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2457 u16 16),(R (R Z7444 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u8 Z263 8),Z3759,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1114,Z5123,Z1114,Z1114⟩,⟨(R u45 Z1873 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z495,(R Z4224 u103 103),Z495,Z495⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2820⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4645 u63 63) u103 103) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1431 60),Z5403,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2249,Z7244,Z2249,Z2249⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨Z984,(R (R Z5028 u63 63) u127 127),Z984,Z984⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3816,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1146,(R (R Z5164 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1954,(R (R Z6749 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u100 Z2664 100),Z7699,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z511,(R (R Z4367 u63 63) u127 127),Z511,Z511⟩,⟨Z1369,(R (R Z5297 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2170,(R (R Z7041 u24 24) u88 88),Z2170,Z2170⟩,(R u128 Z2868 128)⟩,⟨⟨Z671,(R (R Z4717 u63 63) u127 127),Z671,Z671⟩,⟨(R Z1463 u124 124),Z5449,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u100 Z2286 100),(R (R Z7305 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1015 u24 24),Z5058,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1791,(R Z5725 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2525 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3866,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1195 u88 88),Z5196,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1983,(R (R Z6794 u24 24) u88 88),Z1983,Z1983⟩,⟨Z2746,Z7774,Z2746,Z2746⟩⟩,⟨⟨Z545,(R (R Z4467 u63 63) u127 127),Z545,Z545⟩,⟨Z1395,(R (R Z5339 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2189,(R (R Z7078 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z2949 60)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4924,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1500,Z5490,Z1500,Z1500⟩,⟨Z2329,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2329,Z2329⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4961,Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),Z5095,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1860 100),Z5803,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2577 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨(R Z2051 u36 36),(R (R Z6902 u16 16) u80 80),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u126 Z2778 126)⟩,⟨⟨Z569,(R Z4592 u103 103),Z569,Z569⟩,⟨Z1419,(R Z5382 u103 103),Z1419,Z1419⟩,⟨Z2235,(R (R Z7188 u16 16) u80 80),Z2235,Z2235⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,Z4997,Z957,Z957⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5620,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7453 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨(R Z1119 u24 24),(R Z5130 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5846 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,(R (R Z4252 u63 63) u127 127),Z499,Z499⟩,⟨Z1348,(R Z5260 u103 103),Z1348,Z1348⟩,⟨Z2136,(R (R Z6971 u24 24) u88 88),Z2136,Z2136⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z599,Z4651,Z599,Z599⟩,⟨Z1441,(R (R Z5411 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u60 Z2258 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z5032 u103 103),Z989,Z989⟩,⟨(R Z1736 u36 36),(R (R Z5679 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2512 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3825,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1167,(R Z5168 u103 103),Z1167,Z1167⟩,⟨Z1963,Z6766,Z1963,Z1963⟩,⟨(R u100 Z2673 100),Z7703,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z517,(R Z4392 u103 103),Z517,Z517⟩,⟨Z1381,(R (R Z5309 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2176,Z7061,Z2176,Z2176⟩,(R u128 Z2880 128)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4905,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5459,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3641,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1023,(R Z5065 u103 103),Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z5733,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z7533,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4070,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1199 u88 88),Z5201,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(R (R Z6818 u24 24) u88 88),Z1996,Z1996⟩,⟨(R Z2756 u62 62),Z7779,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z550,(R (R Z4509 u63 63) u127 127),Z550,Z550⟩,⟨Z1402,Z5345,Z1402,Z1402⟩,⟨Z2203,(R (R Z7095 u24 24) u88 88),Z2203,Z2203⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4931,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z4971 u103 103),Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3724,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1077 93),Z5110,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1864 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2587 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z476,Z4174,Z476,Z476⟩,⟨Z1332,Z5236,Z1332,Z1332⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6932 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2790⟩,⟨⟨Z579,(R (R Z4619 u63 63) u127 127),Z579,Z579⟩,⟨(R u60 Z1423 60),(R (R Z5389 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,(R (R Z7194 u16 16) u80 80),Z2239,Z2239⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5005,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 Z2475 128),(R (R Z7457 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z293,Z3773,Z293,Z293⟩,⟨Z1131,Z5141,Z1131,Z1131⟩,⟨Z1945,(R (R Z5859 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2626,(R (R Z7673 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z503,(R (R Z4310 u63 63) u127 127),Z503,Z503⟩,⟨Z1354,Z5278,Z1354,Z1354⟩,⟨Z2152,(R (R Z6976 u24 24) u88 88),Z2152,Z2152⟩,Z2841⟩,⟨⟨Z607,(R (R Z4672 u63 63) u127 127),Z607,Z607⟩,⟨Z1447,Z5434,Z1447,Z1447⟩,⟨(R u100 Z2270 100),(R (R Z7297 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R (R Z5041 u63 63) u127 127),Z997,Z997⟩,⟨(R u100 Z1751 100),Z5693,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2516 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3850,Z343,Z343⟩,⟨(R Z1172 u24 24),Z5174,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,(R (R Z6780 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z7710,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,(R (R Z4417 u63 63) u127 127),Z531,Z531⟩,⟨Z1385,Z5318,Z1385,Z1385⟩,⟨Z2180,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2180,Z2180⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4912,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5476,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7346,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3327⟩⟩,⟨⟨⟨Z175,Z3651,Z175,Z175⟩,⟨Z1030,Z5073,Z1030,Z1030⟩,⟨(R u100 Z1848 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2550 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1261 29),(R (R Z5207 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2002,(R (R Z6822 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2763,Z7798,Z2763,Z2763⟩⟩,⟨⟨Z556,Z4520,Z556,Z556⟩,⟨Z1407,Z5354,Z1407,Z1407⟩,⟨Z2212,(R (R Z7110 u24 24) u88 88),Z2212,Z2212⟩,(R u126 Z2989 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4939,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35493 ok35493)
