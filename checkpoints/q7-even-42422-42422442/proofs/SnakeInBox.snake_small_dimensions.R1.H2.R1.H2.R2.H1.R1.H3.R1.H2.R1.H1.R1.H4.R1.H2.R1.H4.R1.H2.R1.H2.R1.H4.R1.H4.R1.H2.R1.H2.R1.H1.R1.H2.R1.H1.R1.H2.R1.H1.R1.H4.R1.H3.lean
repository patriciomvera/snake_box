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
private def s24719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553727979550) (lf 57349) (lf 57349)) (node (lf 11342749833) (lf 105564391079976) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035269) (lf 747687706351681572) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 7969741127546529169444) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490004103) (lf 1008906383028650038) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412501) (lf 9298023799943902789678) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (lf 7986815065)) (node (node (lf 12147925139) (lf 6420223628153316507676) (lf 12147925139) (lf 12147925139)) (node (lf 1007677) (lf 9298167925027583557696) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 999886538786652302) (lf 8264898036627138740254) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 10403037198) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7969732112650693017622) (lf 1925351) (lf 1925351)) (lf 3408215))) (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7084333445201925619756) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1130537658029604902) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318318) (lf 9076626837863919976486) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5167751181) (lf 1135017070347386952) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 8264961099116549947444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854576788) (lf 6124994647185017716744) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 14020088513050675347516)) (node (node (lf 14429642899) (lf 7379481341585722294300) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 8265105227498765598796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 90169483231246) (lf 1843421) (lf 1843421)) (lf 3522857)) (node (node (lf 88255274414891845003001860) (lf 9297942726354516951070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1130531059751780372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 108862791794726) (lf 7852564517) (lf 7852564517)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 918841537910636588) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 864785691690139692) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1130517868833275972) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105577) (lf 7969930296323065118788) (lf 2105577) (lf 2105577))) (node (node (lf 3154370575) (lf 123156241842254) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091751) (lf 12080234548) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 7674674271766769500168) (lf 135804653068487) (lf 135804653068487)) (lf 3162371)) (node (node (lf 12416360585) (lf 7896026204447548293148) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 16845438984) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 8560027918612425900046) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 100617059377319) (lf 8265042151815214858270) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 11140382747) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 114362363281476) (lf 7449927751) (lf 7449927751)) (lf 3539321))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (node (lf 1417385) (lf 11543363628) (lf 1417385) (lf 1417385)) (node (lf 5436465229) (lf 1130538759688732742) (lf 5436465229) (lf 5436465229)) (node (lf 16443547829) (lf 1153040265822011472) (lf 16443547829) (lf 16443547829))) (node (node (lf 149534520999944) (lf 16912769148) (lf 149534520999944) (lf 149534520999944)) (node (lf 3825655849) (lf 138550679928886) (lf 3825655849) (lf 3825655849)) (node (lf 15101272279) (lf 9076770936559321677832) (lf 15101272279) (lf 15101272279)) (lf 3490065)) (node (node (lf 1286173) (lf 918820091125661724) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 140754333794312) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 1153040261392826382) (lf 141302345474265) (lf 141302345474265)) (lf 3293509)) (node (node (lf 57728185999397) (lf 8264916056523206393896) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 14496522328) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 17181573200) (lf 1908841) (lf 1908841)) (lf 819744752848519196)))) (node (node (node (node (lf 286739) (lf 918823944785068062) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 1130512369127571492) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726093) (lf 1153022670682914852) (lf 15906726093) (lf 15906726093))) (node (node (lf 900812293645844612) (lf 105564055650368) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836805) (lf 140754334580840) (lf 14832836805) (lf 14832836805)) (lf 7852597305)) (node (node (lf 12147925125) (lf 7895963154052764991516) (lf 12147925125) (lf 12147925125)) (node (lf 1007679) (lf 112163608428616) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 7969732107153134878732) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 303139) (lf 7379472335485979164702) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1130512367651176462) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891)) (lf 3473755))) (node (node (node (lf 872488965) (lf 1008898686447255592) (lf 872488965) (lf 872488965)) (node (lf 11068316684945203691532) (lf 8264925065921484406828) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 1130512370469748792) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 1153049059096592422) (lf 16040960233) (lf 16040960233))) (node (node (lf 112710479093899) (lf 112155421147203) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 864790089736650804) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 101164197019656) (lf 65426915254295) (lf 65426915254295)) (lf 141304224719085)) (node (node (lf 12282159239) (lf 8264925057125391384604) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 14362001486) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 114358739402766) (lf 1810637) (lf 1810637)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 9297969747952281223198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 16845553686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 134151559610406) (lf 15638241477) (lf 15638241477)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 105564659515436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1153040265016705092) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863667727) (lf 1335374) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 123157382692916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 7969876220142187741192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260675)) (node (node (lf 101165137297544) (lf 7379562406379015110684) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 1130511267736879112) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 7969822180245194080270) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 8486322024707362447522) (lf 112160789856286) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 13153894427) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 135253084520516) (lf 6912794663) (lf 6912794663)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 900818892459933748) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1044949473161969744) (lf 5436448841) (lf 5436448841)) (lf 7986667575)) (node (node (lf 149538950184968) (lf 6346391615862070296604) (lf 149538950184968) (lf 149538950184968)) (node (lf 4362543145) (lf 109964048269376) (lf 4362543145) (lf 4362543145)) (node (lf 1777865) (lf 78074720927756) (lf 1777865) (lf 1777865)) (lf 3277077)) (node (node (lf 85837127663780156267462668) (lf 112160655638556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 1130494775330652172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 127553281785876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260743)) (node (node (lf 10920940896786378440712) (lf 7527082322370501181480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99135754527527676485861384) (lf 16846258284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 17181638744) (lf 15638257865) (lf 15638257865)) (lf 89620667285532)))) (node (node (node (node (lf 1138821) (lf 1008895937332641822) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 112161460944936) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 1130504672680280102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 7969885242734605287460) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 963865983540903982) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449493) (lf 1130538762373087342) (lf 16443449493) (lf 16443449493)) (lf 1693418338862825528)) (node (node (lf 10537312389) (lf 6420241642551826022428) (lf 10537312389) (lf 10537312389)) (node (lf 1548467) (lf 13422411848) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 9002893890470824935436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162407)) (node (node (lf 1351843) (lf 8264916051025648255006) (lf 1351843) (lf 1351843)) (node (lf 11953940561512800755778) (lf 1130534357884059662) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 810742496161595436) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 1130533261190987832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958097) (lf 1153040264211398712) (lf 1958097) (lf 1958097))) (node (node (lf 112711552966797) (lf 1008918477656555596) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 900818886755680308) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124)) (node (node (lf 118208171532435) (lf 810733700068573212) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 123159664394326) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 134149948997646) (lf 14832738461) (lf 14832738461)) (lf 3506479)) (node (node (lf 8412526040113556504708) (lf 100066161770526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 1130512368188047382) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 108863999754296) (lf 15906676901) (lf 15906676901)) (lf 3244397))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 918828887218683948) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 140750642700356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 1153035867104346182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871016292486) (lf 1135024766928781398) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 118759605059720) (lf 8265006121918684200988) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592287) (lf 972862740790706184) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 7674737325460087685134) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729)) (node (node (lf 1384489) (lf 10603839518) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 13288128539) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 127556637229126) (lf 15638257831) (lf 15638257831)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1008913530995081268) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 819750794927980590) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1130538760359821392) (lf 14027432137) (lf 14027432137)) (lf 135805928259766)) (node (node (lf 1220629) (lf 7379409283991684235292) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9298077853035035983936) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 91268860657676) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 990895282651873428) (lf 8265105201110486532124) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926223011896) (lf 972862741059141644) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214430691536) (lf 90170020102166) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3457353)) (node (node (lf 92919941079177) (lf 7084369471799921393704) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 16509747227) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 17181769832) (lf 7449976939) (lf 7449976939)) (lf 963877533110681628)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 9298167911833444024360) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1130522264866586662) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 9002983975657512042532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 117659421818926) (lf 134702859460773) (lf 134702859460773)) (node (lf 990910679371776148) (lf 76974940848136) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072827)) (node (node (lf 10256632915856606773254) (lf 9297933718055750565916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 963882476215320652) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 8560262104693537964044) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 1351717) (lf 7379481342685233922078) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 1130504671472320532) (lf 13758963909) (lf 13758963909)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 7084369473998944649260) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 1107986671658254392) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248919761) (lf 7674737355146901635140) (lf 17248919761) (lf 17248919761))) (node (node (lf 918828892453707914) (lf 13690830915) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 9298077846437966217268) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 1153011673687425032) (lf 135804250415303) (lf 135804250415303)) (lf 17249050817)) (node (node (lf 10134659209) (lf 98966515908636) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 1130480481410842632) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 6789140487533087719438) (lf 6510338127) (lf 6510338127)) (lf 3359031)) (node (node (lf 88859811120685952419553314) (lf 8265006123018195828766) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 1130534358420930582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 12953444525) (lf 112161729380396) (lf 12953444525) (lf 12953444525)) (node (lf 61028197523471) (lf 1130531063107223622) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 9076843028238220197958) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739465) (lf 1135030259721961539) (lf 1006739465) (lf 1006739465)) (node (lf 31339772813353) (lf 112162400469046) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 7969930263337716285448) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 1286299) (lf 900805692616146972) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 1130533257969762312) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 8560226076996030562318) (lf 123710025179345) (lf 123710025179345)) (lf 3178821)) (node (node (lf 31338833174537) (lf 138549069316126) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 13959913552) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 118761215164496) (lf 16577781959) (lf 16577781959)) (lf 756694358065217564))) (node (node (node (lf 13356032135) (lf 864791188308672547) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 7527136368864564609070) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1130534362850115672) (lf 1761491) (lf 1761491)) (lf 1112522164304265398)) (node (node (lf 12147925139) (lf 8264852999531353325596) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 1135012667535769664) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 114358605185036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522845)) (node (node (lf 10551816850382935736334) (lf 138548935098396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248559293) (lf 1130534357749841932) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 127553416003606) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 101716168335497) (lf 100066832859176) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 2097179) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 17181818990) (lf 1941613) (lf 1941613)) (lf 13087506460))))) (node (node (node (node (node (lf 155653) (lf 819744752982736926) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 7527172394363048755240) (lf 15637749925) (lf 15637749925)) (node (lf 114912455598217) (lf 1130494776941264932) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845393964) (lf 1153012775078117412) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (node (lf 31339638464533) (lf 105564793733166) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449555) (lf 1130534363923857512) (lf 16443449555) (lf 16443449555)) (lf 7986815033)) (node (node (lf 10537312389) (lf 6641584557038233780252) (lf 10537312389) (lf 10537312389)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 134149814779916) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 999903581552459926) (lf 92369580261406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 16845488142) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9076536757075279380502) (lf 1990887) (lf 1990887)) (lf 3424599))) (node (node (node (lf 1597579) (lf 864783498371137576) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 7379481350381815316524) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 1130538757541249062) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 7969876236634862157862) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888517) (lf 13422362691) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 9297978767246163886132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (lf 14020088513050675216444)) (node (node (lf 10671546503) (lf 7527055294175667142684) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 91268994875406) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 88255274414894044026257412) (lf 95668115193886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3228003))) (node (node (node (lf 13221568645) (lf 94568939372588) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 7896071249239915102252) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 972885282054144068) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908945) (lf 8560226106682844512324) (lf 1908945) (lf 1908945))) (node (node (lf 5301854223) (lf 138549404860494) (lf 5301854223) (lf 5301854223)) (node (lf 101717107859607) (lf 8265105214304626065460) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 9076626821371245559816) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 14563844233) (lf 8264961085922410414108) (lf 14563844233) (lf 14563844233)) (node (lf 16980091061) (lf 1130493675550572552) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 8781388847497343172622) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 100617059360903) (lf 9298059819944828796958) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 11141341222) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 118760409858116) (lf 7449927719) (lf 7449927719)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 11677491246) (lf 4764917767) (lf 4764917767)) (node (lf 1581229) (lf 117659287601196) (lf 1581229) (lf 1581229)) (node (lf 53331750412361) (lf 140754334302278) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 9003056057440805912656) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1225023080049508360) (lf 16912449603) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737953542185) (lf 900825483825446976) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384969) (lf 1153040260990173192) (lf 14564384969) (lf 14564384969)) (lf 3522833)) (node (node (lf 10478020865789331144716) (lf 7896125283639350624284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 1130484879725854732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474257) (lf 9076842997451894620174) (lf 141302345474257) (lf 141302345474257)) (lf 3342661)) (node (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 16846094424) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 127557845188696) (lf 7047258185) (lf 7047258185)) (lf 900827138327379996)))) (node (node (node (node (lf 548883) (lf 918841536971112478) (lf 548883) (lf 548883)) (node (lf 12416524425) (lf 918826688195428392) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443769540) (lf 1130533259848810532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 7969876235535350530084) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 105558351306816) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 918829986730311726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482329) (lf 1130537662727225452) (lf 16443482329) (lf 16443482329)) (lf 7852466233)) (node (node (lf 1220741) (lf 8264898035527627112476) (lf 1220741) (lf 1220741)) (node (lf 417835) (lf 963880277192065096) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 319523) (lf 7527046288075924013086) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1130517865209397262) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 1134999476013858856) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 95669054717996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 1130517868027969592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958121) (lf 7969930289725995352120) (lf 1958121) (lf 1958121))) (node (node (lf 95118293049477) (lf 112163272900684) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 8265006135112823734324) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (lf 139104664527037)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 1135030259721961550) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 118756785979406) (lf 2072797) (lf 2072797)) (lf 3506477)) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 1130494776001740822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 135251071254566) (lf 15638241445) (lf 15638241445)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 1008900880973979692) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 900814488709169196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 1130534361507938372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 1153049061109858372) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 639043) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 138550545711156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 8560172030501967134728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326211)) (node (node (lf 118757323341960) (lf 7527136358968959959068) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 1130512367248523272) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 8560117990604973473806) (lf 53332555800657) (lf 53332555800657)) (lf 3375425)) (node (node (lf 8486285992611741450374) (lf 963857187447881758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 13154607172) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 17181474884) (lf 16040927463) (lf 16040927463)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 98966985883700) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1130531063778312272) (lf 6510223437) (lf 6510223437)) (lf 135805995245751)) (node (node (lf 1543675923) (lf 6641539521041959993372) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 918839882334961728) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 81373255860236) (lf 15101272265) (lf 15101272265)) (lf 3162391)) (node (node (lf 103914386137229) (lf 1008892084881047580) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 1130504670935449612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 134150351650836) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293511)) (node (node (lf 10920940896786378424328) (lf 8264952085320225423400) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614661) (lf 16846274670) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 129757942218856) (lf 15638241481) (lf 15638241481)) (lf 85767142006812)))) (node (node (node (node (lf 1335429) (lf 1134993975838007326) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 1008898681950814248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 1130511269750145062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484301) (lf 9076689887159191650340) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 1008911876090257472) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 1008901980485697582) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 1130538762775740532) (lf 14832672917) (lf 14832672917)) (lf 1693417238545760312)) (node (node (lf 12147990677) (lf 6715389547731715719196) (lf 12147990677) (lf 12147990677)) (node (lf 1548459) (lf 117661166649416) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 7969885229540465754124) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 1368227) (lf 9297933719155262193694) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1130537656418992142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 118758262374436) (lf 7315726437) (lf 7315726437)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 8264952087519248678956) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114897932) (lf 1130534360702631992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248919785) (lf 1153049060304551992) (lf 17248919785) (lf 17248919785))) (node (node (lf 774704907278172292) (lf 1008918473160097859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 109963242962996) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 127552476479496) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513899808129212)) (node (node (lf 100615985488007) (lf 7896017197248293535772) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 138552827412566) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 135249460641806) (lf 16980353181) (lf 16980353181)) (lf 3391797)) (node (node (lf 1368103) (lf 7379562407478526738462) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 1130517865746268182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 114361557975096) (lf 16443547845) (lf 16443547845)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 810743601377476654) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 7896125292435443646508) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806791) (lf 140754334285892) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 8560262136579375169606) (lf 2007157) (lf 2007157))) (node (node (lf 95667109314694) (lf 14362632278) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 7527172402059630149686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 118759605043336) (lf 9298023790048298139676) (lf 118759605043336) (lf 118759605043336)) (node (lf 4228309039) (lf 1130522262853320712) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 7969885230639977381902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497)) (node (node (lf 31338833174565) (lf 117658348077086) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 13288824902) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 134153707094086) (lf 16577847527) (lf 16577847527)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 8264961095818015064110) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1044953871208480856) (lf 15101206733) (lf 15101206733)) (lf 135805928128694)) (node (node (lf 10182836931262867980292) (lf 7526983236581629083676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416622761) (lf 112163071557696) (lf 12416622761) (lf 12416622761)) (node (lf 1007709) (lf 101164465455116) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 990895282651873420) (lf 117658213859356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575609) (lf 1130522263121756172) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 91269531746326) (lf 876645) (lf 876645)) (lf 3391821)) (node (node (lf 12416524455) (lf 7379517376979811090472) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013063) (lf 16510050422) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960491) (lf 135255768875116) (lf 7449960491) (lf 7449960491)) (lf 1008895937198424092)))) (node (node (node (node (lf 1335431) (lf 774711505823563816) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 123156577386536) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130531060959739942) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 9076770951952484466724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888523) (lf 13087801408) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854691476) (lf 8559919828922833928200) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2056435)) (node (node (lf 10256777044238822162438) (lf 94568469331996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 1008918473160114252) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 6051198666989325418510) (lf 8389369933) (lf 8389369933)) (lf 3375401)) (node (node (lf 29140078370853) (lf 783713201815928862) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495621) (lf 1130511268542185492) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 135250937036836) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 864785690951942188) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 8264961094718503436332) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 1130538758749208632) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 7969885260326791331908) (lf 2105581) (lf 2105581))) (node (node (lf 918828892453707908) (lf 13691805772) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 7305658325498614562824) (lf 119311441649815) (lf 119311441649815)) (lf 141304224555201)) (node (node (lf 12416376981) (lf 7084369465202851627036) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 1130481580922486792) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 7231862345302922264590) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 9298023791147809767454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 1130537656955863062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 135252279214136) (lf 7449944167) (lf 7449944167)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 95668451000366) (lf 1543626759) (lf 1543626759)) (node (lf 1433773) (lf 963864884029276204) (lf 1433773) (lf 1433773)) (node (lf 100948774286038799349235726) (lf 1130533262130511942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 1153049061244076102) (lf 16443662517) (lf 16443662517))) (node (node (lf 5435940877) (lf 15033720928) (lf 5435940877) (lf 5435940877)) (node (lf 3825655861) (lf 12214452278) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 8560226073697495678984) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 1302683) (lf 8265042150715703230492) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 1130534357481406472) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 1153035863346249742) (lf 141302345490649) (lf 141302345490649)) (lf 3195205)) (node (node (lf 57728185999399) (lf 6641602578033813061672) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 16846028880) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 127557308317776) (lf 16577781927) (lf 16577781927)) (lf 774708756574732316))) (node (node (node (lf 1122313) (lf 918834390481076278) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 864786791201767470) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 1130537661385048152) (lf 1990867) (lf 1990867)) (lf 7986913385)) (node (node (lf 1220755) (lf 9297870667660967264284) (lf 1220755) (lf 1220755)) (node (lf 499763) (lf 12885540928) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 118756651761676) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 10551960982613777399830) (lf 6715371534432717832222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 1130537656284774412) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 135249997512726) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 128105521160359) (lf 7379562412976084877352) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 2097307) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478765) (lf 135256305746036) (lf 68726792478765) (lf 68726792478765)) (lf 756694358199435294))))) (node (node (node (node (node (lf 548869) (lf 864780749256523806) (lf 548869) (lf 548869)) (node (lf 101716168319113) (lf 900812289685913640) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 1130504672546062372) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944442740780) (lf 7969822192339821985828) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 13490004101) (lf 12214362166) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 900815588220796974) (lf 64325255864357) (lf 64325255864357)) (node (lf 14161584277) (lf 1130537662458789992) (lf 14161584277) (lf 14161584277)) (lf 7986683961)) (node (node (lf 12147990677) (lf 7084306414808068325404) (lf 12147990677) (lf 12147990677)) (node (lf 516139) (lf 138551351017536) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 135249326424076) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 999903581552459918) (lf 6641602572536254922782) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 7305658333195195957270) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 1597587) (lf 900812295390167080) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 7527055302971760164908) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 140754334040102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 8560226090190170095654) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 13423370312) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 100067638165556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 90169080578056) (lf 65426915254343) (lf 65426915254343)) (lf 14020088513050138345532)) (node (node (lf 12282224791) (lf 783712102304301084) (lf 12282224791) (lf 12282224791)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 101164599672846) (lf 16980386013) (lf 16980386013)) (lf 3391789)) (node (node (lf 99517413531813) (lf 810734799580200990) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 140747421474836) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 118758396592166) (lf 15906709733) (lf 15906709733)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 8265006130714777223212) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1130522266879852612) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105553) (lf 8560262135479863541828) (lf 2105553) (lf 2105553))) (node (node (lf 5301985295) (lf 138546787237955) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 7305793433487435923464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 14564139157) (lf 9297978754052024352796) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 9002749776382260445198) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 127005875364007) (lf 109961766567966) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 16845684774) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 127556503011396) (lf 7986798663) (lf 7986798663)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 1581225) (lf 9298167914032467279916) (lf 1581225) (lf 1581225)) (node (lf 5436465225) (lf 972891879123910736) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 9076843038133824847960) (lf 2023543) (lf 2023543))) (node (node (lf 149538950201356) (lf 16913031292) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362543157) (lf 8265042170506912530496) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 9076842994153359736840) (lf 15101272265) (lf 15101272265)) (lf 3178773)) (node (node (lf 10478164998020038606868) (lf 8265060165114212745244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 10403020812) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 90169885884436) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 15570526312) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 134154915053656) (lf 7047028777) (lf 7047028777)) (lf 918823944650850332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620801503262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 8265060171711282511912) (lf 15637881001) (lf 15637881001)) (node (lf 8560226109437932765320) (lf 1130534359360454692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484325) (lf 8560172045895129923620) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 963875879145439267) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 8265060175009817395246) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 140754334613612) (lf 16443449541) (lf 16443449541)) (lf 7047159865)) (node (node (lf 1482901) (lf 9297915703657241051164) (lf 1482901) (lf 1482901)) (node (lf 94905178124558540946620442) (lf 1008916274136858696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1153011673955860492) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 352291) (lf 774706002561171486) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1130531059349127182) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 107763145932836) (lf 1990851) (lf 1990851)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 7084360466799689891884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 1130522266074546232) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248936145) (lf 8560226100085774745656) (lf 17248936145) (lf 17248936145))) (node (node (lf 112710479093893) (lf 963882476215304259) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 9298023803242437673012) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 108860778528776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 7379508363183486566428) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 15033172046) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 127552879132686) (lf 1810589) (lf 1810589)) (lf 3359023)) (node (node (lf 8412490009117514285188) (lf 7084369466302363254814) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 1130504671606538262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 17181229094) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1135001672419401772) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 9298059827641410191404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 1130537660042870852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 7969930297422576746566) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 1597518) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 864791189248278582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1153029265873731592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251)) (node (node (lf 118759605059732) (lf 864776895597117468) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592311) (lf 936833943771676680) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 9076626824669780443150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)) (node (node (lf 8486322021408760414342) (lf 1008893184392675358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 13154345028) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 114362497499206) (lf 16577798375) (lf 16577798375)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 963869282075697204) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 98967723868206) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1130534362313244752) (lf 6510223433) (lf 6510223433)) (lf 135805189939383)) (node (node (lf 12013707411) (lf 6715326497336932417564) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 7896125303430559924288) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 7231790286609372577804) (lf 778333) (lf 778333)) (lf 3211543)) (node (node (lf 846763051944411276) (lf 1134992876326469660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028284) (lf 1130511268005314572) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942032) (lf 135249863294996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 11342766245) (lf 9297969753449839362088) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125765) (lf 16375832692) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638012073) (lf 134155988795496) (lf 15638012073) (lf 15638012073)) (lf 107212853329948)))) (node (node (node (node (lf 1597573) (lf 10940039198) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 11274928168) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 8560262117887677497380) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 1135012667535679552) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 1135002771931119662) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 140754334679156) (lf 16443285653) (lf 16443285653)) (lf 2056315)) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 123158724870216) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 7969930265536739541004) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 16845537300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 127554355527716) (lf 7852597349) (lf 7852597349)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 819749701120606252) (lf 4630618117) (lf 4630618117)) (node (lf 12684992677) (lf 9297969755648862617644) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 1130537659237564472) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 1153055657374416952) (lf 15906709713) (lf 15906709713))) (node (node (lf 918820095354028164) (lf 1008918479804039244) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258023) (lf 918833285265195060) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 135249057988616) (lf 122610110881991) (lf 122610110881991)) (lf 9335178535360133824700)) (node (node (lf 118208171532423) (lf 8264952078723155656732) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 138553498501216) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 17181032462) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 30239724216359) (lf 7527136360068471586846) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 1130522263792844822) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 118759604551736) (lf 16443547813) (lf 16443547813)) (lf 3162479))) (node (node (node (lf 1543577607) (lf 819750800632234030) (lf 1543577607) (lf 1543577607)) (node (lf 16040452263) (lf 8265060173910305767468) (lf 16040452263) (lf 16040452263)) (node (lf 44535523106831) (lf 1130517868967493702) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566579) (lf 9076770970644182138950) (lf 8389566579) (lf 8389566579))) (node (node (lf 95668115988618) (lf 14362001475) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 9076689871766028861448) (lf 6510288983) (lf 6510288983)) (lf 3178761)) (node (node (lf 237595) (lf 105563585773596) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 1044920334828765192) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 8560181040999756775438) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881)) (node (node (lf 22542605918217) (lf 9298167906335885885470) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 13288562758) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 135253218738246) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 1130531064315183192) (lf 15101206729) (lf 15101206729)) (lf 1112522164304265398)) (node (node (lf 1243022085866012676) (lf 711654508266242076) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526441) (lf 963875879145553984) (lf 12953526441) (lf 12953526441)) (node (lf 761883) (lf 107761535320076) (lf 761883) (lf 761883)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 9298167905236374257692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 1130531059214909452) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 108861718052886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 11342766217) (lf 819747496393097256) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035271) (lf 16509788278) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 17181802604) (lf 16040943787) (lf 16040943787)) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 783718705078321192) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 138549740404776) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1130533259983028262) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1153049058962374692) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 109964249645128) (lf 3020136461) (lf 3020136461)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070428668052) (lf 78074452492296) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2056427)) (node (node (lf 10671546515) (lf 6715398554930970476572) (lf 10671546515) (lf 10671546515)) (node (lf 2056363) (lf 1135019264605536332) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 82472901722126) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 55528894341157) (lf 7895990176750040891422) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 1130512368053829652) (lf 15369609413) (lf 15369609413)) (node (lf 7315693605) (lf 17181212708) (lf 7315693605) (lf 7315693605)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 140754334187576) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941713) (lf 8560181070686570725444) (lf 1941713) (lf 1941713))) (node (node (lf 1171471) (lf 117653516173379) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 963869282075787316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 7674593206973476683784) (lf 135804250415255) (lf 135804250415255)) (lf 17248821441)) (node (node (lf 12416376969) (lf 7527091322972686172188) (lf 12416376969) (lf 12416376969)) (node (lf 16980123837) (lf 1130484879457419272) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 7305649321597894688782) (lf 6376054863) (lf 6376054863)) (lf 3424567)) (node (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1130538756467507222) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 17181376568) (lf 7047274567) (lf 7047274567)) (lf 3424633))) (node (node (node (lf 2617368583) (lf 107214061289518) (lf 2617368583) (lf 2617368583)) (node (lf 1433769) (lf 1008900880974069804) (lf 1433769) (lf 1433769)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 8560262142076933308496) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435940873) (lf 15033172035) (lf 5435940873) (lf 5435940873)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384969) (lf 1153035862943596552) (lf 14564384969) (lf 14564384969)) (lf 3408145)) (node (node (lf 1269907) (lf 9298059818845317169180) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1130537656016338952) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 8560262105793049591822) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 14496235547) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 134154378182736) (lf 15503777959) (lf 15503777959)) (lf 878296495806578716))) (node (node (node (lf 4899282953) (lf 100066497511478) (lf 4899282953) (lf 4899282953)) (node (lf 31339638579221) (lf 7896071250339426730030) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 1130538760896692312) (lf 1728659) (lf 1728659)) (lf 7986913369)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 499755) (lf 8265105220901695832128) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 10551960982613777399822) (lf 7084306415907579953182) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 1130538755796418572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 17181098006) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 128104447402121) (lf 864783492666884136) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 2097275) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 17181868148) (lf 68726792233005) (lf 68726792233005)) (lf 774708756708950046))))) (node (node (node (node (node (lf 548871) (lf 864777994370547742) (lf 548871) (lf 548871)) (node (lf 128105521160357) (lf 9298059825442386935848) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 891802896575283236) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 9076626836764408348708) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490266249) (lf 918839882200670272) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864341) (lf 7896107279136445759534) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400341) (lf 1130538761970434152) (lf 16443400341) (lf 16443400341)) (lf 7852597337)) (node (node (lf 1286293) (lf 7527028272577902870556) (lf 1286293) (lf 1286293)) (node (lf 516123) (lf 918844280381472840) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 17181016076) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 7084324430306089467934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1130511268139532302) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9076770944255903072278) (lf 1892515) (lf 1892515)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 92369916117032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7895990184446622285868) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1130511270958104632) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 1153035864956862502) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 112155421147171) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 91268592222216) (lf 48934106488855) (lf 48934106488855)) (lf 114852565098911132447113276)) (node (node (lf 14429708439) (lf 7895990175650529263644) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 138552156323916) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 108861181181966) (lf 15101304989) (lf 15101304989)) (lf 3440941)) (node (node (lf 99517413499013) (lf 8264952079822667284510) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 10403102742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 963864884029186092) (lf 11074117765) (lf 11074117765)) (node (lf 11142112669538808283150) (lf 9298023798844391161900) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 1130531062973005892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362330144976) (lf 8781623064364780814404) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 25840603750411) (lf 138551552344142) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 9298167918430513791028) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 7674728314962298044424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3219847)) (node (node (lf 14564139145) (lf 100066027552796) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 1130504670667014152) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 9076536752677232869390) (lf 14967038111) (lf 14967038111)) (lf 3506491)) (node (node (lf 6715398561535624495238) (lf 918821190637289502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 16845832248) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 134153572876356) (lf 7986798631) (lf 7986798631)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 105564794618024) (lf 123156845821996) (lf 105564794618024) (lf 105564794618024)) (node (lf 6510223439) (lf 1130522267685158992) (lf 6510223439) (lf 6510223439)) (node (lf 7986896951) (lf 1153049062452035672) (lf 7986896951) (lf 7986896951))) (node (node (lf 149538950201352) (lf 6198817663272125448220) (lf 149538950201352) (lf 149538950201352)) (node (lf 3825639465) (lf 9298059838636526469184) (lf 3825639465) (lf 3825639465)) (node (lf 1843417) (lf 1153049057083326472) (lf 1843417) (lf 1843417)) (lf 3195157)) (node (node (lf 10478164998020038606860) (lf 9298077833243826683932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 16845471756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 107762072190996) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591)) (node (node (lf 10920724715757726105608) (lf 95668786282536) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485877828) (lf 16846225512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 135254426697816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 918820090991370268)))) (node (node (node (node (lf 1106053) (lf 107212987547678) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 9298077839840896450600) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 1130538757407031332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 9076680879959936892964) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 963875879145463872) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 112161863598126) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564237461) (lf 1130537662861443182) (lf 14564237461) (lf 14564237461)) (lf 1693418338862825560)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 1135017065582280776) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 9076626823570268815372) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 417827) (lf 7895981169550786134046) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1130533258372415502) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 108862657576996) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 7527082324569524437036) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 1130531062167699512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105583) (lf 9002947957855609290808) (lf 2105583) (lf 2105583))) (node (node (lf 112711552835717) (lf 963882483530252364) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 114358336749576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445872513900345131196)) (node (node (lf 100615985488019) (lf 7527082315773431414812) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 16912449614) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 129751902421006) (lf 16980353229) (lf 16980353229)) (lf 3408175)) (node (node (lf 8412526037914533249156) (lf 8264961087021922041886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1130511268676403222) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 107764488110136) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 11544059948) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 1130538759554515012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 8560226107782356140102) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 1135024764781297750) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 972878684649324680) (lf 7896071240443822080028) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592303) (lf 1130517864806744072) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 7969876223440722624526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 1134993975838097438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 16845930564) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 118760544075846) (lf 15638257863) (lf 15638257863)) (lf 3473789))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 7084369475098456277038) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1130537660848177232) (lf 123709085556937) (lf 123709085556937)) (lf 135805928259798)) (node (node (lf 7748434236364146507923) (lf 7084261378811794538524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 8265060184905422045248) (lf 12416639145) (lf 12416639145)) (node (lf 761939) (lf 90169349013516) (lf 761939) (lf 761939)) (lf 3277079)) (node (node (lf 990878240020267148) (lf 10469621788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028280) (lf 1130512367516958732) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564909264) (lf 17181081620) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375433)) (node (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 16846323828) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 135255500439656) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 963856087936163868)))) (node (node (node (node (lf 1138823) (lf 10603749406) (lf 1138823) (lf 1138823)) (node (lf 7181017131) (lf 117659019165736) (lf 7181017131) (lf 7181017131)) (node (lf 5302231115) (lf 1130517866820010022) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 8781623046772594769956) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 11677581358) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854691524) (lf 140754334695542) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1024123)) (node (node (lf 47832447049751) (lf 7895981168451274506268) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 138551887888456) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1153035863212032012) (lf 8389402717) (lf 8389402717)) (lf 3309863)) (node (node (lf 1466531) (lf 7084333437505344225310) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 1130494775867523092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 130852890460196) (lf 7047258181) (lf 7047258181)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 864785690750451747) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 98967589650476) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 1107986671322202139) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941737) (lf 1153056756886061112) (lf 1941737) (lf 1941737))) (node (node (lf 918828891447050372) (lf 1135019264605519939) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170161703) (lf 8265060178308352278580) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653084887) (lf 17180983304) (lf 135804653084887) (lf 135804653084887)) (lf 17249050849)) (node (node (lf 118209782210711) (lf 9297969746852769595420) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 137997836312584) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 6125057700878335901710) (lf 6510338135) (lf 6510338135)) (lf 3506485)) (node (node (lf 30239724199943) (lf 864777995108745246) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035937878814244998) (lf 1130531059885998102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9298077842039919706156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 1130522267014070342) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566517) (lf 1153040265150922822) (lf 8389566517) (lf 8389566517))) (node (node (lf 95668115988614) (lf 14362894422) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953558581) (lf 8265060179407863906358) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 1153030365385375752) (lf 5973401673) (lf 5973401673)) (lf 3211529)) (node (node (lf 253979) (lf 7527172387765978988572) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 1130531058946473992) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 7969930266636251168782) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3547567)) (node (node (lf 57727112241189) (lf 123155906297886) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 16845946950) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 17181491270) (lf 16040911015) (lf 16040911015)) (lf 734173611149213724))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 7379562416274619760686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 1130533263338471512) (lf 123159329734856) (lf 123159329734856)) (lf 135805122822326)) (node (node (lf 10537312403) (lf 7895918118056491204636) (lf 10537312403) (lf 10537312403)) (node (lf 864792845495992488) (lf 1008911876090347584) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778315) (lf 108861046964236) (lf 778315) (lf 778315)) (lf 3490077)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 1130533258238197772) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 118757322850326) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 15637749927) (lf 8264961092519480180776) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614601) (lf 16846340214) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 135255903092846) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 810740302842593320) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 6715398563727063498796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 1130534359494672422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1648378493627318350) (lf 7674674288259443916838) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 5167620109) (lf 1135017068199903304) (lf 5167620109) (lf 5167620109)) (node (lf 9002857885867424759972) (lf 7527091336166825705524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 1152999579059339272) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2072701)) (node (node (lf 12282159251) (lf 7084333436405832597532) (lf 12282159251) (lf 12282159251)) (node (lf 2056347) (lf 13690847308) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 6051207674188580175886) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 8264925058224903012382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 1130522263658627092) (lf 13758931077) (lf 13758931077)) (node (lf 7852564549) (lf 101166210285606) (lf 7852564549) (lf 7852564549)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 918828892922937388) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 7527136367765052981292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1130512371275055172) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248886993) (lf 1153030369411907652) (lf 17248886993) (lf 17248886993))) (node (node (lf 2080497675) (lf 117660831105102) (lf 2080497675) (lf 2080497675)) (node (lf 101717107957927) (lf 1008905279020580916) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1153012773199069192) (lf 135804116164807) (lf 135804116164807)) (lf 141304157438144)) (node (node (lf 14563860617) (lf 819740899323330588) (lf 14563860617) (lf 14563860617)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 7969732108252646506510) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 88859811120685952352403462) (lf 900806792127774750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 16845668388) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 1008901984982138926) (lf 4764852231) (lf 4764852231)) (node (lf 1581231) (lf 1135001672419491884) (lf 1581231) (lf 1581231)) (node (lf 53331750412365) (lf 1130537660177088582) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 9002983999846767853648) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435924489) (lf 15033983072) (lf 5435924489) (lf 5435924489)) (node (lf 4362543159) (lf 123157516910646) (lf 4362543159) (lf 4362543159)) (node (lf 1777879) (lf 8560262102494514708488) (lf 1777879) (lf 1777879)) (lf 3457297)) (node (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130538755527983112) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 9076770939857856561166) (lf 123709890961617) (lf 123709890961617)) (lf 3260741)) (node (node (lf 31338833158153) (lf 7527046293573482151976) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 14496784472) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 135253889826896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 783715955829489692))) (node (node (node (lf 9740205152082650513412) (lf 963870381587324982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 8265006131814288850990) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 140754334449752) (lf 16309215443) (lf 16309215443)) (lf 7986913337)) (node (node (lf 10537312403) (lf 6346436651858344083484) (lf 10537312403) (lf 10537312403)) (node (lf 499739) (lf 117660629778496) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 855771350710796430) (lf 7379454321087469649950) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 140754333827084) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7305649325995941199894) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 12416524453) (lf 8265006128515753967656) (lf 12416524453) (lf 12416524453)) (node (lf 119311039013061) (lf 2097403) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429788191944845590604) (lf 17181884534) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 783715955963707422))))))
set_option maxRecDepth 524288 in
private def p24719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ce625185709e6f3b143b34f358f1e1c5a799c505088d111611d8445016d3cc62e986790b12189a797cef10f5113361bf859f0729132e265850309993b5e03c8ed69e5b137c795c4790991000e02a811b000601fa791c2b91e4517162e284ab07553ca63d68f2780fe1b663c786d885a3176403683b8859f0b3c18b82d09e4b169c2f74ecb83123b2a791c18b0b7e01840de43b387120eca3dbc18b01d60ab40de811b0e2a1bbe3db86ee854f01cc1db42a3854e0c441514f218a42150c2b44ec380f23b0a78fc1270a8e132278ec1070a5a126a78dc46f1e2528d651a8aad066a28b251ac32b064a0c9c51a4f199e323c6c6ca81df1b6d3c6e0f181e51b153c666598ca903c232926b7cdfd1b3a0a246b74f178322011c0d44f1586a214ec3594f138a4213942b44f118d2e146c05087830bfa08bc787c7cf0e531ee43944f0d8b6e06c2242c4850a213c2e04780b29e13192c3314e638c9616cc3314e5f8b6e044c0d84e2f86ba0b223d7c7490f5d38ae7158e631cba1a2c716419f831200cc113819e9c5738bc72f86891c5538be34686871c5d3c1e04780d29e0b023c0674677811e02da339c6990d7d15c633985830ced073e2ed81ce8adf15c427d856e8e7b1efc39e417382b205ca781c5450ad10abe15781bc9e03006c2c84eff8b920ea61c083a89dfb0e0403283aa9df709b419047098e123be63e286d69def1c443d447658eca1f0c36a4ef587c60f245a5464f8b221a6c32785109de70c343a587d50e7d3ade0c48eb703451ef61a783688d9b1b343de439386fe0e4a676c033007633b2778c7c30ec93b8e0c4819e8d431a5c3504edf86fe165c1ea83929d970a0c2cc80370341368632f86b09ae7105c28a842a8177049c2a38186817302e400880ba8f3f0d7c3cf46b38d6615426a5c52907321122695c15706ae03240be4d1d869e352a5d3c65d0cb216423c1c3350bfa1a92363c32b0a2e14dc362c5530d670db4219c7990f361d4a0c1c15b030510b621684f1086512c625883bb8f061bfa102c52f0d65007e0c880410b6a0a5c10281ae8033007c00c854701a10ed600686c70d89024e0498437016d07ee0c982c303f6073206bc05500ae0164029805101ae349c6ba8da104a6064c6af8dd1076a176c6ea86831b6207cc16181c6876b357c6e881931dbe073c6d882c70d0637520fbc599033d035e02a805700a601441c481f7174e34746b982530bba035c1dd8ecb0a8e0d7c0c141f781be015c029805103ee34a46d182530bba357c7658edf1bb60b1c6d986831bbd07de02b805300a20ed42ee83f51dbe07dc7798d5f1a5634b20fbc5dd1dbe0fd412981f71a5734ac3468d249dbf064c77843f587123b7a0fbc1930bba094c69681f71dc60fd2779cecb0bba0e2406b813707753bc60f982c303993b8e09681cc9ac717440e64d5f832617440fb81ca8ceb0b1c33a4d4d8a5211321fac38907ea173c1dc4d4b86560db26a4cd491ac6357c3468d4c9a93352c6ae86831a91352e34286811a950ed602883b51dc636921dac38907693b8e0288ee31b4e0e2477983bb0bb23bc2779c0511dc6369c2618ef18d0236aa777c3eb1db53bb61c38191009e009a775c4790a213ba61f78ee08dcf1f1437347b58f861ed2773c5b7009e0e823b0c78f0ec13b963e287088ceb192c33a43b589760fcc1da4ee387ea3b862e78eda9dbf12ec1f983b884a312e433a409782be025a127c251049e0c8275ec09501a11bee75e86fa9dbb0e241da4edb87120eda76bc3891dad1b4e38285530da61e72769ced30df53b6622d86cf0e013b5e2ee83b69ce7149c7394ed5868a05c23bcc5390a32116c2a987791da71f543c84111822203fe07f8026821703ec085802682e314b40b84ed18a521262767c5d91d9b0e241dd4ebb82b23aea765c1930bba073a75cc1591d713b263ea87788f7703d43af86e98f6e1ba23d8c7bb0f613b1e34c86b29d8b1f143ad4ec38bba0732760c7b10f761d723bfc7d50efd1df637987928d9f1b3c3be47258f961c9275fc7c90f253af63ea87c68f071b343c14eb382b23aca75dc5311d730cec0b94eb78ec21e3c3874e758a6239d2759c5331d653ad63ad87c50f553ace1a481729d63195c19886a29d5f1cd43df87cc9d5b3ab434386891b693ab66db868b1bc53aae6dc8de50d1a37b2754c6f70fa13a9e3e48e99865e3a62752c195032e0c82751c12d02953a8634c83470c321ad2740c6971d013a7e33e867b1bc53a760eb8d9a9d37019c044801101a13a6634b851f0cae1a8a74bc6cf0dbe039274ac74d0de71f2c3794e939d120da2370c75301ca1b4636886e08e671f2c3994e9187160e342884e8f81e2194c24d4e8d8186150473d4e8b82aa147c0b24e898f921d32743c3411d0b04141b74e8385de0542740c51f0d4539fe08681528f3f056c09281828e231f0c38840d581aa005c06b47558da61d52361c6c30f3e15d2396c7d50e5906160ad81849cfb11e424d47c98f961f2273dc15706a20db40be8e798e9639de3ea86fa8e071e6c3814e7582b202c4739c34502e539c61a78e6f865205541b6809d0ea6059c37bc6d10ded39b60aa809d02ce1b7607286f30f961b721b8c5390aa505c60ac810702e10dbe0ac817085f30dc417c836e9cd7055428c832902c939a60ab853b06a205ea2abc419088d15562ab84ed0aa9) (q (ReplayFast.packedGroup 6 0x4040774d3d806a39b269dc64b1ef134de18782d29a3f010c68dc5a907412c2e2e685ee83fb2c2c0a38d8d1a723e4c6d08d3f1f1a00f468d81fd1a821a0c6a385db0cde1a243258d449a37347c69b8d911a7a050c0a38d391a7635041078d1b0c56350a68dcd39055a346c0758d3d00c63b2c3b486ef023612ac6a385cd1e4a0a8c6a28287156134ee2e4806303b63d5434487111a8a1ea42468f111a7536365858f931a7e3e3401e8da11b1a051c6c881fd1b1e017c6b88d8b1b120ab47ad85c90eda1c640df82450c56365a6c6c03d1b1a3e160358f849b1b051c6c64eb186760dba756c35b02fd360e2558e1a9b0336042528d82961734847c98d3f1b422c2c6c84d8d9b2235c46c58d89055a362c6ca8d8903b616fc02e81bd0e2e1dac7ad8d8e9a7f364469f8d8c9ae71b9c3764d3f9b2235cc7568eb11a7a0f1c69f84e70286051c2468d1b1a72351415182870c56350c7d34ead80da1f0c7564a719522045c53841fd83fa01ac0444d739f263e8c0a18d729f473e4c6c88fa3028e123415184e71b1e35946c58d9908aa0a1c7d3c46d157d3e9613980ee9f473e4c6b94fa1807a02227cfc53102dd36367c98d8f077e36327cec4990a1611227cdc5050ad13e660fa806b0fa9384e25384a91c252c2e6c7845516163e5e6c78d93094e35c27cace051c2a076c7004f9380da3b727c8c06d0f8535ce6b98d909d5b35047568147091a34e43448d449f1f106c04b4c07980e30242884f8d9f1636426d0cd911b4200f47c5cd2101b633ba7acceb51e21368603480891b42082c6c54f3b9cee05ea79ac5bd07513c462cb85e69d6335041e48d3c9d5b34fc1ef8d409d573cd47864da19b4201a410780889b4304fc6d04e6d884a3b7a72fc5af074136866c9868d1b2935ce6c983c71b1d350e22a84531a851f5612a85d703950036374800c8f9717741dc47c38b9e0ee20e6c1f303991efe0c88e5e8f730ccc73645c18b823cea3d3c3351e211e967568eaa8f470e1c7c5479b80e23e122e2c0650b891e660328f5883ef06240fb47838d2e1e0a3c7c6991b411e3622f8d7282cb05540b2417982ae05e20bec15702f91a9e34b86a6834706240d141a1831206820b3c15502cd05a60aa816882c705540b1439186fe0e421cbc37f072d05ee0ab817a837f062c0df43ab87020eaa0ddc18b037506e60c581b88eaf1a5c75846a38d2e1a8a1d3c381074d0eb61c083ac8d4b1a5c352439587b20e52390c7570e411c163ab87048df31d5c37c46e38eae1b8a3a3c79b0e8d1dde3cd87988e931e6c3bb46cb8e921b2a36dc7490db51dae3c7876a8eeb1ee43ba47718f721dc238fc7b90e3d1b7e3dc86de8e6b1efc39a471d8f7e1c723a2c7cb0e891b263e586c88ee71f2c3b947858faa1e1239cc7d50e711b063e186c08aeb1e9c2ba478b8f4a15d23c4c7a30ae913e63c684f88f0f1e2427c47858f0a13e23a3c78b09f11d163c384f8861b1d1c18647438e860c323a0c74506191b263a0830c801b1b2400646c18d820032365c6cb00193d6e2e4806508aa0ea22e8c1590ba13d0602f8f5a9e43136c7904f0d80ca3d02168c38905a10a9e1c482a69dff0644786419f8b3a067a765c0651dfd33b601b8cec8177056c05d42058d320812695c5411a5539ce0f08eca87eb01dc1fa415d82b239ca077c15d01dd194634d8650843f065410f41cb8326072a0e4c1930391107e1c5841e82db05640b6416f82b205ba0bac15902e906c60c881b0835f06440d741ab832206aa0d6c1910359071e0c981c68bef1a742fb46b18d321ac2357c6990d5d1ab634c86ac87730e241dc4277832e09da0d4c191035106060ad8180830f056c0c3417f82b605fa35ac6990d693a0619b8e8087430e1c1d044c38bb2130a0fdc07503f5357e0388d5e9dcf0e1c7734ea18a5e3a827c5c43f07413e26008825301a5131623c84c49f0f04740134f8583ea02227c1c1f91d853e06035819303ea094c0e54f7f87f63b6a1cac03907293df62ea8eda9ef70fec1c484b905a13d2603581f91e911c663a487189eab076c7aa42bf857e0c827bcc5d30cdd3dde1548f389def3bdc2f34f758022034a797cf2f0bcd0ed61da8766839b064c0e681cb057e093a7a4c1931e910e561bf859707293dce0f98ec29ee33a541b34f6b87023daa249c2531e0d121624984849edf0dfc1ca41bd831606f27aac18b0b7e3d5279dc18b1eb6091479d42c784823c1a0e7c07503260b1c0e74ec383263b0a7b6c02b00fd3dae25383aa9d870b0c7614f69855215c27a4c5db1e913d9e3258f658bb619ba3d7c6db0f5e179a3e2c4c10f89130e1c4807709860ee23dbc0610f6d3d8e294849a9ec3173c1dbc38900da0eda39fc7d50e7e0c327afc33f05493d7612082669eb7170422c83a89eb30ab47a04f578c9619c26b1c1931d8512860c98d62893b127427e84a08ba314b40b745c78ba207f420385c68dd71f0c3754f55855a06f27a9c5f10c013d46075811a9abf094c6af4f4f8482034a2e2c381057217147a08f359e6a1daa7a6c443087614423e2c4bf0a211e863e287a10ae93d2e2e783ef0b8f16a42f742af8316015c2e382ae9e930b140e64f4786fe00bc1ca4ef98de61bf23adcef90eb53d1601784cc9e87192c3374f41831617240de41fb8ba207ea79fc3811e720eaa79ec4bd0ae13cee3b58f350375) (ReplayFast.packedGroup 6 0x3407a4765894e1d925f2cbe51795414e0259052a11701641d545af8b5e422a846c2c50ce1422e21e83a0a11301640ef807ea10f076403f4a8b848a2a2a842d085033d3df61f98f7c97cb2f4c1e18be4a10b1c3c36c80d685fb14ec17e508389460aa402a8f50a10312e4166507f86a20daa3c7c52b06861e3a83ec2970355183e05281668c13182430785908e7b1cf43a741359d6601148254131826204d401343af88e2184c297847909ba0e641d784970aae2e9a83dc47909ba1262829c29b20a5183630686070b2141e61af8547026e060a83bc51920b941d61af812502fd41ce2a38127030141c62a38127030504ce1af813302fd41be309844ea0db146482e877d0aa141ae233853920d3146482e90678efa154a832c0c308ce05f47698554a0c7155407286e38dc61e72830c07d01d10ebe2f483af08150bf60be82319da61542116c23105fa08b282fc4df20a14176199809d02cd416e29d89bca0b30d2435850578a363f3480d50198a664062825c5332095415608282a2a0a716d40d8504d8a6641322e8c1070ba140b61a0902c8f0714547f58782a0a3041c24c504f8a4e3a1a826c10520970d241b750498a8613842b450298a4a40a2823c72d048d411604c816ca087145c3ab5041842a1e9a81fc48101dd40f601f8088a0770cf435d8cbaa0730cf4763503786720bc41be503580e2071a819c4c30f960b2a818c735051540be04c8228a05b04140b6502b8b6206b27fac0f11fe940a635d8ec6a04f16c40d55025836a091a757ceaf0515408e2908fdaa0430c2c145501f835640762da85b10d69406e2fe851b0d4d40661a48ec6a02f146c3c15015869205c2809c36906060a2a217c417085d18467f1874c8387070c717460b8c22182c2c84ffd868e3ff2808c26d0541403e282844ca01b3a243514e939d261a8a805c36920133a2435250078936142c22640ff8a4e05741b78045014e03fa37fc73d0dfd4016270856e9ffb14947fe50038b660e82800c5d703913ffe23e80ee9ffb1adc7f64ffb9d6614cc11d8ec69ff304141504ff788f2131a7fac65305413fce0da82ba9fe33e6c2264fef821a0a827f6c6151d8d3fae3e887770a993fa62a2879e9fcf13542aa4fe58bb20eca7f1c7c90ead3f8626b8e548907120c2884fdf84461b227eec26b0e7d3f6e2a18fda9faf3f5c2154fdb89b615aa7ecc6cd0f993f5e3ba86f49fab17641db4fd38e921f427e8c5b503553f3e3e686cd0d253f363e78775085d3f2e24d8497009a397a7e4c04b03513f1e367845a9f8b16ac0d54fc3835606a42bb800f0395361603b8edc99770d64176837c99471b7c3804ca19b0a328c03280631941328e6c28cbb00c2328a6c2c05500ae01646c2476580ae0f3c2e4807f0eca0eaa7c8c5ab008206b21fec3fd1f213f062e481ba81af035c03f4fbf8b7e015c6d081bd04d60d4c364872f04953ef60398f7c87ff16dc1ff87a29f771cfc391822e8887012422183a09f73011c0d64f3786ea0c82700cf371d951c2638481a0840f012c103464d8b46380213bc64d04ed3ede02585b5053606ba7dac781095917d611985f5043d3ece017807e9d8707bc76144b583fe0a5c0d744b3896a12cc288470d8e1a06827d8c2451b411efe3df80b2875316ec22983a89f5f16a420087a380921e8a7d6c42f0eea1e1a7cac5a91f29081e10385ab1f570a540d74ee980f23ba27d3c2851f4d3ea62d183929f4f16840d04fa384da0b32386c70d01e90fe62e783f90bdd3e5e11a81cd0aee06bc0d6828d0466093c19082c1038d08d611a829303513e561f783a09f1b17740e54f6b87263ad42f34f6980ce023c6c14f6780720a0c0d04f5b80c20ab40de4f558b6a06ba7a7c4fb09913d262bb8eda9e5f043473e4ee3824203ba76fc5ab03593b3e28185689cdb16dc0d74e1b8086100c0444e198b6e06b270bc23703590ed61c083b51b19385602081a89c273b9416d81a09c1f01b41fe80888e1b1ba43864e0d8086101c0444e0b820a0d04702c53106dd380601d8f6e9b4316fc0ee81ba8e771b5c36a8ee50e22068477181bb037a0cb413f821506a61b2439d82bc88a3015c0ee8f6c8897112c27f84509b07172403287111e9e06ea6c0cd81094e360a097c027025e033a6c7cf591a7936360318f6a8ceb176c33a47418e521d026bfc5510e8a1e4a6b8c5db0395087610e85909a7703bc013405f80be35c40fe8d3b028e364a6b8c05f03fa362c6ca86830d12366c7b38d989a8b3cdc7a040918122087a6a0ce131afd34ee6ca8e0d0d023d246cd405f9a42017c0fec6411b39017e0fe8d911a8a34ec02f8d409acb108c76f405f9b12017c1de8f5b0eda1c646c981471b1a36526a0c1fd1a820fec6c74d419a8a364a69dcd4503fa0ef409f813d1c2a38047ca8e050d1216fc02e86831c32386c69d8e170b82091470881bb07e21c446a08e0a9a8b35946d081fd09a20e3c2058d950d0e1a046cd8d451b3135967078d8903fa13441d1840b077a36543438d99092a36447ad87690dde0e8c02f84d11b2a1a046b88f971aca366c7b48f509c1f04f4706cd950d1a362a6d0c4d103fa36842058e0d00da1a047678e0e9b4307f41f88d8e9b2f01847aa41198f0a1bc205fc0bf023136366c58f551ae1351e29084989a8b17647a143a99e5e0ea26a1c421072135063d48f109a7f))) (q (ReplayFast.packedGroup 6 0xbe2806ca1b15be093474a90b29ff3065c86c4f8785ba2202514c6a51d5241f2312c4fb201d05e612d80b182f202c4136832b1536299c68e85eb042a1d3459286f30e4a09341a08105205d02c60bc826d0c4a3fe4329833f020a02c41958a9b164a347428d900c8c4b2a6c0bc834f067e09b4195836d20ae1d320bcd047218e0cac1b6874d0de605e451485eb214a2a34705892882f3431c823832b06da1d343e486251f0e429c863832b06da1d2c73b869715be299c0bc89d69f0f0d04705902d1d0a13ec28986a30ca63fe482a83172205189682390c706560db43a686f321ea1a7c35f90de849b299c852897683d3189416e81b500fa0d9c3a5874d0ea21cb437986df0e3e093418680e703d21874592845d0bc243e2091c1231f0d411e1309046a1ab019c04450478d3e1afc8788dbc82f3055c0bc82152222411a058c0b121a9439e29f90e6a05f0a742988199205e05d274bce970e014446159873ea1eb43d451d510f823a3ffa886c465074a116a885c153029a01a4044510989be11e478e510780fa17940f542438616090c15d510586ae05f2881c185008e19da86dc51f066e43f40b240cd819a436a7e9d0171fa610ba880c0c106ae188a87fc1b51b3d43f67548e80a1f71ca437a41cf839e084a87cc6170c8d43de828902ca1eb42944a150f3873241ea828c185011e4142823c34f1a3a0854823874a8c03147c738410f9d82180207ec0fd021e009a878c2e905be27da877ce9506d943b62948e36a1d739e41b650e98c761132873d0e106d943961cc844aa1c70a8c70c849ca1c339e40be442f8a3617f421750df85be36f286ec41b20a1436e0658026a1b309bc01350ad8a520e648568496a1af0cd428f90a51d521a9286ac53102e9434e32982a48da31b443a94da39bb636440eb8da282e7348c69081d71a5901161b7804502e50876752821d064126be1a8834d135d3b7e0238edea18f0d3c8634045808a02da868c17306de011433b50cfa14a433674a82f8a197031469a50c9836a348a863c34d14e542e63d8870aa14f429c54980c3133d429e06080c5139941460c1818500de034a7cbc06b038d092618582489c6f0e642234e35818615040be4e33873213a424e41118a5a0442217c0a108c210ba70bc5fd1f2d1e9e74080f10ca61272330c4e920a1188e29f817c8aaf1d34379830c82272c0c59a8ac90656044c2ab824b0e9a188a2f5c32b202e1e9c3e983050eaa0db22abcb030656155c3a6824b8de614a4592830d0a5a25da089cb3516061afc089824b0e9a155c311424b8bf22c0c195824a8aaf0b5417c424b8f921a9428f90c682272c0c19590c90c461d3437987c9217225dc1a0811302ea092c2f585ed0bd2190c2ab82a30cb7011c70b455791be236c329865b0d46164428d85571649092e19586230e9a1f2437990b912ee044c1a0824b054209b456f82df1c6638d433d86871c6e38c426e85708c470cac17c8d1d06da0ba416f8a9b06a2286c56f81c113ae09b4857424b8ca60cac351851b0cc2196c592862308e2429c54d864714ce0d3c10a8d1d0c3a1d2c596872d018a092a2abc3990aad4326581832b05aa0be43a686f30f9242e4863c03112ed42e6740830d0ca62c9423883992171431608b853f02f542b62858446a14f0cfc08980b102e9429628f905ca0af3fd44bb4f97814208ba3a4c7490e55188e46f88db0c46191c12d845d08e2299c5928b2d014217f420b90568c4b031459646238c4618942c841ef83de3e5a3dfc04f0f7d42561e490a4a11316fc84a50658a724192843c057210d42161e79088806700cc84243a987920ea26c7c3d51b1d41be2d090a6a0bf11e482f4ffb8a5e41ba7fcc3411ff1035e1a38ffa805300a406b445187ca11427d8c0571f61111602484448c1f0ccc307507d866e42b2249c07109253ea601d8fa89f8301947e050598b6a41f27a2c3db1e89133601c84cca0370cd480d4675897a19d211ac1ff04690a4619d817081db0a440764e19809e3862814c33d20513e462999058841308247c84d1f880e347a3e5c0790f953bfe0278efea1870d6c8385021a04208a2307c51d0c1d43062a284e70ad542fe28e836b1d2a183a85ec173026a02da088c36f02e6023c0884ff5866e147c37987c902ca3fd474050bb8686043432f82a0a173111c225850b0132127c0788162a16f148c2398566a16b0c9c1b3430d8a3a0c3207fc34501fd2dce29b85190aa12dc65b98b710a2112c6258817aa1670b7417c408d82fa328c0734031868205c2006c08d00620032858c5450d7a15b2857c12506be0b22856c51f02cd42ae30c8204861b027c0b34247869a08541b3830d0556091a220c041040240aa21cc43908821442076c0ed04ed368602b8da0a1533b143264f61880e3d82853c2890341429603283a8a14707fc1504ef79dee06ea5efcbcb17be0f045e945c180ca1702780c01d1e0116be20085ae9ecf168c7b350a18b2e0e4a84fc3eb0b5d10f61f5843d1dcd08f6023823ca13b013c815509b80961272538c12d029908f62d8823d0359266e122845914e2266a815c239205512d62da84b48e1b1684144870c90631f7c04e8830a13312d40d79097852a126a84ac59303ba179a849c51f066e1a92848ce7906d53e3603c8f8ca11f1ca43a8500b8a3e402a7bbc7111de23c347bb83aa801b) (q (ReplayFast.packedGroup 6 0x14544b3448ba25e362a241c48b09051d6e3ad9086a39f393472e83d119b1473616a836a935b26b417482df12f5472e1948327065624628e4cd251b66036c67951c3a386472467c80d9195d472606d80dd1931471e036804101114716769817aa38734a467480df193908c629d823102f523ce050809d11e547061a890e0a37f28e4836893aa37b0d3c8a751bb824e138c26351b98182215a8dbc5170a2a2bc28dac34102b2436675290d9064146ce329914f8656453c86351b18bca1a4a8d7c53b06a246b62a98ed302f946ae1ab82fc935b25f417089ac8b87170c3db4ff386a63fca8d4c5370959469e3078e95116946961a889d6a34738648138f170895468678b8fc902d9467e2da8662a0bf14b482f5171a316467c2c84103a2e227dc4f582d713fd02ae055810302d944fe008913ea33f3c0401180ce857b0d5415e4135a09603dc09a907491f3066c4ff4249836a0b841248ff284fb05540ab88f882df14c4081816e84f7055413d827d02d10236060808c9e57151c795519d9fa2409c78b8eff1f9243d2357cfd1204e1aba0b7c0ad02dd466e1928327146504d609a80cca3330c941b6519786561a92325cf570c9639b2327c5d90c9d437628290dca32b0d5456f5193842a0cb436446a786621a9a8c8c4f50d4942ae1a390aaa30b11e48c242bb84d60d348ae873d05753a9e753874d231f0b9417c5177865e45dc186518d9df244028c5c0210036033a768ced11cc6126a7eec3531fb94626135828aa30f0ca41b64e8586523a128c2c4df0935460e30986aca3030d3456f46e18dc20be23a1d0310e8545fe1c3838b22c23fea8bec0d519d145ee19e86b0a28b173c2c8474186be451213ec28304fa1d04114427b865a09ea13fc27f045145e6172836a9d170cdc745427b8de21bd439f8729061609ec11441cba0ea04940e590ae835f16ac0d746fb8df61d5a872c47121c945de37c87d31d313a2e37987c91d160a1c74050c586aa43128bac65721f939b62bb86628dff013c73642bd822e14fc15e86ff02f545ce2d38662a2e345c455082e3159d45c616c82dd1555449628f8337224a41f28b7c021002602d2897d12f1b6d45b61c68387092d45ae05c8d06a2d32b7c8b3c66916614596193822aa147428c152422f864e08ba8b1c017001e02da8b0c023002a02ca899c3430cbe44ca01ec03d1f0943d6294844f0a16127a058c0b121e93ee61a08fb89e1f3c3c020829c9f7304147dc902c8163097c058515f843602a47c7515d869a0d9a350c2230d41456e2d585a70545456626e847922af0e647684f0f853a3c3c0d6515388f213742948399092d452e1aa8e349dd714a47754ca79966329c0eb8ca4a27f003c0695117a2963c1a179c2f304cd02c605882f121e922d6193836c916322c445a80269f733c3c7dc829c9e1f0a742da82a099473c3c35340b1806202c2289c0a10bfa08b2126cca301c102c64bb824d227e454c54d83430162027410a911704da45042898b02a2ab14bc30986b4a2a709348a8c6b90f1d44f687d822e849b25dc59a851f049a2a6c738913ca22f0ccc14f82a1033203c488b513b842a08a288bd13b02c509a62a38186849b44fc88b8269160229fc5228335214a027410a86f50e520932134c33902aa44fc54d913d066608547f7826904da45048a8873f0d2e2cd28a8c09d06661c8c126c10d049902c688b80b11489453e744836ca29b33cc6928f052297003c78551499d123a0289fc65f227d3ea62118fa8a28f14a4223501b866a406c7878e16a28b151c09b8186a2871764338514186a62b7a89fc653227a25dc59a90fda1fa429289ed11714cd44ee87d8228a24b1be489241cb83960b3289cc50d0a02126288cd1191952367c0ee8db6a26f118489ac0c501c912c629f84b0a26714ac35a513180ae06f2897c1d71b3d070e09481c2a25b0d6c1be40a78a0a029c04b512b866e0c32894c3371d15432606090c8a24f09b416450d3866e434a514c3370a3e28a2881c099220544963e986a6a247060c0378184a2433c1c0bf4ce78d7e37a265fcce7197d447e6d386411b59072e2ed8071039544760338f06a237446c0ef81d91b11446e65381d31949446688c81db03b232ca88ccda703ca329a88bc26321e9445633d8db6a2271ce4378511183c23622881c6f720f943d687a8b02a1f30b846cf50f586ca02c2878c2690549437e28d84270d49339e65c81d719cd434e7458e8101e2434a301c0f10c05401e2949006a18f0cac35150bb8d7e36f2302c67317fd180e04c81628ae718142b98602a167043415150a785d629c2289c215013a0ca41b68e710e9a144c39286b50bf208ba830ce3520af030c74b41e988d24182058c1e9020a02c48258b34a01b0ca41a78e85a1de0c322abc55705f107a60f482eb03d202c413690bb1669081630982048c3f1ed430f41e995be02c416f82f90e9a1bcc0f4424b86520c320f4c97706520c3459a8b2502270d0c309852f0cbe1ad2058c0b102260b541a0832b05f21d341258e84822702c417582f3201a096c34f8279022602c417582f30656431c54d8b1512ee2b7c35f81e9143541561a88e34816300c405850478ea20d9a0bcc4fd0a16113a058c0b104ba05e2126c22903320a8a0bcc69f04f2044c0bc8b1512ee286c1268a6700fa1bd404e86df01d21194596502f85d2) (ReplayFast.packedGroup 6 0x8043468b528ed716dc1c38201178e1a74287831f0a0e14040c8876b1696193c3dbc68316bd1dae3b587b718b618ec63147b78ed62f1c2db83870d3a143c18f85070a02064432787b70c7648fa3dbc6831be51dae5e380030f6e01dc3b585070b6e06441c385010d3a143c18f864f0d06489463e47b783a22f1c91685b90006305402b868318c2174c62e87b70f521eb438886d9037a3ec41548b891e7a315c1f2845100522e745b78237011e1efa3dbd08907ca1a2462b848d18bd1dae25d83ed1db919e633d9231091a30d21ffc5d90cdd000e10081d10406000c5a38c11185e2eb402b85bf0cf230ec3b583ff184e3c443d686d90f310ffe1008b47040630bc3b585bf00ae074434e850f063e141c2808191070e16dc916864f0ba630a461987b70f521eb477886d91b1a3cd46168453005230ac1ff8b6a8f6f08045a38203185e1dac0e8869b0d322edc61a87b7034a467a5dbc5bf0b2a179a3dbc50703220e1c280869d0a1e0c7c2db864f1852414c5cc802b0eca1234616476b87ba0f446138c290bb248b233cc20100062d1c6088057175a080c61781d1062a0c6c79187170db2098433c83e507ba30b4613848f23de3bfa33cc67b186a414c7b68b98872710a41c940038406074400186790ed6306c02b82af0e2e1b643db8c47005e01fc5d5c3d718d62e8e3228c888f6f080c33f8685190a123463a476b8d06000a33cc20304021a0c5ab400384060c6c18c82c90402074434d80030cf2450c5af467987121a74287869b063e141c28081910f6e306c5d58c2300aa1764327922d0cf216d460984b918421e6460c876b0dad1ede02b87150bb2321c5de8d970e2e1b643cc8c4f0f6e0f9463e848d248d1e661ee8fb28e2b015c1c4869d0d36064491685910b6a1c54923867909721a6c283850d0ce2132238ac7150d36321c6238c850cf200bc03f84b90dae31d43b5cec51e891c5634d8715190e311c33c83db097231d238ac69b07ca0f7462782511889000e101831b06320b2410081d10d361dac916800324a2493c910924d0cf2489c251871507a20f7461f4715840249545a5400399421a6c001867116bd000e38a800317451c5634d86711779000e15680030f32365c62c40038d361c5438b86ef0db2000c03f84a3005e19e46274ba38d3648da3b5c2011942080c18d8319059207442dc876b18362d1460a8c2307a22e8c36a8ef11e7d2e8e1e8802900fe2da40158237172e414c914476b8402328410181d10ed6174c6438b5f177a31841e88d970e2e1b643dbc02900fe1a245be802b192608dc8298ba28ed70804650820306360c6416485df0ed60ab459f8bb70ae22ec41e885b90a0e143425184c707561d9c7628689177612345d785971e8d1dae2dc820304020744283850d037a1c5438b86ef0db21dac2b884a3098e495c62c8bb116961edc5ce800307ba123c61f5257840207441d5925507a22edc91087b7091e2e8292ac20103a22d5c59f83c30f6e2d242478b3ca4a7314c1e28b60a4a32d7c63083c5189d493e5a28c15078a304a926d24d16a6315c1e28c44a49b49345a483cf187d49361e083db1695492e2638570a49330b41e68c28a447488c61d92478d12324a911c6832445491663892438d0630aa920c683184d48fe61e8683192d48f625d8d84a47748ec1e483d5187d48ee62a83c3188148e691c83c3079a311291ccc5707b230fa91bc671184548d66148065182148ce2b48672a4631a0c3408c2ca45f15dc337522d8d3a1a6c0c883870b6e1642915c683192148a63448c20a44f16f42df8c14a44b1a343408c3aa44719ec61a522198b2311c1e28b56a43f165c2ca8c4ca4130cf490441f980d607e404441f180d601040f88088a43b16cc73e4f17852a3c5a77bc5bf1ded329e65381e303ba362290dc3510a761b1290cc53b0a2e46b290bc0c308ce46ba7c3c2df22b93ade017859b1edd39262d18eb69a87350c23b4ccd999a335c71f83db1cad33366668ce3078a3922666c3c1079e3332448c8291f0e224290ac2a90e223c32909c2371c313b7e11b8ede9dfb172477e4d9f9b16367c0ea8ca8a42343bc735520f8a42125a65ec1d31979483628584ff092d3e868f58fa0a41714a424b4eb79d6e0e5a904c6bb0d6139f629084db1cf9481e13682eb1fdd481619e86b90409480e2e783b2a3c7478c7f352018a6e13542a851ff865e0592330c52d0cc142160169084a21f0cec89650c181f6443a837c52121813efe01b906e8e7700dc39d473183ba3efa123c731048d40861969020876b018c1da412f80de04ba819c07720653dc61948f70a3fb0d3c1a68a74a3f733241ea8cdea3f30cd435151f78666059a8fac53b130547ce08f80ee9ee33dc40b3448181f212028f8c53b0a6e274a8f7c48d054146ae06091aaa3db3aa480b5105818244128f5c017001e02ca8e2d1c50aa547a62ee8590a3cf475c8ecccc923b2337a18bc317061e0a7a8f2c55523c710cc17c51e18a2e14644ae51df88d611b44ab426f88fa09ba8eec3dd1c81476e30a9132a3af475c72283c51ca547661e18cd0a3af0f441ee8e3a9dc716c430d448189023b8a8eac4d90fc5474e26c8920a3a339a44d682f8a24f04b489350bf92aa027c5794ff9866642fa07ec3411ff20a8414f819101f934fe04f88e884df09bc69f4ee384de3b8a897c5170a32)))) (q (q (ReplayFast.packedGroup 6 0x15d41d584d10d1f1434280849687572e741d58bb30ceb19143448c3c87572ecc5d78643035e000c18c831b0756311c63a8c2f190a321c7db8ba1007219d4640859b1ede1d64778868f1882306c0ec8efd16ae128c631468f8756190c64286990b6a2ebc33a8c8100063edc623850f062a140432d8b75089e05d42148a0f120e1a3c7ec8e808ceb18e464443ab8756165c2c98c490c72314a1d5c6750f561eb476286d913ea2fbc0d780031f6e0eac5d68b9b141210245a480591ed92eb60018fb7035e3dbc5b58039167a10242738d42887b000c28785070a02143431e843c8ceb27d42de8bb3035e2ed42f383ab80063edc2de8bb3175e06bc5d88c3b184e2e6401c8f6f0eb23bc464a867518462eb42518063075532562de83a3035e0c6418d923518220eac0ee84a3168e318e2b8813f05912ec60f281db178a2ec45af8c4189be308a5dac1af186a179c0f281db16ba2ec46104bb3976a2eca60bc69b0bb642325dac3ff0a0214340a2849e9767140428683ff092d10f663b865b08792ebe5ce86430c8a2eba5d8c40903e12ebe332897b07fe48fa5d1c04b1f552dc633d89f58aea31ea4bdcc890cf63252157c1d9055d15d60018fb7227110f62148b70835f0ef40d7857512f63b9c21e89f50c7e494a4fac9f507960f1462049f5969e0efc5a4443d835e0ef44bd8ee7087a15d45a58c3f07ae31544cdc63f18c525ee2ba800312f6386411b844c92f715d431a80030a1e140431e8edf089d18d6001850f0a02112411e8446889b000c2878501089a38642248635089d113628785010c2e190c22645758aea2f9a3c4c67b16bd15d621e81af17ae0f445a044cf9dea2d3c1e88c54835f10f400180410f12133c0d786ff0aea316491c806b00d22ec460a80671712141c18c831b028e25ec6144575887a000c26786ff008206bc3c4806700d201ac2ba83c317cd15d628383190636311c6098b87175e48e40a3897b184d133e18c878900ce141c034818700d610f41de8003063a0c6c28689f517462eac2ba85ab161618ac16984cf04ae2ed41df8b8b182e2ecc4cd8c6c976b0c7418c82570a0e061c6098b87175e266c6254bab905e3b9a2bad23b0ae92e8e4fa843d174616ac2db923b18b12e8e21e844113ea01041de80030a1e14040d68237089a3b9c91d8c590c82318a4fac43d175627d43218c5893eb1e24034843d176201ac60a80671712000c2838319063625ec6148147174525ee0c382d503b60ab4164897b018627d25d5c789063201a4035800306362e741e683c317560b541648f39192e0c5418d8bb51e622eba79cc315063630646098f31828647ba64bc2ad03b627e25d5c31506362e8c0a3814323de309a5d1c43d0a021434924801f212d2e763218be68f1301041de800301111c6662c8575988e0efc635443d877a000c2ba91c7087915d62ba829b077a1c646238ee70f1220be001850f0a024274909844c8f131c6414d8ba28e3315d41f183e50cf3178c38c86830cf619e41ff8c6f0c8a325238cc50707120644280869d0a1e0c7c2db864f18e219263228c968bc71a6c62285b9173a313a2dcc6830cf6309c1ff8c4c887b0a6c5ab85e3087a000c14d8b570bca20ba21ec1910aea2d242db81ed168a062c91685d516b6141c1c485010d3a143c18f864f16be16e41de804f05362d5c5d58b4f087a1c645ac87b10be21e243248b5d096a1a0c5a34bab87be2d4c246867b16b91c6691685d516b63b9c21080031c32088421e8f5316b115d65d583dd077a0f542ba8b4f0c8a2d822bac003238d01462da85b10aee165c1bf82a71e92014403b807900da2cfc5a28b5316b22d7459d85bf0c622d6c2f882450aea31845af45758316192415c8575037f1c640df4bab80060a6c5d58b57077a471a14dc1910b560a6a128c69b0bb20942791cd6321021f2a755c62d18c5365e5f78689178d32860178d6483db1a7434d838923d1000e0f68002992312f4611c69b1ec9000e0ff8002977b2ef460c83ff1842318433d8c2298c31a6c5ce4bbd87121a74287831f0a0e14040c886811846193c2da868718412eee34d9142976f0ffc5ae4b9d8bb212e43374b6b8b2e0f747a347bf87ba31023dbc67b19210ffe34d869907fd1dae03980d28db71b547788f391df90ffe14b919e84071a6c337867109460aa41ff40038006080c5f343ff9d563bf214dc69d0d360e248a24003978e000c100876b05362d141ff8b488cef10842e0c047046e19da1ffc2010b822d2c3468b5309761edc34d83fe8b8316fc10081d107863c442cb83c300ca1a0c5af85bf0f561ea476287111de206ec0de83ab04820aa42518f3116b6170459d806f1e0e2ce401a8f6e85371dac5e3800303a21a6c34c81910d1a1a0c34487bf0b6a467c14d9139173a2dac5cf83dd1e8e1d643b187110db62edc25e85710cde0aa42dc85d9226230525dbcc2300ae1e625cfc69d0a1e0c7c2838501189e30fc1c4864e973b165c2c98c530c7631225b5c76b07a216f40e885e70f563b147a38bce8f7f1a6c90f8c7b1926325461084bd1ef2015c3378c8f0bb2317c1d4864518dd1dae5e3876b0f7e2dac5ce868d0d1231ea5cec495173a1a3460c4b9d87a2016491685b903a21a343418b9f18fa00ac03f8f770da92dae24683150636123c85182611dfd1efe5e387bf091a08043448b5c8f7f) (q (ReplayFast.packedGroup 6 0x48945ab40538bf21174028922d00063864283850100f6014c5d582630bd210442ea82b9a466191a11ecba31ec5082602885b7009e000c280850d2131014e02984e500a2000c70c81ed84c61812029c45d17560146028845d00a601ec4cc829b03da177403c8ed71d9a138c20941ed83da266414d805300a2117431a80dd01be2e342e08b7483db07b4029805108ba18d40d780030d3a164c1048c1303ba42240c387a904821c4411e842716da196c2e08577170e3ec45cd423d93320a6c029807b00a2117431a81af0006280c20984d10bc5082602881ed1332014c0d78ca11d8a1eac844820903ca2ef46084209835e014c0f6805119423b143d590891e2216ec612862f183d07b611e805103da31242128b7700a6117431a80dd0b822e3a0f6c9990536014422e863503da014c03d89990536014422e8209082618d40018a111332014c028845d0c6a079430d8c3107fe30ea104c9990536014c028845d0c6a06bc0018a030c3632040ee8ed71839014e02983ab05362d2c1048221187e16ac028845d0c6a06bc001861b0cb6316c5b7859b08460e4c3ae87b11ea618ac62e40538756014c5eb42b188ae2e2211ec05108ba2e82029c05108ba18d402982b1047a186c5ac423d8756064460d823d0712014422e86350d3606442ba82b90d0e1a046458c931766176430542b987121a74287831f0a0e14040c88c7718f616c433d864f18f908f6028845d0c6a06bc001831906360fec7bd843d047a04fc6b1842517522b4c5e282b917ed08f60018be9047a2d9a158c05300a2117431a81ed8c363202029c05307ea2f9c5e7806d00060c6418d81910562358c0f685b5087a1f541628c8e887b3dec09f814705990ac65f5805108462f140c8869b0d3a0e242ea85910b6a014422e8635035e000c280850d087a076c1588a02887b064434d869d071217542c885b50d1e051c5e343f580a60e2434e869b03222d5c5ad85d50b2216d41dbcb5d0cf61a1c5af8c6116a5014e02880030be2014c5ab8b490b2616ec21183b71672363c69e87590eba1ec42ff80db16760fd45a282531f190fd65a4837f0316076c3618b470caa2eda1dbc0511692108c30e845d0c6a000c18e83190cb617042bb85b516762d7422b868716a60edc7668079168a095c54543b789721e22029c0530aee0edc02985b50a1a1404158c3fb092d014e0298041000606b411b83ab032216e40208003035a088428383890322140434e850f063e193c2c9805108463d4c3d987611a7a35945be80390d022dc40a18b6280a7010402885f1035e000c623859b0846014c0d6865b04422e745ba405380da15dc2da8f7f0d1d01460288bb50756014c62c83ab1335014e028829b17cd01465da805100a6312c3168c5280a701445da80531332318c5ad862d16c1014e0288bb500a60eac7558c5c80a701445da8c23035e000c02983ff0c620ac464742c58d0e31e2158c2b1183e42243d58ec51d6d0ac66b182c50f6d061e0ee80571ded014e0288bb5030e18c41f985e1035e000c18c831b1866079402983f51e460b245dc8c1f13e60ac438a418780a22ed43188c790d1a30ca029c5d9245501465da84c91332061c2dd8c230b2606bc001869900a21334762864900a613441f98bc703ca281c3228679005e0e4c85085fd13ba08dc5bf40539846164c1d581af032219d40f285e70f521eb438886d900a631342da81ed173e0abc60940538b2606bc01783932142014c63d85b50879014e0d7802f214210840f28395210e1e64029867716f617045c94677800606442da8fb7188119d60018c27185a30d41ca8fb7173119265da84c90ce913362dd8593035e06443d585e72112079460881ed0b6a30d43438ed707e630b2028cc230b2606bc5a380510f56179c341868d17622d4a028cb491846164c0d780031d8a0e4c59c865b0d1a0142264c999030e308c2c981af000619243d587a91d8a1c441ff84c90cee2d245ae8393099a2ce44bd8b3c8cef0ffc7628c230b2606bc00186771f62304c6108393099a2da45cb897b846e3c5a33bcc230c3a3b1433b85bb0b2606bc5c281dd00ae06f4154897a970b304c5c2839300e63c1c5b446778b2606bc18e83190482095c6d08c13072600bc5b48677214125ee7628c23035e25ec5dd8eb7189d19261ff8389184606bc34e850f063e141c280819112f6305434386490c9e318460b8c19211201442f14c1596ba324c8448c17184125ee1ff85e10c8a25ea4ccc3ab17ad061e1d58c63030e102462b89990d1a30a24ccc3ab003e1a1c62f4187808218740d78003063a141c18c81f121aa022460a8b8904ae01a41228a85030e030c4cc4c6380060fda264c0030a0e14342ee8d6300f23b0c1628edb1d9a0fcc264405196a60fcc0284c4183da2e5a61dcc8b0cf631846f94c238c7a191464643f787ee471a60dcc490b6216e62dc8b9e976b0eac62a829b18d62ebc1d58c55053631ac1c4869d0a1e0c7c2838501032216d432783ff24892ece34e86991dc52ebe637867b0d0e31c46308c66973b043c1c943ab973a0eac5ed4b9d973a18bc5ff4bad84aa175c3134ba18c6a186a5cecbeb075618d430d8453179e0eac31a8be908462c7a4facb07115627d230dc69d0d3216c411c861a9737189c6254a0f9aca3ad42de8f1093eb17a42c84393806a0e4a1d5c3ab09a2) (ReplayFast.packedGroup 6 0xf5472686451cad132600a801d077a022421e444f889e39041e18e5c889f0f241df8e44887b0e1c1c4844f087a12dc31f8ccc896f475c1e783e507b638f2227c43d089e18fc2648389070e12dc226c3c1079a332a21ec43d0899156e01d8e4889930e241c391d889731f7404f8840896f3314241c3d919a5113e1c48387199911361c48387089a332466883bf19b111361c48387089a0f2c1eb8e3a889b0e241c38e41078a3932224c53b06aa471214dc8c7004a1fb2143c44d053615bc14384e511490a6e0128287053611342278449050e120a087c5f1021d120e4528389070e1904205444f889a0a1c1c4850717fe2f5c5ed862f17d6114c789889c889b11d414388a4853705643f184750a123c4a143c389070e0a1a012c389070e13240128287850e113414d8bdf17a60efc25c444d87122f5c1e183bf0b9a2f9a14dc44d050e0e2c1c6844f0536156c2b0851085370e242e585cd0535113e1c5838d0aba158c288444d850e0e246eb855f078212e46f44287889a0e241c38bcf1b9636fc5e583c70892370a012c4c907120e1c2dc85cd004a36fc6e283d1079a32ac6e182870aaa1e4c3e48e81028e1a246d742878b8200941c383891b7e13242dc85cd1b8a0f346e183d119561a7c0a18d67050e051c6d7428784f215f42c68387050e198c6e34025899216e42e68483078a0f041e18de31966051c6db8025013241f40a186f30df235a43c987d30aaa3a0414385c0804b132424183c30b7217346ed83c11bc60f1465981471b6e37c4012801d002a008c67e8035096e050c09f8d691af203ac2c287930aaa17044588279089d161674587bb0f923a042cf8396896f10a431c8dea890713242dc85cd071237441ee83d9195a373c24181471b61120e26483890b7217346e883d91b9e2f5c1c38be50716175424186831baa12dc2c245d5871216e42e68dd10d12374a2e6c6410c8637822e5c3d3077e373a2dcc4c90b7219042af45b987120e1c2dc8dbf079237122dcc3bf07aa37422afc389070e372c1df8dd6887b10f41c483870abe33141e38cc68abf0f4c1e08cce887b0f6c21e444f8d3e15f42c6866307160e1c1c68529093e113c07885f90abe44a22d5d1ed0c1d15d60c6818f0d9112e625c8bd917b611246f044c9914a15d427284c88aeb237c212c425114a147c2dc85ab0aea0e1c3c986f30f9244a483e8e81212603c404c86530bf243d22d5c5ab0b961e4c37987c920fa10a484945cb884a229428f85b98aa614d429d85370a720e241c685b88aeb10942ba45b5813e3f5a2d5c5ab084a11342da88a50a3e0e241c6907d0de61e4c2a985350a7614dc29c85b9901e46ec45f45ab813e109422685b50b5614a4212844d0b6a15d62d584fb114a147c1c385b90f2613a42ba45b987120e342a98fe70a7622bc8dd880a8b5716ac07891290de61be43c987d30aaa3a04268865322d916ae1c3838d0b561f443bb855509a212622d5c387071a3a04329849e889b16ac22683870aba158c5e78bcb1d2116d62da851f0d3e15f42c683870b8202c43ab86630fa2127437b80f1225116d627488a48b570e1c6e045858b0a16343374425884a2292224c5610ab63a42212c4250892139446f4449884a134428f85ab0b6a1e4c22445ab884a147c2dc87930b5516e622e83870de641f404c87c9212617e422588ba8b571344224c4dd0b721542212c4c908ba0e1c2d581610d3e15f4012801d002a16340118449116210942e080b5013e02c432b86631a21170605888708b7314e429b88be8b6b0cdc37987c921be41f22d5c45d0892119c23588aa8aeb1bcc3e487a72251109621284231451157e754909289930e1c1c6852109921264266c65301e2436a264c387071a483a25cc56517f615942ac855f17fe3a4222bc099145111361c38dca88930e2c1c3838d0a52125c8a384490ca617e404c9124887b0e241c383e1079e38e2213c45300a5101e78080d28583091442e42bf85820afa200c5990bcd0ffe2a2856a87eb197c90343938b360e4a14dc29b1bc637641e48dce87570eac6ba84a91ba90eae25384a51af50c7e24c900309350a6e14d8ddb079a373214dc3df078e37420f6c5210ad106be46088110192217a029c3bf1c023ea2028c5252411000e0f68053035e319c028922d00061bfc18f8c2b052e31bc343867d05350c7e342868d053731c42e68c6a835f000c02886ff0b6e0c7c14b83ab035e3b9c3d18645089a0ffa0d7c051063e0eac00186ff052e3edc91681af080610041f5829b00a210041d5864507e90a6e5cc8c2f168e30a491285db182211440ee829a87ff30f41fac68d19110eae0f6864518fd0c7e0f6800300a216dc280850d063e2e8c24d431f8006014437f831506363fba0f6c1ed0c8a2ffa0f6c00300a238645d584e503d90ae619b900a80a7000c028909d00a62fa214dc6d5242a1b6a104c45508a62e42029c05308ba014491685b7035e000c34e869b03222eac909882f0412101c14d85cb16962ce45ad842708a627d2104c05108ba2eac0298209080a2d02104c00300a23864131845d0bf21a74283850104122eb415c420988ba01440018e1904c617e491682090ba6191c162c5070a0248ca104c05104120b1491685df0c5e48fc64442c580a211745d580530b6e0e1c34e850f063e141c28081910c9e0fb41f88b530412))) (q (q (ReplayFast.packedGroup 6 0x824109812f04ca19ca097c12f000615945ed8bc5177e2f1c2cc868317ee3dec5eb90950406174c5f5420980020ac41048097812e000409b831906360ad400082c5056e2ffc1588137058e05246489222858f000c18d8315053a3b5c2f0869b0d321914331848d0b5a3c640018bd7177e2d045e78bdb17d200b450742c580020ac409b84911b2d0ade04b8bff00020ac409b8ed7056e191426742b786320c6c15ac06b03ea04fc15a409797fe000415881371dae064c2f0831d0a1e0c6c286825504a61914163806b007a050c15b8097058a0e22163c4cf0bc2000c5eb8beb17063c6422c825d14090ade00183150636050c14e82b7178e2efc1418b94858b005409f80431a750ade5588bd717d611645c142b59ae20b340e3421780062efa104ca09025f000c104812f1809082600181e103b6300a0fccfd5098d06e6283850d1776492a09bc2b1000204da0dbce63093104de5f1868d178d04be0f081d7182101863208be680032ffc3228bff00060ac400085990b2606da000c00103f20824158812f00c22f1402b82a9000604dc0dc87a90f5a3bc436c82b5042e303a15ac05700062eec2b884a31dfa302410bc02d00fd06e62df85e6826f0ac40fc8209000204bc5e285bf026e062e3d585e6826f085c0dc82b103f22f142df818b026e1e8210bc209114506e60fc82b1000204bc3338060826f2ffc0fc8209056200040978061178a0ad415b82d50d2a1a6458b8a0906f62ba419583690e961d343e4813704c2293a09bc2170bf6464439f412f800607740f18c0280c30004158820917fe07e43178003025e303460f85bf00ae0182097c001056208245ff80030b7604dc02b81bd025e1c443d49089036f18ec605413783f22f12097c5bb00c306f438887a90801000600a8387056208245ff81f90c5e000c34a8b4f168a2d6c5a18b370b7e16640eb8401212a1eac3d48b4b1d8a3b9438887b5058a2cec039838b0132023c163800100c206840fb8b3f09862d7c0db81b915aa090478281370c760ee45ac85871f5204bc0248b48836f0cb40db82b704d618842f985f11f750b1e0018b4303ae16fc20087ab1dca0e2c0398599058e3bda1c5c00316862ce40cf863b16b10e1e158820903f2000c1058bc5177e075c50442c5848a017477b42b1870e2f9a104c38717ce2ffc104837b058908260a38209091a0ac41f183d516910ac63df8b4e8413133c1db83e3175d07e65ff862f070e07e476b820918d6320c1c58c5884130e1c76b81f303f2000c1048d9118aa31b450481e3169e0e343d38b1084130e1c76b81f303f20ac4212849f09260824588449f9622114c5ad80df16f11096001850f0a0e14042868b4b180e078c50442b196220e3410482b118b90e360358f890f350e2e2298b1083f307e476b8389a4761c620fcced70712010c0fc4389899e31ac5ab83cb18b10e1e3208bfe86e3119c1b8429b86a20ca428c90ef02cd0a1e23c84db092d08b60cd822c804b12ac6e74015802a12e4012881906a20a1c46f861d070e0e3433084e905361fe200ac8a5002a134425c802510320d4414388df20ca2332012c02511be0a1e2738286804b109401288e5097210941c485190db61e4c3798e6b01e2158426f88d7084a0e2428c8549093e0e2a212c49f0ff10e26212849f07120e3426a91d50ac61fc2212c4d1002a056c0b0802509aa109434c852b1d22151c46b442587120e34468856308490a6e25c83290a32058490886c501e2119c2b0829a87171fe446f838b0efa2dca1c5c7f9071612e22c6c3291f0d15f61af812505d63e8a24fc0310afa16340b885b9093d19e628b867887170ca40b3809902c20e2c1c3868f1ff61e22407c32b1e2912e625c889a901736ac6fb82451a6512e613184b88c9f32fc0ea81e31c5113262648d9c89730a443fc868f22c21ae4327880b0972341a405c09d1a0d1fb626a906c8fc7145c3eec75709aa3faa3ddc147027a132a36dc6db0aa11ede29590388f6733740ea8e268f4f11645c547998d6e081402247899176027c3fc471588d6378236dc5391199127e1c3838d020e127a364c35111691b0e7c88491209510963f1842511411a761a7836c8d1f239401287f88cfb3a5c0be467b86a2461a33cc32b0d6519de28c8329243519d63ba8796886710cc1b5464fa15645fa324cfe30f2518d628c87b88c5b184c80c461d8a7214ec407408d86ae023230dc0310cc5182e7c8863b0d69177e2998349203208142ef45e3868e3fb22efc6152179176e29585d58d72173630a90388b9719a471045c19d1241fa2dcc3490cc5167e1a48174893f14b424f458586563a4a2b1c547237515861c3838d0abb14ac24c44c9996e07546d642c19bca36d41428d92850f0b0423a856f0d6e0a1c472443d875635da160c8a5002b10f400a84c90aba1904160455d8c8a10f2264c01507a60f641e0843d071219043228e4e887b132400a843d070e083c2ae83c1079a392a2aec389070e38fc1ec8e5a889f1514293856a85830e241c382c11c7a0f7c71c42c1879a0f1c7214015887a0e1c264855d002a083c227401d8a4a150c2b34015899210f410786451cce15741e18387087a132400e8d4f077a00547c2863104ba388c72384590581008e1b09070803b0074264802304ba034a2afc4fb06dd15761c483871c76132421e820f1ca6) (ReplayFast.packedGroup 6 0x462c187821d092215fc0c980130b1e0644010829704260d643218663238600c40594297802600840b880b319e60a5c67d43598326004c0c880210426190c31b864123864064059421da31615fc009858f032e0644010829d0cc6412c0598cef19e633a4675828306b105ae09b82d300be07442fd81930026065c0c8802105520b2c164816b016633bc6788cf3043a12442468ceb19ea33b42d18f670e0e1c3c38887611e1a3dbc67b83bd098508762fd8013004204dc0b580b300be0b4c0cb8193059233cc678819119de33ec10e8153052f1a341078cfc843b125467a81390076168c64c83db0eb63d1a0b5c19305a6065c165857f0b1e05ac34c861a82d705642bf8013032a006c0cb8021052e0c841a48f08826f004c01085fb1a0602cc05b821d0042004c169801b0bf6340c059801517de04dc6dc85d302d60d748c58d3106b20b948dc880486b32004060885282d7174c0108013003600545f78137032236646dc8bed032606540cb82c9064204540b58d6b050620cc433887310020d4445a914f0e9613b479d42d385de017a10ec34922a9067628b920080c3195c470405f8bf6017c03082d505a616b43fe40619036064c00981950036064401081fd016602dc2988061178e122c6cf85d3026e190c706863704ce111c1ae862b1d7a095a030c013004202cc05b85311036018441c8e0b05c620ca09bc1590bad017e02f882c80c305640c9819703220d6419d837d1d620b247528139177e2f140008b41077a04dc030405f833a17ec0c98013032e064401081fd016602dc0ac853100be0d6419d8eb105923a9409c911b178d017e0098021016e064c00d81970322099c1ae8e2f059608746c5911b011242bc096847101a2017a10ec013004202cc05b85310afe064c0c8821d2236074c0f08139027e369c743904b1b4a1904784868b1bf908760c98191091619046de41fd832606446778cf103a633ca0cec5fb0326004c00d8191033a33bc67881fd03ae075467e8c991c1e383432186370c5633dc67a8cf919fe109c68041fd8bf606745b28b670d1e0b542c3857f0b1e065c40e835d043a07f419e88231d661f6468383150d6e146441441fd8d1e20741ae85fb033a2d9c16a85650bf6067440f882b0afe163c33186571a05067634782d50bf615fc0c98013032a163c0c8802101660bb41b7830f02d60d241a081fd10462074415881f0d2a067433186571b5235bc17c86450c5e19043a88ddd04ae37b436f80bd01c20f8c0c34695903e20ac2bf858f0322198c32b8d9883fb004c01080b306de0d041a4816b016e15fc00d858f03221a540fe8ca50112198c71941fd8322064c6c481dd03fa365234ac013004202cc1b78341069205ac05b81930d361a540ea911e8d3715fc0c9858f032217840eb8ca7028e369433186871b511a562c3857f0026006c2c786631c6602242f78cb286df004c01080b305da02dc29881590b0e15fc0c9858f032e06441b7882d04ce0d7410e8bbf178a07540a08b408d1f0bb47ae46738182199e062880c8c430304430461d8a761504596460d9a42089c6974609a3820be22fdc84f0bf602743fa45fb813217422f9c30f0591175e1ac833b1d49174e0c98197215d16e61bb8ea48b5b0bac176883310720d4419283670e9639dc71a884285a70d7c83c85870326163c0cb81250cde0b4a2c8c81b013a1f622b2c0210036004c0ca829701660bac67945618cbe3cba286c0a1013e246a267c0e70dc6154a262c44d198912e600b800f0169127e848817a854309b417582a08927147404f8f7089030e947f044259b7636d43408db6882f0d3c8d343f786a243ac88243b79c6a119c82b43af8a2a11ac90d438d8bfa0e2a071c41708c21b7c3ba86cf01c610ac22d807b071e0e8c2074111830a448c088438b865640241b643899cfa1d341c3c0f10de644a218ec6f30f9244a474786a286370214040802686330a8c70c90f4862b433482e42cd80e63b72163cddf1a66037465a42c588963bfc6c8400da252003483e42b78a86131215ac5d704aa0afc0e440fd8b2e16ec2148f6a802b005407e42b1802a436214bc0152369048e00a8122826b005409a40cd802a033210ec0150439044600a811081ff005407f4131802a04c2085c0150215094600a860c847b00541d74209802a1822101c015174d06f600a8590804f005401341378b7e015c0ef802d026e06f403f85991c261b5a09bc05703be00b4793871682033b9c20d843508761bfc10481371dce106c21a843b0dfe080c0808eed047a3b9c21a843b04a1080e09b8ee70a161bfc7b182971cfd04de00a8ee70836142c37f804f0b6e06441018137004e09bc240813d1b0a0ac46d84137826e01b4158cdcf0d1a3742101cee7086a10ec0278f611b9a33dc044806704050826158813f04de082477642b19dce106c21a843b0dfe08f491e826f1dda094603991c2847b373467b80df1959082603680671b9a33dc101c0db1a4d04de0368db1003e08f2097c20107ed025e04b8cad078232aa04bc3db079e36fa000cbff00020ac409b8097025e1914101923d04060c6418d82c904a2082424682b518e20f5462742b5856a0f5492142b5891a4902104c20306320c6c16482512445080e18d84cf0bc20e242468319027e0b2491184df0ae104be04b8137056217840008bff0006)) (q (ReplayFast.packedGroup 6 0xb9404b42bb864a0aea12bc46704ad0b4e29482d287eb137c2b04389879e11321b1c5931ea50b261a183f484f70ccc13d42478ea6091a124c35304910aee16b82ba84eb14f48864243866a385a0f4c0a103d108761a9824283df000c0f741af84ea19420cfc2e50c1105ae17291e2816b145c50e40978866154202ec287112d014602880b5112d014604b805d02d60d2c759809900a20edc4644051833e014423388c881af3a746d5405180ba0d24299819303220084028804501ae190432282611b4620b2028c05d1d6602640b5834b00a239d442788b50ea21b7c203419f80ba05ac1b0881482e714e4362413786520d4429d867706da036c870409780a2236a02ec05d04b6014409b8013004202cc0c887f3016221bc424809d19de09740cd882880bb02d402886990326004c0ca81970042025c0ad805d013202cc0b9834706420d2c1af84d310be02c4440882911220bdc87f405d816a0144164801500ba067c0d78539018a215c3ef8855069a08720d7c88910861fa443e834d0a3239ba0cfc85f018a230202ec2c9003600840cf805d01a633a20cfc2c900360644010861301a634bc6908ce9044e213a04bc69f0322462c04b81d102e60b240d7805d0842184c05b8d211a5e18340cf90b90ae506be04b8173231602dc67441738026008413080b2812f02d402883890132025c32086450fea05cc41187fb06a20d8a0b9d18b032606440b98da3035e119c444829b10190e2605a8267059306540c883470c2a08fa05ac0510d32004c0ca819700420cf4164920504be462c2848263016a01741328b6519d20c842d6837303fa20a440e83890ff509160c9819119de33c46748cfd1a0209140eb881c8a131ae4902833d0a66173402244d3912e1fd42eb85191ee10e262358388880f236c464886108ce44d21b1c8290ff60edc4134257818a18d210ec51906521b147378467108504de42787f520d62322068c7e1013a20d2067c3490a66182a030c32f06190146010852500a20d247fe879880bb174c09b40518d6e149402886ad0c7a139c2b74051880e014406786b71ffa149434c857f0026139c837856b0ade0184284847507423a94355801b004203440c98195032218c432182570fea099c2e981d119e233fc6808cef19d233d467e8cfb048a01742ce83d91ded033e7fe80150d6e149400d8021061e3b1c067836101a218f42b6856f0026006c2ac84eb2386097404440cfa0de0d8a028c6b71ffa101c29286990036008419e92052052097c02882c90c7a033c2b6856f0a123a941b987f52386174c0a1821c89230dcc69242c982b61a641644407802600847fe80b287130c5c0608e9685130cdc28b92110512453a16ec193032a065c5e18dad178a3cda15cc37b1b590a7619b836d0e9a1bcc83e87530eee1f2428b914f0ca6484407888450a6e2dcc14e86c509a220f486f849d073220fa15bc2dd06d50a762698b72852f194c20342878572161c2c784e1053a0a1c175852108f2043424c86710a4213842e082b6850f15fc2c7866309c2150c29082871cfa04ec7fb829703d90a7614e82b90fea23841c4834b06a241c440a43898afe163c331832907120db214ec8e103260ae414e830f224e41c424887f503220b2e28f832906da0b2c8a745d3813a027c41f45ad90b2030440444bda31a42921c3c19703223d7a165c6530e9a0e1c15142b98fea0b2c15c429d832e064414e42cb8b1e161c33788e1097a064c0cb819105aa0b9416585ad10e912f628f81950322433c42784bd0de61f2483e90930eae02642fc85d310e912f6194874d20fe3fa440a42b98b1e161c33787f50652065c0c888e111a6220c2eb851f069a19a42c68f71057212f43a686530cae1bcc43a912901e20a9419f884f044e366a2ebc2df1105174e19f823e8b830a5c82445ad861e0a76086829c8b47145c2cfc32b05ca17043ab45659d7e4802261c517218d12f68a4836a89230d441a68802884f145c2a8440781e239f21bec517229d0d66299859e862f14ec88242d388e238da164c35b067a3a92117c7cf0fa61ca43aa822f060a0da2160c5231fe10abe0c981911b3a36b40eb86431be10a5e2c3801b1ddd04de3ed80a10fc9025e0098021016642ac8b740618a4a42dc2398613201d017e6c08d411c210056009801b004217ec02f82d3026e194c0308097002a02cc679820f0d1233f204bc09710e905ae0ac869906923a9204bc2d3026e018404b813f0ca6017c10787a4816f19cc0b587fe812f0b4c0c98197215e04dc0c88e2f2316025c31080b682d7030c42d40b783220b4c09b8193032e38bc8c580970cce1ffa04bcd25050a3482030c1370ca60b4c02f8193032e064404b82c91c5e0d7c18b918b06b2018443a40978322017c0c982d3026e07442fd82a9012e33bc6788cf319321684142802d03421c1c38787110db23c341578cf71a0a130c1de9086812f017c16981370322064c10986530026006c01080b3016e005429885ed0322064c1098653032e190c12e86370c821ab404b82cb06be462c163867f1b79025e0b5858b0b0e15fc2c780210986101c6eb84c30afe025c14b8853219621aa14bc65303220b0432b84bd119e0e94461416b90d2195c44f4097812e0f3c1e387a3195d04de169805f0bf604dc0b5835f06ba0a5a1b7c013004202cc70280b6852f) (ReplayFast.packedGroup 6 0x51c0274059806e366c02c8065888237ca02cc0371b3601646ea8201238d016600c8dc9030e37bc2df85970bce1eac76283931a0a1ea4778871100ca3f0479a8f69018a34ca01bc0191b92061c6f781d70b7e42a43d58f10806735146fb40299f3237da00cc019196a00dc6f780290b8e36aa014c029006e37bc2478de7003232d40198dd5036601942e481391af60eac112862b1a6637dc405845902820eb46dd876d055a06fa019c019196a3d8401b8dee803300a401b8def091e00646cd82071bce36ec24a868b1bf5006601b8def003237541f78ee91b5600cc0478ee0806734cc01b8def01ba037a00cc0371bde01ec00c81d51b56357c1414019805200dc6f7848f1bce0f3c02c83a3005a00646d58033075601fc36a8ef1074e357c6998455051e377a019c0191b5600a401b8def091e379c0fd8dbb0126022a00cc029006e37bc2478de7079e013400c8ddf1f5e16bc68280331be500660168029091e379c3b28d7b01ba34cc0378018812716840169085050a077c384408b892a37ea031c1d10fa900de01484951bf600dc027c6871bcd00de2478028805748f46bd4029805600a46dd8187081637ba014c1871bde00a42de80bf1ba900a60158bf3005236ac0f98147196a00dc6cd804f0b6e07bc32d80710116341201bc0291b56024c0c38def0056051c65a81e31ada00dc03186ec812700ac0a38cb5030e37bc0f18d6d08021eac031cee5012500de1de81f307a237547b98d630f96420c6bd40298052366c0c38def03ae00dc2cc8d6d00c637ec7df8ee50315018e246802a806f00a46cd802b00c60ef40c38def03ae06cc015805707a20f8c6ea8ddf006e00440078f7d01361c1c38881bb0482034c405409b852a00aa049cfbf091a37ea01bc02b17e62fdc84f8df3006e08841138d050f4610fc2bb91630126122425983b8806f427c6f981871bde075c6b68037036607dc383870b0e221ec40dd86311bee202c1b18299084215dc1d040298056061c6f78bf317ee16dc0ff865b1a0a00a41de8489028e32d41e88dd5020212cc166808b81b234ca014c02b030e37bc01481dd00c500a602785b703fe196c68284b51bf600ac0c38def0052018e0a38cb4805316543d780288057061c6f78de7013636ec04581871bde00ac6ea809b1b7602fc6f38063196a35b45f88bf50b32078c0798dab00ae114439d8115029503ce031802b1baa026c6dd8f73029502fe2df85bb1b5637dc03c81f30fa9026e0c380bf1bdd00ae6f381871bde14f40c38def1ada379c0318cb50056022e6cd804f096a0b1a015c2d500b216f41d183e500562fc45fa859903c601fc36b86d51bfe3b94778837b0342422c6c6827907561cec6d581f305860bda031cde7030e37bc6b680430752366c2cc843b07f237542de868d1b7637fc105855906f61d9c3b486e71dca1bbc2228037031203ac03184a71ea20ed4154808b05ee09e40d180f30442026c0b080b31a0915660c38def0b7a114e6c68445827a35ea1fcc3f91bcd110e76b8daa87f3061c6f7804307e20fe221dc043030e37bc1de83cd1baa0fe6036855901110ea60c38def1bce14f400f82c78d0e37ea14cc3eb054d0a3e7d780d91a090a0e32182c6830f19046ff40df8c86377a047c225196a0754016806f00e635ec6ea87651bce123c2468d6d1bf603ac3864019830e37bc1128cb503aa00641068dbb011e0ef41e583e11baa379c3e18fbd091e12ec2518df71ada170c6bd408f830e37bc1128cb5003208346dd81d5005a015c03f86d71dca3e9c6fd808f092a35b2047c1871bde00641068dbb044a32d4016805703aa01fc36b8ee5050606842ce86371be500660c38def044a32d40ea802d051e015c14c81871bde089465a81d500320fbc6ea828f1de2360c765808f08a634146fb80330c5237ca00cc1871bde089465a81d5051e00b402b85a917e62fdc41280df1a0a012404784430742009c21d847d0a2200643e18dd51b060a6636a807e852b12346b68fbf1bf50a3e2d483cb07c237541fc8de6844b019c1078e0c830f0a3c6828049030e32d40338225077a0f7c0448de70416123414c8dba844b019c02481d70b7e16642f387ab0f523b943888f691baa0fc4044820b1b7639cc7ad8294830f0a3c682808f088a37cc0eb8599017a2fc45fa802d07c642240c387ab0f520904772871103ee068411282230e6242546ea80731e0d0a3e14780df19690a3e14781d71baa01942cc83a91bee18bc6ff440b891a0a663448dfa851f010c03383f10112082c6dd828f017d0a566b681391af50a3e1f884df059900260e882951ada00246fd90591fa20a641478dbb1e1e00e60f28cb4801300e42dd859706fe195432b878b001203d214acfb71f9237ec14a86891b75101621185bb07aa165c1c884530be2187c3ac41f59f3237dc6dd81f503c2366c02084411be602fc20284091b92377c21186891bf63edc7aa8299051e35b47878039044235947608362817f1a346f3403b9b920dfc6f381d10bc20ef434686871bfe36ec6fd801f1b36062401d81d71b5615cc699840b1f06358c6bd82a900b605046b6864d01d61d643b186cb0dd602fa205c5e1081515ce7c085dd0817191420545618c8a37fa2acc20b0a7b1a346dd45098a0a140c6a5860322ad134e29585a70b4a1ab2226c2ed0ae110ce19486b2880f))))) (q (q (q (ReplayFast.packedGroup 6 0x80a02ec0130379009e009802680a70b4c285915680a3066c810404f89f6060a01ec52f230500ee23a856e8073030467440378cd20022015c6410c6e4062011c64f197e380c0ee8e1c8043148423a84e50acd006e29d83f6802b145c1b840138042006c131802306f20dd431d801302b23a94280850f00020b4c02240138036098c00980210166008c1ba837906f6099416e801502b63a9410b8bc716ce074c2c840158036098c00a8013004202cc01186450c5e19041bd826504be162c2c3857f0b1e45c401b824523920b8406840238036098c12f858b0b0e15fc0c980130b1e00840159171006e005401c80b3004600ec06890c9106100ee5b2803d06e607f2011c01503261ff43ff87d70046200a01cc01b0056163c2bf858b04be161c8b88037067602dc0c981911a46348401c81d3092100de132882c8057006c132882d0036098c00a835b02b6097c0c98013004200ac059803d01a220c40da8bc51d4a0ddc87c402b86b6056c0c9833b221e3a942838217178a060c0ea813d1681008e04e81b519e1006e44b803b00ba145c028819106563674011826104b600ac3fa801b103a0d3c8a782892422194c43a80f1070d006e011826100a2064402e8d9d032636b4009801b09920abc0eb8de11be2119c31b8e0f1c1a37d46eb80531b9500ae0c88d9d032636b45ff8bfb0656145c73a83451d4a0d2c1b6838b0ea21d4c2fc86df0eee00ac1b88099104e0abc0ea80371bc2038423580bd10f641d42d64037832636b40da82af0e2a2162011c05d00760cac28b8051002a01e41338023006e0d341b6838b0e9a1d4c3bb8371009d00de0c88d9d104220d40cd803710c9013e2fc81931b5a0cac0c88843009e0acc1558d7d1b7a04f426488268047005400980210fea02cc683813701a202743fe834d00460a7203cc01500a2064402e803b1b3a064c6d68013004201e43fa80b31a0e03441a6828910ea023c16a82ca80f3097400a80510322017401d8d9d032636b45ff8bf917f60cac28b869700f201fc04782d50126214c432834f042a34741558ef28127004c0ca801b032e0644010834105620a7c1a591b2811f074417c8dbd0ea6082c1068777196e37c401685bf0b32068477287ab0802022e23684d90aa901fe018883280f3097400a80510322017401d8d9d0a2e01bc16b8285237a2152037c61105f1017602e88da80a3017402886be80cb39dc18b40638a4e3c0c322844e80bb018c028904f00b9018e0288897050e15fc2c7866309ce149c03280630ad5019629386450ad2018e2818f1c80b3150c82484e10c8a15aa02ac5210a8a41bc27386450ad1013e5fc8d9d17fa3f7c6fa403d96ce16e40fe403b80a2238201ccb8117063a9201bc341020a0dbc816402f85ca1612015c19503220d1411f40298a2e0e2a00fce1921350066593830d12f1004629786b4801300646e481871bde00241de83c307aa0f746ea8ddf196a004476b812f01ad00460c38def0032372400483dd196a0f546ef83c31baa00440978d9a802300446dd8009077a00646e481871bde0f0c6ea803d07ba32d41ec8de71dae36ac0a18d6d1ce61c1c3888f5b005500460c38def0032372400483dd196a0f6402c4009803237240c38def002232d401b8ddf00121b5c7628ca100dd00260c380190022007c01b8413081a377c65a80dd1a6601cc00480571b56177401440098032004465a8dc9005e002403f40378032372400481871bde00dc6ea85bd1eb2061c6f78011196a00645b58dc8806f007c0c38def07e6379c01b80bf0a7900de0c38def003237240088cb516d600240c38def00323d646e440338abe060a014c0551d9a12ec6bd4011801200646e481871bde165c0278df30ac2377c21180110bce1eac76283908023061c6f785bf0b7600a46d54009801237cc00880331969004601b8dab03a2061c6f78bf317ee07940f18dbb0022366a019c01f030e37bc00c80391b36078401940398012019201bc1871bde07740eb8cb50882366a004c01f0032061c6f780091b5607740ed8cb5006736ec0a3803a8013007c00c8dc9030e37bc0048d9b03c632d401d8f9907f610246fb8dd5080a377a004c01f006e074400c8dc9030e37bc2cb8bf300661f546fb85f103de011c682839308521d743af87610f621ba47a985ff0442002201bc1871bde36ec0fa8038806707440c38def003237245f98bf7002e003c038806b00f234cc65a8dd503ca36ec11a8037046e08cc68282b500660e4a01bc235035206b414685770af2093c0e4821f057d00462d88239205606ac008800f05260a340e6824f0b02087c15f81c6803f007c65a80191b92061c6f780371d8a2daa01ec1871bde16fc2214037803e32d40c38def17e62fdc3898767006e07440f281dd03c636ec6d58d9b1dae37540458df700c600f400b800f200208d42fa82be81172fcc7a08d3304a601c47ba81ee806f00dc6ff403d830e37bc12082551b4236aa01bc7ab003237240c38def0b2e179c2dd862f1bed007e01b81871bde007c6d580191b923e6401e8df71a0a00d407e806f9be6013e31d8dfe806f061c6f7804f1b3607846dd803700b3051c6f34037830e37bc0278d9b03c236ec0a08d6d006e37542de80191b920e543ac8ef108a5013e00f81f11b5500de221801f806e366c0c38def00b2076c6dd801f1bf6) (q (ReplayFast.packedGroup 6 0x64429d84d503de01bc28c81e306120c04900879d030f1d5444c888522f20b2443b412f80de064428c8155030e135445e8467025d061e0c8853b00de14640f1906d0612214417e80c104b2218a08cc1930321029603781910a320dfc1c185f90c2a2144052860f030e1bd2085c06f02aa0e141c1811880df042c46e806f0fed080e1928f86815b02a4056802683f719d43c6414382e20c3c838406f83f601bc148889902e20c8c08385170d2e13441c283830406055c29d835102861e1408a874b239a0532101c171061e080c8388816832714dc0c9420389aa2352009c471002505d6296847902e90806324855082db137c673406f8fee05b403781fba02a238a0bac4dd093501be46a819102ea205c2a3806f01a62262037c06f006221da037c51705ca01ba0f1c3850706055c29d8d7e832714e445e41898a72232a0bac53b040105b63fb81e3202a05b4083829102ea14dc0fd837f07060624443846b0a9a1e0c3c9883b0ee60d14822842a831314dc1c28381084e06843c887930efe1f248d4867f098505d6148810702da07ec08588b30216224c2968175031217f476a884a83130dfc1c18189232d05d60858099014205d41a2884a82db22dc083810b11b2145429b846b06fe0e0c0c9854f0f261dcc21580a1109a0d140b641938216236428a853708d60dfc1c18099032507ee08585170a3622ca0f1d015032214dc0fd81e30403055c10041e383f605dc1488191112a0d44462846703c507ee4718291032214dc25186970a2e07ec403832b040507ee0b8816f0ba20c3c05480d103f605fa101c5170d2e0e141c18d7f060e1aca0f7c385070207ba100c383070a1a5c28b8d7e83fb0d8405f817e83430e141c1855103421e4418082ff0f0907ee1bf838507020e0c6bf8bc917a22f740e6c3ed059906ce28b85650ead06861c28383012e0c1c1848d7e8327154433a842a81a70cec1ad80d2809f0d6c0278eb083232374085c1a111320a443fb810b09ce1af42b7410b8216228c0e688d50a42139c26b819111c61aec81d83ff0ae2221440b88cb0cd2045c2408d851b0d0646273845d02aa1a5c28f8191102e1af48374191839a235408588a309ae0dfc1c28381070614fc0c881930f0a045c3b7888507ce0bb435e86831c61064e1c28381036504be1c283810706064c0618541061204ba0e6c1a1035622620e4c41900b906ae35e9022823344a428f8118834307240d081ab02160e0446a847309ae139c6ec8dcf07663e4c2e78cb107c6378a0c8c385070206420cbc19711a907262a1810b09b607240e641a1834222e20fbc52308e615a20fac7c90de644a414b8e8083e302cc013839f093107be08b90c5077612ba0e6c8cb114611940e641bd87663b742bb800f0741068627381a10d6e15bc0d086b709ce042c0f7844f037907be22e81cc837b06f445141e39026064c46241cd902e232c1a88192839341cc0938f2d08f206fe26385d9054d068608588a303421fdc46588e31fa63b5442841bb8a4a06ea0dec1a10fed064e061819283771adc2b541b3811e3ed20d0c469034106b62b88008823735cc08d41ab9146042e23a810a83470e6c83d4197910a06562b8803681bf0e6406f8653215a48342fc84571a9506460478781095d06263e781878eea10c209ac6530d4a17e4856410b82161514789410b902e0644237845d0216065c292815706fe065444c88b9026a232c1849029030e17e43bd81890ee61fdc21680991d7106861bf8383049614742da419387020e0c2a08192832b0e041c1845d026a0654465419786a20e041c181351196064422e81958186064e76c8e348323042c27286b70add06261c283830a3a027c7d6414382ae0e141c184f90e0a05ea098c0c30c11048e05480ad00da009a088c32b20fd042e272810b08ea15bc35e8898821704d4471810b09ca048c28f851b0221048e195869702ae0e141c187850e961f1c83f868b218d04463fb81111171042e471810b026215042728123117904c6290813109ca0dfc1c084750286147c28d81890732004c6218c451c761fbc2a1847921e60ec4288818b883602ca0c4cf211159050e23a869709ca055c1c2838309f21d1c3aa87d1218e465c3ab86530bf242b479088ad10da405c827810d108e1fbc19f858d054221fa098c69702ae0e141c08383026a050c22e846f0312222c443851b0261062614881890a3e146c3f341898d2e055c1c2838309f21e1c37c86cf030e22a489587ea830f0e041c180c308b5050e79088d4826b15044654131818604be7e3878682470dfc1c08dcf1b860fac7904111820e3c6c2819156821714fc0ab838507020e0c08588e30d2e1d143c084af095a04540ab8383070a1a5c3a387d109f21be43a2874d02220cac1a890c70cfe0daa088c4e50246044444c412386fe0e046e78dc322520fc4078814a8217238c28d810a82230a443fb410b89ca0dfc45c83991b8504162a38ff68203194c8fc40ff8efa018207ec3532049023e1c183850e89004e1cc84e90a52041c33080531f3a11f423d808f0152004c079c5e90825037e29490db1d0203c43e891031f39035e10a842f0e92090a009c0130635034e009811081a3004c09140cd802604d205fc013019902de00981308167004c085409b80260942049c0130479023e009820880ff004c07f40798026) (ReplayFast.packedGroup 6 0xb4c02991eb031502fe0c281e3017e2bfc12d82171cea25cc1948519040d02fe57f80bf03c6061680a8064817f019405f8b230a2a2ca40f792170f3a274c3aa904d014e2b1410b919882cf1c94192834f042a09fc8c940bf817e2c8c4b9824b0de61e4c0f740bf8a3214544b140ab8f3a1d548c740a786c208641a280ab006607f405f80d1014e0612019c11d01ee00ca0b0c32f02cd0196599819104be019208dc5f902f10196032819102c21af4037811a82c3067c03281910d7a098c0b080b903db08cc683419f92e60a440c8c06503222bfc195819f03da087c28f832b0a8a0d847f481850306091406580d1229e0db4329874d0de644a407884e7073e127210fc23d001a087a11ecfe9048a087e7428b22833f2bfc0328191043e08f44b9904f1652274c0cf8ac4847b15141b081850306032c068816f12e5087e4b98ed504a107b65948e8d13a5067e0618541033d06460328aff0322085c742821f0e9639dc12185451646139c0fb419195fe01940c889728327139c0f641918312274c11e8e79043d06262a281710ba20c3c828406583120d94032418996622bfc1958517031247c400686c50d6600a41be845d08d611b426885f905122c8a0c4caff031206444b9825b0325064676a8191048a0964092879f02de07f428180f71f490646195836d00620642144c653215a2c4a103c20706d90a0e3bb83708323145c3a687530f921ddc00a819083132cc457f821f0ea61ddc0c440ab868a02aa112c33b044909665948a631fa62c8a112c79f04b241d2032c06504be2bfa0cbc0c301c904be1b88ed32295035e28b85531d7e405a032c0d715fe04bc0328b3082370354112406584c601944ce8a270a760a4449390fd21ae41b483486530bf2134426c845d215a2a1a032c517032e0584141811b00c90a1e27480de832f25cc705851713a62b1437d8316825f2cc4131812f032e0bc453191751589065e097826306b609940cb912d206e36f418881cb15ba0b6c562419782c20994320863b0c8a065c3cf9075222e18920cbc57100122b745318a1721fa0b8488a412f84c6145c0cb82ed05e20bd416a8287122e2424499812f12820cd40cd86570f9a09ac818428785e20bd419d85311d7646842268eb1001203dc09d8145028202b4756807100e60dec15c8d7d1bd232dc2648dd7079e17120cbc9730a623aec887816f1d6202a4132864101ee03440568ead00ce01c488c8a168237119c0b0811b14b6065c18b42838a76046a032c55320d21e44032898e832f3be483b40d781ae0a440cb80b1164225c48bb8ac2832f098c05c82330506065c67c42838c8a341a12cc4fb21a108ce11980a1013e245a119ca53013a258a06bcaed15fa11ac53e80d70466253a06bc0d71daa290a06bc0d715e908ce04f8233018a2bd212ac53b0da60c5a129c38f07d1094659185eb14c5093e23a8f128487090c4e94245869a2b72121ce35165100361a889d2800b0014006423f800a1b0211eca991a562ca211ac215048508ce36e907c844b274c69a80c101862a4210fcd1d1531085e1a78a98841302fc8af42078ea61ddc0f7c3711651078e0c98972839b09ac7f941a1a2ce00220cbc46708d62c620c9cb2920d6298a0c8c7571579062600a8b28830f444c7f94135826a1a8a00dc32b003504de09b829a825f1d5c499411b91ee26744c78257139500be32b802e823309b40e5410ba06a071c03a8eac814b15140dd86b70d85023e29985d480df148c23990b0803f1d2c3c887c706d6109c34584c28017194c7b1400783523f4400f4005800a056c0c8800b0d3214ac04788b9023223542a384790a22106400384d109b2228c78f91530ac6176403c40078216002c037800711320ca40c8851902aa0e141c18d7f014a154208cc10b001601bc00388990652064428c8155070a0e0c26a92011afe02960d0879d06120b7c0c3408f8322062400580071132001403781910a320e041c180a5226621dc17281a109aa2354465845f0ef202f4839400b80de001c44c8329032214640aa83850706238c34b800b1172023c085c1890321002e471819103121a5c03781910a3205541c283831afe1344005408f8f0a1bc43c887c720fa437c2a9400b80de0cdc34b81910a3205541c283830f0a042c37887910f8e03c483e85531d021a9404c845d0ca617e48034005800a205a003c005102e430c46a811900de064428c815506fe0e141c0838309aa065c6bf907517c22f340e68bd4800b00140c8853b00de14640aa83850706238c34b8337021613e43a3808f03c603c437c87d10f2613440b38e810d4a154c04c90df0ca617e422e90071171001609784df00de064428c800517c2078a002c0050f1e14ac09781910a7601bc43b84d91146001c07890f31172029481c8ec711320d1c172885106a23fe2003c06f0f1e21dc197852b032214640aa837f070a0e0c0b286f10de61e143a6830918a22e948bc849522f62262002c1ef025e064c0c8853b00de146426c80051146024c2a988b908be232a002c351025e128c03781910a32002c00380050f221e4c3ce8e770de61d54734816522f23e1c08d80f483df1ae444c41938a5601bc19783f510ed04be0c8853b00de14640978193111e0ca41a881ef06d63dc43a587531cee1ddc0be80db0aa507be16f82e510fe0b244364193825e))) (q (q (ReplayFast.packedGroup 6 0xc1e1368306830f117c0c343078f921bcc86942c784360b1a180c327064a28da17fc29314410b764bc81b3127106560ca89b085a700dc56842cd94b241ac58f42cb864e0eba06bc46b01ad07060e08212858f0d7477d42b98142030c83142af8a2a0ae415742c38a72273a15fc8f5139e16ac4c642bb864e23a215cc45f13a10ad629c8a60856714644b442938a2a0a4a158c0a11a7d034e2a380d2855f0a642a941a38a56068a0f0c04d03c10a3e1a8828e817f00d405f4247864e091a117c327045d0ab61a8849e85530d1c30a86b4854f0d3c1a889a2812f145c1958096854b0cac1948966853b14641948096853314e44e84029869e00a20c3c357030d0a5e54785eb14550a4e06b90170bfa13dc7e640298bfa00a2138c34f116909be050913683632a0c524904115e5012e2f58a36808f06c4025804706b100d61318034847311e42ae423789f63cca0f0ce5f092a1ad201fc043007e1262034c06900da3fda0efc5170a3202ea0d7c47f035d076e233846b1569075e76b8fd5059d06be33581ae81bb030406e40af83ae030405741d793a203144d141d59b22075c66081d51c3d075e0ef8cbc83a7122c0e981db2221074e6ca81d31b4d069e6c881a703c2074c71241a79c5a075c70f40dd81862a52057c0c3152d029675786a681270f941ec8cc6806b02bc052803504b6037201ac035015e024c3c780a51daa44bc10381a720b6154c3c986f30525061e064828881bb035406e8d348303119c2368ae281c70dc40718796821f14ac1fa40dd81ba061c4db40dd818603144cb40b7821a4562057c09323b609c2052c25b012608e42a48ed5006a476c05284710d7e02bc26c91e1053102be26f8de8814b00d4049854901aa10848ed827904421afc6f08d3508ce11b406d80dd1a0e08dc6ce855b1b960e6454280a5137d00d62a480930c0a185c294842123b611e4110815b0a8e144420d86bf1bea02bc21a84371b96341c2cd80350c620e5c0878df8815f151c0578de1016e09bc0c0802700e6041426e824c8473096c11c42718a921afa11cc1a71daa024c8ed8296834f096c04991db0a921afc11c84dd0a92476c35f907908f2043478f81a70ac508e62a48477047637820d3c5d9067e19c47ab858904e20a9424e8627034e3e541f582390c8d0a3e1a689b084870d3c54b421f88d6258205dc4d912b9024e05d8ed504860a74147809312aa14641b887930de601848ff80f122b22bca049c9b7129a14ec28c82a70de61e4c2a98207043e024c57c42a780c247fc1538aea851f02ec26e8479053a090c0ad8547055a119c154851906e21e4c37987c900c247fc07891590ac63c7c1d185d91d322bc434c852b0a22126c20a86590ef202f414742ad84862bea154ced50486255214ecaaf04873b5414e846712de090c15442ab88ce2b0214ec0bb1daa090c14e8519026e0aa41b887930de6092c73580f122b22722154c13713a10a9e0789158853b0a7419282e5054e0aa43a58e7720aa23f2153c32505ca23d429d85a320fe25b43a98777054e154a154d07f11f90a7649888eb242e145c28a8937012624ba121c0bb053a146412183710f261e743798755049639ac0789159231e163483c8a9e84870a740ad80bb158213741218b2f1d32087c3e88b1f0dee018214ec15b01763b5414e82a909ba0aac121c3470a56049c30a825b04861ad2155c2ab0a2e25e2155c3710f261f243ab897885533b5449c42a78a2a024c4b0429d9daa25ba10fd153099a456205dced501760a7476a821f054e14ec4aa85190aa61e4473b831704b62a0a122c7930f920912153c21f017626f210fced5054e0d4409b82a90aaa41943ce821f12610aa609b835109b225644968e351cf24662153ced5017623f419482a70aaa1e743aa825b135645e41a789a2854f13644e242a189b226fa14ec46708da2b8c4df813712b10a6e28b851912a50a664e292171621061e0608a7a8177093423c854702b6000476a85490536137c09381bf1e3e04143a080bb0cca17647ea86bf06c23d5c14c8261030d0a6e0ad86150a560d1c35a84df024e096c12142998a52482c2888f4d086a08f2057c39f015e112a0dfc1270a8e06fc78f4297852e04dc4e4900d13450a5e4958979003623f20c3c29715e62abc4aa8ad115062804030826b05b2061a14bd1fd05320a6c14b8493201a0b8c4f34297951e2b6414b8a1085372aec8068a6c853324ac49c890f128e0a5e0da82ba852b0cac194897885272bcc4aa912b16090a3e3a08670851b0d448cc42898a7646b212cc25920bd09fe27e8f4e82eb41ec731817484b3400c884425195f60314541424d88da119c5884245955e410c582421788ce085a074c5550dc603a2121c6990a8e11e479581050cb214442ec867100f21d0420e876a847b33746ad80d91a2d08ee236846708d62c1a119c79d043f1d548cc41218256048210cc5170a2a2c9a10bc46b163d081e233846b15d507be68e8aca824304840134191824203dc0a640bf801a067c03290ab030a02fc0c887b6833f019435c800c817f25cc04f8b22814b0c5c060824c801b019405f800d0a4a184c35b86ad08e615bc2b68505091a111a006c0bf00ca3ff4006823301721adc683400d80ca02fc7fe8aff014a00345918b2913a6298c050846120c1064611d8d06817f02fc598418ba1ca) (ReplayFast.packedGroup 6 0x1d2c8638271149908760ab84f30a2e14644b68945048e24620edd1cb1e2907560a281190046152408986bf09be02dc1ab80d503aa069c0608181243107568d58d610a2e032457c41a789b22b9a0a2c1190046274c23c89bd0226043426f80b71ec6194c01880bf034a0d3c8e58145054214e41be86c508c6270a0d2c5170a3223ea0a2c34f06fa0b0c3598393057503f607e896c8277008c4de411994da017e08c82630046017c08c89a30a760bc419c85170d3e0a4409d8911066e051426a84d900ca288c05b8a2508d6419c1864145866e043429d85170aa21e443c98e770de61f247fa830d0d4609b45128653034a14a48c2413b934604ec0a284d1021a0bc487e8653216612741328e18828b14ec836413b8522268c29d85170d3e035c491813b2402154403280b723a504ee14883390a2e1e443c98e770f9247e43299207123a452c492413989aa019208cc02300be268c08c813909a2135429d832b06a2007c73b8e69021a045405f82f3029904e602f832b0a760d4400f8e771cd205f428b81570d2e15443c986f30aea0014018892a8233017c08c84d509b204e453b80b714f204ec48f85ab017e288209dd02d017e026423582fe8233008c02f89a30a761a7c28b85510f221e4c73b86f30f9200c448f8e810ca6046419f92070275001602d800502c904ee05f90c5123a04dc537405f8046268c54e8145209a14ec49585190aa21e4473b805f017e431409d41a58a7641b451390c5143d051608784d5153104ee1648a748273135453e405f8a76017a08cca211502429448f40fd8a2e203a011c1a5004629b4541835b21860bc413281190485017e495906d1455013e2c18e6c806f15c401b8aa48047008c07e81a504c62aba011c21d01fa008c02792050d7202e41248938809f03f4155821d2186019429b802301fa24e48348a36804708741ad833b0046412c35c85df1d6644b400b813b2241008e10e80fd00be076c112833b028a0bd48d081390216013c1bd8022809f04f40a0804e8047008c12886431b21051619d910f04ca191432091a10272042c0d3413993b627b482089e880bf087419d835b006603f4298816f1d763ac405480ad02720344756807300e20aac86181850676075417a844d028a468402f89ef06f6094601186430f65075619d910f04ca19148d081d513dd0926683809f013a28ba10ec0fd034a2aba09cc139223a3ab2099c0710265046e83e90930132046a07ec1a5072e03f41ad90372186067c1ad82f12186099413181190ae200240f7c53709aa41b40f740fd84ae0e5c05f851924021e4c3c8833f04a203f4568826d05d63fd48ed8b0481fb19a418387390e5a0b84124821d01f9095e1cb8a4904ae2bea1cbc39706b6430c81b819f0746099417890c306b60464085890f0ae2251c17081b50b950e8e1ad8e8709f643da1cbc03112a90e563348ada8633145c4b640f18f921bcc19b907d22521a9404c80f10bf20c62183c26114010a5e2369068848715c40048a750cd22a620b9d12f23960d3c4b3896d08be05ca0f7ca630cd228f20efcb230cd22b620d2c1df14da077c0d291db209a28ac0f7892a834b077c12180bf067e06940b8892a848728ac0f7892b1c160a5c54e41ef8a32090a0d2c4d5067e2dcc3c9879d0eaa40bc2c68a9d13ce29d40d2830683bf07bc0ef8395202a24e21cac329072a1a7405f875309aa1ddc5b941ef83be0e5c3ce875503dd0e5e0ef83970746145c56543a386ca48040a1800c872f0d941cb80bf146a1a743a987770746145c28c893687470dc44988e7114610e5e29b834f09aa0e4c33c8936846b135400641df846a476c0ef426f88ce25ba11ac1df209a08d41a783650592043c006853709aa0e4c10f91e31fce0b7c3cb893f127a244c36f826e843f119c10f42358226077e018834f03be02fc29b83970a6e0d3c26a839312f1077e1b2834f23960db43a987770e9a1bcc0ef8517240200341be8653021a11e426f8f630469077e1d1846706e23f9c2aa912f001a02dc0ef43a394be41dc4b643978a2e0cac1cb439f818a1b821cdc979002a25ba1cbc4d50d65090e737906b04850e5628c83291ce21a743a9877706e228c211ac34f23961a743a686f30e4a006411a891b1d0a296211ad077046a25a21c9c51908650e36135832d0e9a0e34399918883e314a40f8439189be29c21c6c6970e961d3439f87c90d4108ae651822a87170b9c69c42c59b22409c16241c9889635341ce81c88703024c1c04387862234da1c2c31101dd024e1c2809306c50e161e983df07c2332a1c1ccdb239e0f346674381a3f633621bfc04d074106864c881a1134d04162b88f5709be17640824273862217ca07dc27301f63ffa1bcc9eb04d627da079c0f300f106860cd898082cf15c40d08ade82c71bcc8fb816309e6059a17dc2e506f10af610a8271211e45920d1c2fb0579011e1a48533203a011a059c0270166068a1afc19b13ed072e1af81ca821309b47dc40f981f20424013437985d227aa0c7c69309521a420c6c18d031e1cfa1bbc2e906d10dd6290849a86df179403e8c9a863b0cdc18e43478a360d1a123cd2b01921c0c123436b80123a7c6f286811bd90d8e7218e5d07b6336a1a5d1e7096e1312002c0eb00090d1e1a7838c868b145c8cb434186aa19a4258431b84be2a3a184c1b51b11)) (q (ReplayFast.packedGroup 6 0x14541594029864e0dda00fc03104f2007c0058023008200a40d28068808309e400f802300520b2400584a3032900a613c801f0016135401880410a32145c02d802904f2007c02f829b016e09c43a58e771a5625b202dc279003e002c26a8279052200a400f805f0082146428b835700e9010613c801f2356017a014c279003e002c01484d5008100a613c803122a244cc2fc82c90cbe0d0c00f805f06ae055c086800b094613cc28c805b005208541388327057a1d2c39f819921e100a60148912808309e401891510592007c02f8357001614dc25182fd0aa208c406387910f261e7408b8e770de61d5404b8271127605948fb80a30081025e01882c9122609e400f805f0a3246aa00fc25d003d01a6123920080b724ec014894e808305f40bd805b01d603d4372823f10f2045c4464027a42e298200fc01f004e1a641a18041021e1e3c295819f1d0e07ba020c26d05d6025a013c03100d2009c02080b504be04342688139214e0a6c29d84d103b20d540e2894d15f207548348aeb08ba037c0c040b58082043403484d1004e032c05a82f121c6194c0d280c923f243f43e8828311e902d6477906b136d01060868069004e010412f80b4816f145c28c8918816b134414d84d500ca429c0974041804e032c0d2898711d2264c17880410f260dc44c64069806201a203ad06512d901a600f80cb004e097c03440418de61f2483e804100ea194c0784069821a01ec14d82490a7601a42a887930f2e1f243b880b5066a035c83691f90d4a252c48286530bf238cc7d0894921ea17942368252816b14ec2a887930f921bcc13c8837122a05148958e8106aa28fc32991bf05d603c204bc0ef1e1d01a64a9906d148d000e14f800301dd010674091f911d1009e018802709a2472c0208351026e0db43a5874d1cee1f2482a84d500ca043418c91cb075e04dc90d846d02022582020c02709a20d940658235021a11e485389ad05f21d343a987c90eee02d2013c041012e01941b2801f004e14d407c84df08f201a429480b7007e022207cc0cb0a9202e403a86bf1a0d025e29b802700830d4409b906501f9009e1b2801f019606942a887930f3a1f243aa82f905aa26b40648345098617e4329802708ce095c07888f4804f09b40e1807b019603a42678099017a01d40b980f90546010470c802702f247ca03ac2b111e6262a00fc01f021e00c404b84d100ea0bac17882d5021214ec086814b022a05b4086814b022a0a6c09781d906aa11240e2845d040e06044a680df15f1076649d906b159904be51c812f148105b68e582ac8213025c00f807505e2032c26c81091376261c47789b30b5602dc4da4109812e1344065807505aa0bc4086814b022a007c23c82eb05f204243a687c9016b032426186531ec6005415f89c6812f007c03a82f10a9205b200fc01f0f1e18ec899401f80ea0bc417582d5019604e40068537016a00c400f8097053615443c88e77218a46fa04bc53723960d441568097053a045c4a2401f834a15443ce8755205e007c4c341c588ce030c1444125822e0ab2024c049200502d605a806523e215443c8879d1cee1d5417c89f1218a25f203ac0751cfd04263ce87550f2239dc8e840ef84da070c08480f880eb032c268825f01de01d482684df053101d62a486bf196e36f44d6810d0292045409281d903ca36b403a8df0824b02d4118835513f103be12f82c901dd04260af82c681df0424136835d09a2032c2a486bf196e36f408684df09d204940a491f12066372c08a8dd7078a47842a887911cee03bc0ec81e51b5a37c40e2915b0bdd0496246821c81df25fc73489fa819700c41b082a104da04942be82eb038638bc0e290710f3e41d428180cb01f2052407781fd00823d0c15142a184be0d84838829983de003212bc46b08ce087c8368a5084a31ac431c86b483df15c4004866903de251a124c98711de416c83642478f261bcc47e905d1329059649d816514710896199913d23ed087670c848f0545076e8f3834b096e0e2424141878796394a03ac07509410596199851902c905ce10d8f8e8053431408b8e770f223f9c90084ef0a960d0200fd06d11dd002e0058065033e1e3a005c01f001604640118029006b145409d4029a2a200d4148802880170464005801f004600d40b9829112d214ec88286fd0de641dc52c417386ae382c90280b702e61464057824d051105ce29d91051cee1e441cd4005800a05ea080c47922b23d8c58781011495002e00f80231392002c26c80b71389002e7058173240a069401a8299132a15443c987c923f211e426f810d001505ce90280350193264c47d906b139d007e00f800c805327644ca85ab11f9007e01481db0232032400f8031021e02fc28a818714c20d1c20b8172803f00a40ed80c90062043c05f912f054a04641ab853b003e39dc0be8e691a560a9458e8961114e29440028e9504e1007e3a58271003e295a0edc0c9021e46dc0148af3027604620eac94d0b5629020a2c3370a760bf411885510efa001209dc46b04a900a60118119027605140ea80bf005226520eac0c9004627220a2c10f13b10326064800c8227085481240c983aa051408c8113017e382c064810d09be429a064c357043a076c26884790a52043405b849b0ca603248a784d9161d03260648d2b235e1bf473b84630f92) (ReplayFast.packedGroup 6 0x9c148801f00d201cc49690430fa21ddc00a895880e701a428b80510a76009c148801f00e61e4c3e48757127101ce236855280d3009c148805b00d2257490289570a2a022a034c0f7003e009c1488069126e02ec486846d0aaa066c3cb871f01dd01a60138291003e48142368069120602d4497807d014203a2034c46d0a56009c19e86b90d62194c148805109b2155412f87910f2a39dc366831701562402028c02704ca01cc03480270522016c0d2805101921d5c3e886f720ed032603980270522016c0644051803e0334274800700e601a4013829100b623ec02888e711da0b9c0cd82ed1c1218ec322805f043e3642039c02704ca009c148805b240a23cc05c86b900e614ac19e801f203e34340cd8982819b009c148805b01a2033407bc265004d033626c801f00b6009c14889ab019a009c148805b003e0cf435c92050d5e02e4479846d1a1a066c47391f520d10346478906b137d03360d289ab13b2260c32b87570bca0b9c7e740a388d6419a03ac91b00ea028a055c2e7236101ce00f807311d5022e90288f104be24848ef825480a3410c3e687350cae03344874027815629240558027003e0344045853b01f61454050846b0276154c3c987250e661dcc26a80510019022e06880270156022c02d89b501421354006905f071e26dc0fd82ae80a3442482f8653071e1e345548a7b04ba01444fe40d181ee145407e813b08d615543c987330e4a028414980ab004e007c0688af908d60ae2068c46b01420d24023852d155e2a0c12e8a010336034402840fd80b602ac07b8027014211ac1499015137503de0458027003e016c055901501ed0146173805081f7022c0558af281ef46dc4da8aa715e214ec10040d19b22194c12840cd865a066c06640ab81fa034429d8515015603ec1a882328157145406880ab01ed03f606883510156022c00f8a2f23321d2c73b8e3514a103ee235855281ef007c90b8a3081a3025c055c0ab05960342055c01f00b6009c05580d113561454050846b231e1d343a987730eee154c27b842b071e417a07ac12d1d0500a6145830300510346055808b004e016c00f80f5139214ec1a891090ca60df455c82e501a2182207ac08b004e007c07a853b06a2041c1ac809901ee46643a58e7702fa03e60618b1e81ef0d441db8ab481eb022c02d89c8819f14dc06740f1869e2682068c0c3163902ae02d91f1003e016c04580ab0d921d2c73b9055064e0ebc58f40ab939226ac28a846b0155033e26a8406812b2b2c04a8ae08117016c067905b004e007c0458245002606042a985550a2e069a045c027019e0344009808b15d1034601380cf01a21e5c36f810700260d641268afb0132065a077c2e7220d03ae17781c081a3016c4de80cf804e033c06880130116293a068c0cf00b61e443ce8755132a39dc1a89055019e007c8cc8a30819f033c01386c90e961d4c73b877720aa03ac083915901a2136458840eb8d921d4c3bb800d09aa03462aa80130499033e013805b019e007c02d80271356004c4e282e509b24792055c0ab0aa5033e233846d002626fa066c2d92311032e26f8ea2818f0d5c54140bd823e03ea039c01f130a41ac4d24027804e255457d906b1491009e02d80730a3202f40138994817b01cc09b807300b641ac4e84073923601cc364874b1cee41544b740b589b224b2059c5192401019e0af8066812f016c4ca409585ae0492034c05b00d101ce02d88fc80d3007c4d540678a52144420d81f08023137c23c8547024e131c79685d902b61a64775841900f2454c90581bf087209a4187801080b7019c034805b0522430c05c819f03d9016e0348067001a085c0a1809700b6151c0938f2d09be11e4263815b0d3214ac3e280b50e8203ec0df8073012a02ca05ac547024e3cb40ad84df08f2131c29586990f8a17643388589083e02548394097856a028c48d405b80b641ac04e82cd05262cba034c0690522019c03490c303c501a6033800d20f2019c0068547024e3cb426f8479098e14a40ad8549020a06e48a9920b0f8a06fc1268fd51e9a10d4134823d061e455435f406780ce01a480a801f0432025c51b8075016d025e034901500ce17440b8809906460a4429b801f0432085c04b80b50aa61b143c987970f3a0c141a687250f921b7c3aa822901ca0be414280bd23f241d457040b595e62c147e98afa812f2b045658fd31575019e0348171062243042e88099061e041c148901502de00cc00980a9015a0344011817f017a019c0a482d5049a1b8429b87e3160901d62358a5880d301d4034821680eb01a429b809700ea028e28c801f14b228dc07f8552812f14dc834807580ea01a405c801f12d20b74286852b0d72345c31e903880eb007c03a893880d301a404b80a308ba11b423380b514be184c02f8a4e816b0a1c52540a3812e146403480a3240a02d405bc5370fba29a205ac069003e28da051c0970a3214dc2a9879d0eaa01a400f8a37065e2924817869d13c609745154097923601a603492050a6e007c3f682dc80d301a423385370fda25ba034c01f00d214dc834807582d62552034c53720d224e202fc4e90315016e48d896f12d23f4c4bc404580660d840ad8699209614cc066834901ee011410d832104ee033a019c16f0066047410480d080670d840fe818301ee00cc28183848083)))) (q (q (ReplayFast.packedGroup 6 0x39dc011c00b20aa4414549401b80620a4400d802300760104251806b006d010601180410077006c03f803b202a2b2c0258aba807701fc00d9015155a2a9c5548fd3145900ce275803a80370a44067802300360254031865705ca3b5402a828f136200cc4ca406380464054273806313b1025600d84a30046033c2b89015012a14fc17283250946167c00482ad0a36045425484ab03be041c273814b1b9e004c7c940cf8036008c80a8fe9019e3b5403580d1139226547e989d081a30d44172859f0222146c3a580f91cee188a035c4e7020e149c03540cf804640547f489d905ca405429f8131165d006e011901500363b545248afb1fa60344579406b83ee01ac2818ed0812b0c9429f80948047008c05140ab80162cd2053c00b1435011600589d680470a44011403386620da42c284f50719008e02286570046029c00c804504ba0b94019825b019e002c06b89810156004c4e040d780160cc429f86c902620ab43a786cd031e284c2f280131619033e005899105ca04443a58e7720aa2972053c0450cae002c00c8045014e02c41728b250bfa028411790168163002c53340a78016008c00c8045014e469417285850a362c92014c2e5033600a2055c4d700d202ac39087c0814b0cc428d85fd20360c2c05240458016008c05880a7008a2cd2058c00b00fe2c0c4eb8a6705ca469485a874b1cee4154596407f84b6008e01180b1209e29b4017c29101620624058904f004600bc03f832b01ad01fe0588023019d00be03f80b1209e008c80a8aad13522a8c16f802e81af01d44d5407f8162008c067807f0162413c01189ab060201d203fc0b10046057404c807f025239d482789ab069e14fc06091010cfa182438082d50dbe038403d815109d62aec2348ab2819f413c55740b1804600c4051c00b1591023e00580b0805f19a40d180a28047008c0c4802e8117002c56f402f8016008c25180cf02ce0d9483a81711daa17441888f070266022c8574023811e035c153802306620b94017836909e2146c3a589c91d92004c05789d104ea2712047c53f01ae008c19884a307ee090c76a808e81af0a4406780230d3e09e476a81b101a3139c293810703ee140c78e81b705a601ae2e88171020e02f40568129029601ac1c340cf85220062039c00b00e5033600580c301822a4a05fc00b22d1023e17280d506ca02bc04740b380162a6a051c34f21224402047cd2501170bbc13340238116405401189a10a7e0c9406e8e7a811740544ec8023064a405406b91011cee1d2c8bc40758a7e0fda039c35f1475010635b862c806b002c59640238522006e80a8b048033002c581401595ee002e005825b0029002e06780cd00322a0c00c800b00462a5c233816a8033002c011801901a2005200cc0e30032005400d80bf0016008c03a851904de05aa00dc01504c6005405f800b0046255458285190c323a8432980b309aa1e4c3ca86f30d9a058404c90e515d202ac183401981c6002c0118041002a02fc03a80e30082002c0118015017e14dc10b85530f261bcc00d80f712f20cbc00c401b92aa42fc579851901460582005c00b0036268a005c0350036005405f869f09aa06cc131800a806b005405f8537006a006c47e89d90a3201cc4e49205137a1354153843280e740342ed89bc806b006c00a80bf0a6e037c14889c9137a145423582a70aa61b1c3ce8755002a006c4ec808f137a40bc1308982803703a400a80bf006a005405f801b01d20c5c73b879106ae06744bc8519038a2cba00dc01b011500d603981188037005414880e91cea00d4593801b15e503a607480ef01e203de2ed801481e324ac09b8a8281df005407480bf0bb6476c29d83171cee1e4405983f7026e0c9449c40b381662552074c0e90117005406f8291017e014408c8a8f1506145404540e9862e39dc3a58035002a037c14891db15760a3457940e39daa005206fce750029035e1a880f081a306cc05f40cf817e0052066c263002903268a5905515a1031e36e816081770c941718366816f0c9417187bc816b0c948ae40979f961ab2049c26b042a066c0da82d918021d0a045c325019d01d6192834f019d01ce0d98a9c801726ac0398537001501ce4de89d9054e19e2033c06703e101a60cd80ee80bb0d4c089405b89a2024a028c351018d009e08c8a6a801709e4005401f8a5a05d200ac0270522005400f805d0a7601d200fc05b00e6007c0288015149e13a41cc853b0a3201a42a9837108ba037c52f40698a521e4c37987c900d229a202dc073003e014402d8015132626242388286803f01442948015003e01cc032847909be146415a84d90aa21e4c18e8a68803f014400a801f00e74814013401f8a32007c2318a60803f007c05b8a3680bb005404b4051802a009c148891a802b0054028805d0a76085c834401580ba0054013920509d211c406f906b165d0176028802700ba01cc148853b01ae25a2039c01508e2017419a84e90a2e04d43e88777004e0a44028853b04de154a02ec027052201cc4bc8015004e14ac35c90390c0e0cf4358865d0cb201742f484e900a20a4429d896912de145405080c301c501ce0138291240a25e2034c11b0639005600f801500d241ac83b86f90fa6022c0398e991561022e00a80510a76009c8349205047501ce8358b0e80d3014429d8297002b) (q (ReplayFast.packedGroup 6 0x1afc0b28dfd0a8e049c3258f2c811701fc861816480ff0124022807f011e028c0ae861d02fa1bf43e48e99005501fe061803480af037c056819b0229007635b801c80731af4019402d826e06d406b402b815600b402b802b04c602ac0168057011e00ac76a803900e701cc08e832901e101ce192832f01f500e601680ab00ae023c0158ed500720494094811e807300b402b80ab011e00ac76a803900e604d408e80f104963a540ba4073815600b402b802b011e3b5401c825b00fe01cc09480fa80ff04c409981390de61d3405b4073813e0c3437a86f30dbe1d340ba80d1226e005201cc103021e040407480ef01fe02d4186402b814e023c015803902060bdc0c34047823e001c0904039811e00ac07c80b90d720cf412f816f0d5e33bc01c807319e100e60859035007201aa015c01f008e00ac35c825f0bbe024400b81c703a501ce0da80730269018e1148fdd0e45015e01680ab240a018c0478103028a015c17c4063828a48140478103003e184c00882f702b602fc2b88df3187230dc03f806300be46741b38e070e9602c401d82270446343c39f8fa1001601f4661407fa40a040c12d808b014602cc0c880a6805b02ac0b1807f00590516902801880c7018c07d832f0239029605980a5016101fe0088164805b097401640578e9639dc03f402d84c2058c055920501aa03340e881671a4a08340ff820b03e634b46908c9d1a4616fc02b802d07c634a405592050c261174322820506460522066c0cd031205120a4c16701aa05240c580450c3a033433e817d1cee07fc3a5860d06ce04420c5c1671b79062606280ce805b00b47948400830f02e407c8cf282c702ac13290150032059c0ad808709260122094c08b04061d34091c6f30329044e04780a28213005406280d081f314340cc8112814b0554192809d02c501860478061023901a60c4818b030e063c668404f8af648ba020c04f1e8500a60278f24800f059c00f8007023a048c07840078052007c0b38041024603bc0cd832d0842088405c80a100d2001c114871f060a411a014c01f02ce010409180ef03360cb4052814302521c9c39287350e9a00a2034c7250e9a1c9c39a801f02ce010409180ef03360cb480987270e3a007c0b380410246108411080b90142001e00f80ef03360884034865701f2050c274852b000e3424084863b1a1904a600f81670082048c077819b065a108411080b9014208b411485f9060a02ec3a687510e661b7c81081e901f214ac274800702123422091c51d062901062108221003e02e405080ff0082001c70a8fc509d20dbc0914041803e03ec28e8041033a1caa020c2210842007c05c80950142059c07d80ff065a08b411485130bf20c2c094819f024601042f286431a15067e295851d065a02842748d0902120a2c39b819d8dee4172084c6530d0e1ab43208d0a804f042401382e301a10666050809d01ed065e00c834f01650656024824b010d04ce0998136816b3a5405a4133849604ca0c8c1cd0e7a02da0c7c18b0792337a0c5c189030e0f7c1e38cd2830f0f8c1f0818683130e0c8e783e5079e393a0c1c4fd1d9d05260a480d106ae04aa0c0c4ff1f3505fe13f904882f704341c8417983ea1d320bac34d056d001629f800482e70d44873400384da000c80841718336028a0b7c25f0165056607780d3020903b665d82ed0622072a048c33b0a661ae476386070d621a640ac82ed1d66412c076809106e60c82069c0d302d505b604380b1208202aa0b5c01b0309059e00c808f05ca028a005c00b06f1059600581668207002c0814161801646920afc00b04f90576005919482b7002c8c0414d801645020a4c00b135d0516005899e8287002c4ba413b80162c6a09cc00b14e504de0058942826b002c550413380162b5a098c00b159d04be00589a68257002c4dc412980162c02092c00b15dd048e0058ae48243002c519411f80162ada08ec00b1555046e0058ac68233002c51d41178016299208ac00b14b9044e0058a548223002c522410f801627aa084c00b13c9041e00589e0820b002c4c04101801627da07fc00b13fd03f60058a1881f7002c4a840f98016256a07bc00b12c903c6005893481df002c48540e980162832071c00b16550386005896a81bf002c50940dd80162a3206bc00b125103460058a7e819f002c4e640ad80162afa054c00b13a9021e0058b2480b3149c743801e8097012c47f80a1120d012e04e809f13bd00961d58025001101260058976807f0e6487686a9092d00de2a08130803f007c00d81850a4e016200fc01b030a4054025801f006e04f40a381410a5a442423c81710ba2417c01f83110b66398c1d0903f0246132a01bc01f0036061408391090ba2137c82f804902de052c7cf80a90241007e025901500360614083814320be007c01b83f10f7500de16a84e3029604b417b801904ba00da025c01b030a0344025852d020e11e42e884df007e09640c8814d025602b2025c0d1010e012c0678dbc81a3006c0c284df020e054a067d0150d7d03267a58b0b0995016e1c0805b01920d8c1eb8e4481930f8c8ee407f801601fa04ac00b148a23e4555407f93ae0324596406b80160682031c00b2335012e00582fb15560b9c4ff40418016291455589ff15de066c2348d908077002c58a4037808a187417c80450e96) (ReplayFast.packedGroup 6 0x1c04f8048800f11d4047805508e2016402e804701d2001c083405d8222001c092404788ea023c238805500b2011c171818680b311d4047805508e21174053825b004e03ec07080f701e2035c89b86d1016d009e0478027024a0474084851d018d009e047807300ba1b7c0728197004e1d3437980610276031406e402780b20d9c05d8027226e02b202ec6f50ea2018402cc11f016e037202ac47508e20984016845d04ba059c04380b1003200d405980a1073d012e0c78caa805f00bc0258d59028a3552025c10f02c63542017cd571aa605246ae40098012109434286831bc5000e19f8002805b00b4017800b00de097c057402d805e002c037825f01aa1af469a400b84c605bc00582150161002e132825f04c600bc0898279001600b402a805905da019c06a80cd071500b6005811304f200bc131825f04ca00b4148804b00b3468c70a81a90c8a11c489f807d019a327a025c26504c600bc0b7804b0226019c02e800b04be09e402c8f97038e01c48f58f8b058a1914238807d1971016603d865700b101ee184811880b30cc403d8059026d01ee1a9809280bb0a440af402d8016097c13280d3021601740aa802d1781017613180b101a6002c033804b02260cc434b816f04be01ec016813706a609ac16c8fdd23261c6c391872f03ce44ec06c805c80f705bc0a68263005e044c02583310d2e019c04e82290e461cac37b851f02d21c9c38e800b04f61cfc14080f90bf2004c031c07d020607aa005c0670096044c198869702de00bc1318265020e0854005817700aa05640808155013a018a005c2650096098c083810502de03041ab8157042a019c08983310d2e097c32b800b05da0a4403d400b84f2040400582db0e85019e1328067014d01ee083869701de147c04e827b229901561ad80d304c6097c132805480cf098c089819b0161016604e913b21f64292025c02f240a012c047811a80ab1e7c83a80ed21ba44fc27d8f0b0c8a43a2025c263005e481408b832d04ca03f40cd816f04be09e402a913b0e561bdc3918e7700560a440a191f709da44140549075222e012a02ac099013a3aec0a1402f80aa00bc0b7826302d9015601786b900b1012e6778fc31f8a38546788cfd03ba3262017c263005e0a4428686bd04c645aa017c0870636098c12f82650d7a00bc05c80670096282c062805522f9019e01c807d00aa097c06a89c904c60c6c35e802f017200e4060807b0a82019a03dc96114a202746744067831a0232017c527005e3f6c0c2403f87321a6401f8067092e106404080f28043051c0118025028201041bd856f0042100c2818d46808300940a08023028e1af42b78473008215ac281807b1a8d01062908022804b008c0a38141010a039c012854303ee0242012c08501ce010c044806d004604f40a38141001a009406481f708e6140c02080ce81cf05040a38023010a14846a38503030611e42b58f930c7e022a067c00d1f2615c40124085819e051c0118475030600cc35b8081027a05041f88085001a00942b8852105d606dc1ba40cf8282051c01184750306093c27d84988117022c6e88de302663712020c56f05d61adc0208f628193013c1d0409180860242045c08b02c6063c6df408b9b9e04d46e14037806e25ba042c5431c360fc40c184c680f7010c290831e80d3150c0c181f900bd008e09e814702820b5403482eb05da008c042801f00f61e7c2818fa503fa01cc0cb801906ce1d348ab812280f70b5403482eb05da007c039807b023a04bc1a8808b06cd01ee03482ed0032029c022835101761d2c73b8029a0aa00d2011c0a700d20bac176819d20f204f40a3814105aa01ec0818e9b005240bc3a587511cee1b7c38f81eb004601ac067818d01ce096c0664023a0aa02b40cd81150c3a096c0114029825600540618d2d033200a42d380c90471067603482ed001a0bac00f813d028e00640bc8049014e028c0818de31d4e19041fe80ab09a62c2c01240298052066624e84791ec6347a034c069052201fa00dc3db003506461ee801a831f0f6400d407d80fa006a0c6c465003506261eb801a82ff0f5400d417d87c2006a0bcc4d7003505d61e8801a82cb0f3c00d4163879a006a0aec3cb003505261e4801a828b0f1c00d4139878a006a09ac3c3003504ce1e0801a82630efc00d412987ca006a093c3e30035043e1ef801a8207179400d40618496018202fc4e102fd000e1758002805f090401740138026017a07cc3350455037e7c9920300b503462d4837e817f0f4c00d4025804a10f202dc05b0826006a05ac3a50035022e3a58e7720aa02b2034c08f05ed00ee2088069003500760ed801b803a2ba401d81ab0035016634f833d197600aa00ec0b50076006c239805912be022c270801c8117022c544801b00762c5c0bc8d1c816b00ec1b280bf1612092c37a86df013e022c5449137162100161b6874b0d2e05540c6851f1d4e1d343798e77000a05ca045c08b138a016405a895e80b300ec1b28058817f01644af40b58cf61d2c73b90551621022e1b09071003702d400d895f1626022c01d903b162e3fa44e2826304be293c25e8a88816b2c4c01d801b12be022c7f489c50a7e2ba41948e7b01862c4200dc01b1625024690e83a0811706b4589866915a901fe047802b00fe195c051407f811600ac34f808f00fe))) (q (q (ReplayFast.packedGroup 6 0x2400090a5001e2c12003c009000200c44aa8a49006a185c582907d01324392002c009001600240008031052a00340038017000a005200bc017001a0024000803100ea09744954017801200040188017121e0ba401b401786a200340028a1d05d20d9c3a58e7720aa2cba00ac00d02e6030c597400586a20012003c011001200040188007002a23f44c189d905d20be43a686f304960a1c4e4401580120004018801104c2097447e89d9134618044ca40118012001c00f8024801f0024005c0210065002601180090c86009c004800b003a06f47c9801a801b009c006400b8116002400e80270016010c1d085b3009e0daa005c0270016007c01f8065005215c402f80108017009c005800d805a0032005c179001602d402a8e52801700240bc8017142a00740058ee7004e003c00880150729005e03e810319bd005607582ef00b900460378066801f3b9c027857106fe03ac17781cf029d002600480230032004403080410422003a008c023003200ac0398056801300b40118009002a004401387cb24063e4c6c282610426053c0868efe8023008c00840158012009c01180df0072083c00b40098046009c00480df002a00260228027001a002401e8023005605e40178d1f00e100be01d80590086435406d802e807b0024011800f007a010c023403d804600ac004803b009618cc01e40098046009c7f28f4b00110116013802300920114026805b00a50056011801480b740f40368014809b005c02d815100ee1f0a022c023008a12540268e2b008f008c02380190056346c3198d4c808b054c021910a8057008c015801180c6003e008800f00d500460088dce8057009c0b5802b23d63b72015c02702d601a430b8045046e3f949018f931b0a052c24a836a804f00ac322802680e718ec01e407181a2054a037c06f19aa058c672406f82ca04a472c406b9bc605246ec405980b23452025c04b00d6335c0a28cdc80d705f40b28e5080973984671815d1cad006e025801b032204a46e1406989723b72033cce11cca05d472a401b8096378c00d8dc480bf01546f184a51ba1015602a812902ea373a02ccd130292346201cc0590071005e038801700e2017c664813119a1015e01381bd01bd005600a805680c71904321801880bf01c40ae81891c75017605780d51a91016602e810f00b1017602e8145017e38f202ece430266393a02cc03902c6063c71c40579b86373c0988dd8807300e47208e3b0292391201cc0391c9a04d472e4039826205fc729400180720002029cd47000101260c18000808f0604000403380660002022c1f7000100fe0dd8000807b0b0400040359ffa0002015d023000100a67f48000804f3c8400040259e260002011c4e70001008635b8000803f1514000401d88e6000200cc56f0001005600a8dcd0266370200ac145017e36fa008cdcd021e3742007c14502c6376a005c40f00390006005808f003e01fc00f800f02ce0bbc0c582610c82191431d81871b6e36cc0098127021e05240008ca91b6a36c404182d11f0a04fc167400f801e007c008807e801f0064007816705f2096c3a58035016639dc6958044801f006400f801505ee00440398167001e0d9c3a58e770052011200ac01f0092059c00a8021002200ac28f83151d4e0482010c16700e6061c8ce8d8b00d60d441b3874b1cee415402b401582ce025402e919d1b15003e0b0801102b5000600786450001003e000802509be408c23b803d005a059c6f490bb0046190c65b81291be100060009005005a0004012800f011e3784884818d0029003e0008025007a11e426f852b012d000626f812d0002132c007803b0cda009423c8ff709f6125c2d480f50bdd005e0be8145017e3312007c12d00d2003c000802d02ce36cc6da81451b610006096800103ae003e1778020800304b476b8001059e0bb41c3827f00be052c03380250d7e45540f04001800200940d7812d0cda130425f8edb002e003c320805b004e052c01f84391e9a072201fc3a100b21212013c027007e31a40948b4c807f05f40878b54804f01bc5a84025804e150c01286450325009e01284df004e002c0b386450c82008c6da8db7021e36ca011c2ef0045009e26f86450c82016c24a80ca804b04b401382ed05de009426f814b092a011a013c12d09be009c76b84cb1fee19ac33684fb0a0a014c03c803f01360c4c2fb8f9902a1009e0968273059e19ac33684df004e3fdc27d803f00a7137c335817b1cc645cc045403f81363b1a013c12d09be075c0a84011805a059c00c80310092023c17c80a30e9a1d4475386f30e3e02ac0ca861300220204009825d014e01ec0314011803200c40b382f90e9a1bcc0ca8049011e028c75380ab00220034309852b0e9e1b3419480bd0552178c3298261014e009c00384e900a61424243803e806300c400f4081814a028a03dc0b102e2029a038c0711c82331c0b28e3880e301c400d81391c9901c6667813319b101be632812718e5019e320805a80c3190401d40598af20e7420f40559962058c656404b9966012c65840479b9637a400d8cb6802b038c00a80ac804f05e40818692802b005475380e0800f00b423a808f003e11d4238808708ea01542388007004e012404782d500e6155a013c08f08ba03fc09280fb00ba027c12d8026800f11d4238808708ea) (ReplayFast.packedGroup 2 0x3a64524865300062aba005c005001200040188954800f00140048001000e2c1401a86130025001e0048001000e0014005805100622554182851f04b6292404e82250bf2004a005c011001200044de4007800a00440048001137a001c3788e77000a00240008e3515f5001e0028009000200c40038955000a)) (q (ReplayFast.packedGroup 1 0x140048001001a002c001800900022bcc582851d006a2bec52480c308c21ee2001c031217e2bcc83e86f10df239dc3e99101218a2a0c56885ab1d02) (ReplayFast.packedGroup 0 0x90002004400289bd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24719 : (runProg 6 (evenMask 217) (s24719,get4 s24719 0) p24719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s24719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4202,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1027 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1856,Z6351,Z1856,Z1856⟩,⟨(R Z2757 u56 56),Z7494,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z176 76),Z4494,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1317,Z5540,Z1317,Z1317⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u106 Z495 106),Z5074,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1472 29),Z5745,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨(R Z772 u80 80),Z5203,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z7313,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5420,Z1095,Z1095⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R (R Z2809 u56 56) u63 63),Z7586,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u8 Z263 8),Z4584,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1356,Z5593,Z1356,Z1356⟩,⟨(R u106 Z2188 106),Z6766,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z542 76),Z5105,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1499 93),Z5802,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3515⟩,⟨⟨Z907,Z5233,Z907,Z907⟩,⟨Z1761,Z6212,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R Z5456 u103 103),Z1148,Z1148⟩,⟨Z1967,Z6540,Z1967,Z1967⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7741,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4630 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1391,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1391,Z1391⟩,⟨Z2232,Z6831,Z2232,Z2232⟩,Z3317⟩,⟨⟨(R u76 Z605 76),Z5132,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),Z7089,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3591⟩,⟨⟨Z967,Z5272,Z967,Z967⟩,⟨Z1820,(R (R Z6297 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4418 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u8 Z2034 8),Z6596,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u106 Z2992 106),(R Z7802 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4730 u63 63) u127 127),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u60 Z1422 60),(R (R Z5707 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u76 Z2275 76),Z6867,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3397⟩,⟨⟨Z671,(R Z5157 u103 103),Z671,Z671⟩,⟨(R u93 Z1593 93),(R Z6028 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R Z7157 u64 64),Z2473,Z2473⟩,Z3639⟩,⟨⟨Z1004,Z5322,Z1004,Z1004⟩,⟨Z1836,(R (R Z6323 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2628,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2628,Z2628⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4218,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,(R (R Z5381 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1862,Z6368,Z1862,Z1862⟩,⟨(R u120 Z2763 120),(R Z7521 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4522 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1327,(R (R Z5550 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u106 Z2173 106),(R Z6672 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u76 Z499 76),Z5082,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1476 29),(R (R Z5760 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6952,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5212,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),Z5426,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z6500,Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R Z7622 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z282,(R Z4591 u103 103),Z282,Z282⟩,⟨Z1360,(R Z5600 u103 103),Z1360,Z1360⟩,⟨Z2199,(R (R Z6782 u16 16) u80 80),Z2199,Z2199⟩,Z3195⟩,⟨⟨(R u76 Z546 76),Z5110,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1503 29),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3531⟩,⟨⟨Z930,Z5245,Z930,Z930⟩,⟨Z1788,(R (R Z6236 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u113 Z2551 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),(R (R Z5463 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7753 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z320,(R (R (R Z4646 u63 63) u103 103) u127 127),Z320,Z320⟩,⟨Z1407,(R (R Z5646 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2238,Z6841,Z2238,Z2238⟩,Z3323⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5138,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5992,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z7121,Z2435,Z2435⟩,Z3613⟩,⟨⟨Z984,(R (R Z5284 u63 63) u127 127),Z984,Z984⟩,⟨Z1824,(R (R Z6309 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4430,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R Z5508 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u8 Z2043 8),Z6606,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5058,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u60 Z1431 60),(R (R Z5716 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z6886 u16 16) u80 80),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3417⟩,⟨⟨Z696,(R (R Z5164 u63 63) u127 127),Z696,Z696⟩,⟨(R (R Z1628 u24 24) u64 64),Z6052,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2483 u80 80),(R (R Z7196 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3647⟩,⟨⟨(R Z1014 u24 24),Z5343,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1844,(R (R Z6332 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u120 Z2660 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R (R Z5389 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1869,Z6408,Z1869,Z1869⟩,⟨(R u120 Z2773 120),Z7532,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z5560 u103 103),Z1343,Z1343⟩,⟨(R u106 Z2178 106),Z6696,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u106 Z503 106),Z5088,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1485 93),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6998,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5217,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u42 42),Z6156,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2521 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R Z5435 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1949,Z6516,Z1949,Z1949⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7717 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z293,Z4602,Z293,Z293⟩,⟨Z1370,(R Z5609 u103 103),Z1370,Z1370⟩,⟨Z2212,(R (R Z6786 u16 16) u80 80),Z2212,Z2212⟩,Z3207⟩,⟨⟨Z551,(R Z5119 u103 103),Z551,Z551⟩,⟨(R u29 Z1507 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3542⟩,⟨⟨Z934,(R (R Z5257 u63 63) u127 127),Z934,Z934⟩,⟨Z1800,Z6260,Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4367 u63 63) u127 127),Z88,Z88⟩,⟨(R u88 Z1179 88),(R Z5473 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1976,(R Z6567 u64 64),Z1976,Z1976⟩,⟨Z2942,(R Z7775 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4688,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1411,(R (R Z5662 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,Z3337⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5143,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1556 29),Z6002,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7137,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3617⟩,⟨⟨Z989,(R (R (R Z5291 u63 63) u103 103) u127 127),Z989,Z989⟩,⟨Z1828,(R (R Z6313 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z5524 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2068 120),Z6624,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z459,Z5063,Z459,Z459⟩,⟨(R u76 Z1451 76),Z5723,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2299 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R Z720 u80 80),Z5178,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6074,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2487 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3656⟩,⟨⟨Z1018,Z5352,Z1018,Z1018⟩,⟨Z1848,(R (R Z6341 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4252 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5410,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z7549,Z2780,Z2780⟩⟩,⟨⟨Z247,(R (R Z4551 u63 63) u127 127),Z247,Z247⟩,⟨Z1351,(R (R Z5576 u63 63) u127 127),Z1351,Z1351⟩,⟨(R u106 Z2184 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z533 u12 12),Z5100,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5790 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z7016,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨Z883,Z5225,Z883,Z883⟩,⟨(R u106 Z1749 106),Z6192,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2526 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),Z5443,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,Z6527,Z1956,Z1956⟩,⟨(R u120 Z2880 120),Z7733,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4619 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,Z5623,Z1380,Z1380⟩,⟨Z2223,(R Z6805 u64 64),Z2223,Z2223⟩,(R u120 Z3305 120)⟩,⟨⟨(R u76 Z593 76),(R (R Z5126 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z5956,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z7084,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3572⟩,⟨⟨Z958,Z5263,Z958,Z958⟩,⟨Z1815,Z6280,Z1815,Z1815⟩,⟨Z2575,(R (R Z7441 u16 16) u80 80),Z2575,Z2575⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1229 88),(R (R Z5480 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1996,Z6580,Z1996,Z1996⟩,⟨(R u106 Z2978 106),Z7785,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u8 Z354 8),Z4703,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1415,(R (R Z5679 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u60 Z2259 60),Z6856,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5149 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z6012,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2466,Z7146,Z2466,Z2466⟩,Z3632⟩,⟨⟨Z997,(R (R Z5312 u63 63) u127 127),Z997,Z997⟩,⟨Z1832,(R (R Z6318 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4469,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5533,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6640,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u76 Z488 76),Z5068,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R Z5730 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3458⟩,⟨⟨(R Z745 u16 16),(R (R Z5192 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u88 Z1647 88),Z6088,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2507 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨Z1023,(R (R Z5362 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1852,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1852,Z1852⟩,⟨Z2734,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2734,Z2734⟩,(R (R Z4188 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1028 88),Z5373,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1857,Z6352,Z1857,Z1857⟩,⟨(R Z2758 u56 56),(R Z7500 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4510 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1321,(R (R Z5541 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z6660,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u76 Z496 76),Z5075,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1473 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R Z773 u80 80),(R (R Z5207 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z7318,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4270,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5421,Z1102,Z1102⟩,⟨Z1936,Z6444,Z1936,Z1936⟩,⟨(R u120 Z2817 120),Z7590,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z264,(R (R Z4587 u63 63) u127 127),Z264,Z264⟩,⟨Z1357,Z5596,Z1357,Z1357⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z543 76),Z5106,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1500,(R (R Z5806 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩,⟨⟨Z908,(R (R Z5234 u63 63) u127 127),Z908,Z908⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4338 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z5458,Z1161,Z1161⟩,⟨Z1968,Z6542,Z1968,Z1968⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7742,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4642 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1394,Z5638,Z1394,Z1394⟩,⟨Z2235,Z6837,Z2235,Z2235⟩,Z3318⟩,⟨⟨(R u76 Z606 76),Z5133,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1533 93),Z5976,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z7091,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨Z979,Z5275,Z979,Z979⟩,⟨Z1821,(R (R Z6298 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4419 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5498 u63 63) u127 127),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2035,(R Z6600 u64 64),Z2035,Z2035⟩,⟨(R Z2994 u124 124),Z7805,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4731 u63 63) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1424,(R Z5709 u103 103),Z1424,Z1424⟩,⟨(R u76 Z2277 76),(R Z6868 u64 64),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3399⟩,⟨⟨(R Z692 u16 16),Z5159,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u127 127),Z6036,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2475,Z7161,Z2475,Z2475⟩,Z3641⟩,⟨⟨Z1005,(R (R Z5326 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1837,(R (R Z6324 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u60 Z2642 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4220,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1032 88),(R Z5382 u103 103),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1865,Z6384,Z1865,Z1865⟩,⟨(R u120 Z2764 120),Z7524,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z194,(R Z4523 u103 103),Z194,Z194⟩,⟨Z1329,(R Z5551 u103 103),Z1329,Z1329⟩,⟨(R u106 Z2174 106),Z6680,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z5083,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u29 Z1477 29),(R Z5762 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6953,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5213,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),(R (R Z5430 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,Z6504,Z1946,Z1946⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7705,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z290,(R Z4592 u103 103),Z290,Z290⟩,⟨Z1362,Z5603,Z1362,Z1362⟩,⟨Z2209,(R (R Z6783 u16 16) u80 80),Z2209,Z2209⟩,Z3202⟩,⟨⟨(R u76 Z547 76),(R (R Z5114 u63 63) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1504 29),(R Z5830 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3533⟩,⟨⟨Z931,(R (R Z5246 u63 63) u127 127),Z931,Z931⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z5465 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,Z6556,Z1973,Z1973⟩,⟨(R u113 Z2921 113),(R Z7758 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,(R (R (R Z4647 u63 63) u103 103) u127 127),Z340,Z340⟩,⟨Z1408,(R (R Z5652 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2239,Z6842,Z2239,Z2239⟩,Z3327⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5139,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨Z2446,Z7122,Z2446,Z2446⟩,Z3614⟩,⟨⟨Z985,(R Z5286 u103 103),Z985,Z985⟩,⟨Z1825,(R (R Z6310 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4438 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),Z6608,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3041⟩,⟨⟨(R u1 Z408 1),Z5060,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1442 76),(R Z5717 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2286 76),(R (R Z6902 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3422⟩,⟨⟨Z714,(R Z5167 u103 103),Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),Z6060,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z7199 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3649⟩,⟨⟨(R Z1015 u24 24),Z5347,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1845,(R (R Z6336 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u120 Z2666 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,(R Z5392 u103 103),Z1039,Z1039⟩,⟨Z1870,Z6412,Z1870,Z1870⟩,⟨(R u120 Z2774 120),Z7537,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4535,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R Z5561 u103 103),Z1344,Z1344⟩,⟨(R u106 Z2180 106),Z6704,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u106 Z504 106),Z5090,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1486 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z7002,Z2329,Z2329⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5220,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6160,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),Z5438,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1950,Z6520,Z1950,Z1950⟩,⟨(R u120 Z2877 120),(R Z7722 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4603,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1374,(R (R Z5616 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2217,(R (R Z6787 u16 16) u80 80),Z2217,Z2217⟩,Z3208⟩,⟨⟨Z555,Z5121,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z5862 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3564⟩,⟨⟨Z936,Z5258,Z936,Z936⟩,⟨(R Z1812 u103 103),Z6264,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4370,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1180 88),Z5475,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1983,(R Z6568 u64 64),Z1983,Z1983⟩,⟨Z2946,Z7776,Z2946,Z2946⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4690 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,Z5663,Z1412,Z1412⟩,⟨Z2247,Z6850,Z2247,Z2247⟩,Z3339⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5146,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1564 29),Z6004,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7138,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3618⟩,⟨⟨Z991,(R (R Z5302 u63 63) u127 127),Z991,Z991⟩,⟨Z1829,(R (R Z6314 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5527,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2070 120),Z6630,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z480 u12 12),Z5064,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1453 76),(R (R Z5724 u63 63) u127 127),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2300 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R Z721 u80 80),(R (R Z5182 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1637 88),Z6076,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2491 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3672⟩,⟨⟨(R u88 Z1020 88),Z5353,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1849,(R (R Z6342 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6428,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7550,Z2785,Z2785⟩⟩,⟨⟨Z255,(R (R Z4552 u63 63) u127 127),Z255,Z255⟩,⟨Z1353,(R (R Z5580 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u106 Z2185 106),Z6725,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z536 u12 12),(R (R Z5101 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5791 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z7039,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3508⟩,⟨⟨Z894,(R Z5227 u103 103),Z894,Z894⟩,⟨(R u106 Z1753 106),Z6196,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2528 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z5449,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1957,Z6528,Z1957,Z1957⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7734,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4620 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1382,(R (R Z5624 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2224,Z6809,Z2224,Z2224⟩,Z3306⟩,⟨⟨(R u76 Z594 76),Z5127,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),Z5960,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z7085,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3574⟩,⟨⟨Z959,Z5266,Z959,Z959⟩,⟨(R Z1817 u103 103),Z6284,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4390 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5482 u103 103),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1999,Z6584,Z1999,Z1999⟩,⟨(R u106 Z2982 106),(R Z7786 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4706 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 Z1417 60),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2269 106),Z6857,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5152,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z6016,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,(R Z7151 u64 64),Z2467,Z2467⟩,Z3633⟩,⟨⟨Z998,Z5314,Z998,Z998⟩,⟨Z1833,(R (R Z6320 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4130⟩⟩,⟨⟨⟨Z141,Z4478,Z141,Z141⟩,⟨Z1309,(R Z5534 u103 103),Z1309,Z1309⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6644,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5071,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u29 Z1469 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R Z747 u16 16),Z5196,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1650 88),Z6092,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2508 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨Z1024,Z5363,Z1024,Z1024⟩,⟨Z1853,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1853,Z1853⟩,⟨Z2743,(R (R Z7486 u16 16) u80 80),Z2743,Z2743⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4210,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1029,(R Z5374 u103 103),Z1029,Z1029⟩,⟨Z1859,Z6360,Z1859,Z1859⟩,⟨(R Z2760 u56 56),Z7515,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4511 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1322,(R Z5543 u103 103),Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z6664,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u76 Z497 76),Z5077,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1474 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨(R Z774 u80 80),Z5209,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z7323,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z5422,Z1113,Z1113⟩,⟨Z1937,(R Z6448 u64 64),Z1937,Z1937⟩,⟨(R u120 Z2820 120),Z7606,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z267,(R (R Z4588 u63 63) u127 127),Z267,Z267⟩,⟨Z1358,(R (R Z5597 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2197,(R (R Z6779 u16 16) u80 80),Z2197,Z2197⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z544 76),(R Z5107 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1501 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3528⟩,⟨⟨Z920,(R Z5239 u103 103),Z920,Z920⟩,⟨Z1770,(R Z6231 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨Z1969,Z6544,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7748,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4643 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1395,(R (R Z5642 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2236,Z6839,Z2236,Z2236⟩,Z3319⟩,⟨⟨(R u76 Z607 76),Z5136,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z7092,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩,⟨⟨Z980,(R (R Z5276 u63 63) u127 127),Z980,Z980⟩,⟨Z1822,(R (R Z6300 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5501,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u8 Z2037 8),Z6602,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2999,Z7821,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4732 u63 63) u127 127),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u60 Z1426 60),Z5712,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2279 106),Z6872,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3412⟩,⟨⟨(R Z694 u16 16),Z5160,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R (R Z6042 u16 16) u80 80),Z1606,Z1606⟩,⟨Z2478,(R (R Z7188 u16 16) u80 80),Z2478,Z2478⟩,Z3642⟩,⟨⟨Z1009,Z5335,Z1009,Z1009⟩,⟨Z1838,(R (R Z6326 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u60 Z2648 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4222 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1033 88),Z5385,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1867,Z6388,Z1867,Z1867⟩,⟨(R u120 Z2771 120),Z7525,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4529,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5554,Z1335,Z1335⟩,⟨(R u106 Z2176 106),(R Z6688 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z5086,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u29 Z1483 29),(R Z5763 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R Z6958 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5214 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4310 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),Z5432,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1947,Z6508,Z1947,Z1947⟩,⟨(R u120 Z2874 120),Z7706,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z291,Z4599,Z291,Z291⟩,⟨Z1368,Z5606,Z1368,Z1368⟩,⟨Z2210,(R (R Z6784 u16 16) u80 80),Z2210,Z2210⟩,Z3205⟩,⟨⟨(R u76 Z548 76),Z5117,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3536⟩,⟨⟨Z932,Z5247,Z932,Z932⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R u113 Z2553 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4363,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),Z5471,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z6560,Z1974,Z1974⟩,⟨(R u113 Z2928 113),Z7769,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R (R (R Z4648 u63 63) u103 103) u127 127),Z343,Z343⟩,⟨Z1409,(R Z5655 u103 103),Z1409,Z1409⟩,⟨Z2240,(R Z6847 u64 64),Z2240,Z2240⟩,Z3333⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5140 u103 103),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1554 29),Z5998,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),Z7126,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3615⟩,⟨⟨Z986,(R Z5287 u103 103),Z986,Z986⟩,⟨Z1826,(R (R Z6311 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4447,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2048 8),Z6616,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3045⟩,⟨⟨(R u65 Z440 65),Z5061,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1445 76),Z5719,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2297 45),Z6907,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3424⟩,⟨⟨(R Z718 u80 80),(R Z5170 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6064,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R (R Z7200 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3651⟩,⟨⟨(R u88 Z1016 88),Z5350,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1846,(R (R Z6338 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u120 Z2673 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4250 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u120 Z2775 120),Z7546,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4547,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R Z5564 u103 103),Z1347,Z1347⟩,⟨(R u106 Z2182 106),(R Z6708 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3105⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z7009,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5221 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u42 42),(R (R Z6176 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1132 88),Z5441,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1951,Z6524,Z1951,Z1951⟩,⟨(R u120 Z2878 120),(R Z7731 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4604,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1375,(R Z5617 u103 103),Z1375,Z1375⟩,⟨Z2220,(R (R Z6791 u16 16) u80 80),Z2220,Z2220⟩,Z3209⟩,⟨⟨Z556,Z5122,Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5868 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2382,Z2382⟩,Z3566⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨(R Z1813 u103 103),Z6268,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4374,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1181 88),Z5476,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1984,Z6572,Z1984,Z1984⟩,⟨(R u60 Z2947 60),Z7780,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4691 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1413,(R (R Z5671 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6854,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3351⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5147 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z6006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7139,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3619⟩,⟨⟨Z992,Z5305,Z992,Z992⟩,⟨Z1830,(R (R Z6315 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4466 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2073 120),Z6632,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5065 u103 103),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u76 Z1456 76),(R Z5726 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2301 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩,⟨⟨Z722,Z5185,Z722,Z722⟩,⟨(R u88 Z1641 88),Z6080,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2505 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R u88 Z1021 88),(R Z5355 u103 103),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,(R (R Z6343 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z7556 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z261 8),(R Z4560 u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1354,(R (R Z5586 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u106 Z2186 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z539 76),Z5103,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),(R Z5794 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3510⟩,⟨⟨Z901,Z5229,Z901,Z901⟩,⟨(R u106 Z1755 106),Z6200,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2529 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z5453 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1962,(R Z6532 u64 64),Z1962,Z1962⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7735,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z300,(R Z4627 u103 103),Z300,Z300⟩,⟨Z1383,(R Z5626 u103 103),Z1383,Z1383⟩,⟨Z2225,Z6810,Z2225,Z2225⟩,(R u120 Z3310 120)⟩,⟨⟨(R u76 Z599 76),Z5129,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1530 93),Z5964,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z7086,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3575⟩,⟨⟨Z960,(R (R Z5267 u63 63) u127 127),Z960,Z960⟩,⟨Z1818,Z6288,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4392 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5483 u103 103),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,⟨(R u106 Z2989 106),Z7797,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4707 u63 63) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1418,(R (R Z5697 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u106 Z2270 106),(R Z6862 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5155,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z7152,Z2469,Z2469⟩,Z3635⟩,⟨⟨Z999,Z5317,Z999,Z999⟩,⟨Z1834,(R (R Z6321 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4482 u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1310,Z5536,Z1310,Z1310⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6648,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z491,(R (R Z5072 u63 63) u127 127),Z491,Z491⟩,⟨(R u29 Z1470 29),Z5738,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R Z748 u16 16),Z5197,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1655 u80 80),Z6096,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨Z1025,(R Z5365 u103 103),Z1025,Z1025⟩,⟨Z1854,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1854,Z1854⟩,⟨Z2754,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2754,Z2754⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1030,Z5380,Z1030,Z1030⟩,⟨Z1860,Z6366,Z1860,Z1860⟩,⟨(R u120 Z2762 120),Z7520,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4519,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1323,Z5545,Z1323,Z1323⟩,⟨(R u106 Z2172 106),Z6668,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z5079,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u29 Z1475 29),(R Z5753 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z776,Z5211,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z7381,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5425,Z1114,Z1114⟩,⟨Z1940,Z6496,Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7611 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z281,(R Z4589 u103 103),Z281,Z281⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨Z2198,(R (R Z6780 u16 16) u80 80),Z2198,Z2198⟩,Z3183⟩,⟨⟨(R u76 Z545 76),Z5109,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1502 29),(R (R Z5816 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3530⟩,⟨⟨Z926,Z5242,Z926,Z926⟩,⟨Z1787,(R (R Z6234 u16 16) u80 80),Z1787,Z1787⟩,⟨(R u113 Z2550 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u24 24),Z5462,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨(R u120 Z2887 120),Z7750,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z314,(R Z4644 u103 103),Z314,Z314⟩,⟨Z1406,Z5645,Z1406,Z1406⟩,⟨Z2237,Z6840,Z2237,Z2237⟩,Z3320⟩,⟨⟨(R u76 Z611 76),(R (R Z5137 u63 63) u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),Z5988,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z7093,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩,⟨⟨Z983,(R Z5277 u103 103),Z983,Z983⟩,⟨Z1823,(R (R Z6308 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5502 u63 63) u127 127),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u8 Z2039 8),Z6604,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z3003 60),(R Z7822 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5057,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u60 Z1428 60),Z5715,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6873 u64 64),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3413⟩,⟨⟨(R Z695 u16 16),Z5163,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6044 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2482,(R (R Z7192 u16 16) u80 80),Z2482,Z2482⟩,Z3644⟩,⟨⟨(R Z1010 u24 24),(R (R Z5339 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1839,(R (R Z6328 u16 16) u80 80),Z1839,Z1839⟩,⟨(R Z2651 u56 56),(R (R Z7472 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4224 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),Z5388,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1868,Z6396,Z1868,Z1868⟩,⟨(R u120 Z2772 120),Z7529,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R (R Z5558 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u106 Z2177 106),Z6692,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z502,(R (R Z5087 u63 63) u127 127),Z502,Z502⟩,⟨(R u93 Z1484 93),(R Z5766 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z6152,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4311 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z5434,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,Z6512,Z1948,Z1948⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7709,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z292,Z4600,Z292,Z292⟩,⟨Z1369,(R (R Z5607 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2211,(R (R Z6785 u16 16) u80 80),Z2211,Z2211⟩,Z3206⟩,⟨⟨Z550,Z5118,Z550,Z550⟩,⟨(R u29 Z1506 29),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3538⟩,⟨⟨Z933,Z5253,Z933,Z933⟩,⟨Z1799,Z6256,Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4366 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1175 88),(R (R Z5472 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1975,Z6564,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7770,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4686,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨Z2241,Z6848,Z2241,Z2241⟩,Z3335⟩,⟨⟨(R u76 Z615 76),Z5142,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1555 29),Z6000,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z7130,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3616⟩,⟨⟨Z988,(R Z5290 u103 103),Z988,Z988⟩,⟨Z1827,(R (R Z6312 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5521,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6620,Z2067,Z2067⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z455,Z5062,Z455,Z455⟩,⟨(R u76 Z1447 76),Z5720,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2298 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3427⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6068,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3652⟩,⟨⟨Z1017,(R (R Z5351 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1847,(R (R Z6340 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4251 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z1873 45),Z6420,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2776 120),Z7548,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,(R (R Z4550 u63 63) u127 127),Z244,Z244⟩,⟨Z1348,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1348,Z1348⟩,⟨(R u106 Z2183 106),(R Z6712 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z531,Z5096,Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z5788 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z7015 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5224,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u42 42),Z6184,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4325,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1133 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1954,Z6525,Z1954,Z1954⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7732 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4615,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1378,Z5620,Z1378,Z1378⟩,⟨Z2221,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2221,Z2221⟩,(R u120 Z3304 120)⟩,⟨⟨Z557,Z5125,Z557,Z557⟩,⟨(R u29 Z1510 29),Z5874,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z7082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3569⟩,⟨⟨Z953,(R Z5260 u103 103),Z953,Z953⟩,⟨(R Z1814 u103 103),Z6272,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5479,Z1200,Z1200⟩,⟨Z1987,Z6576,Z1987,Z1987⟩,⟨(R u60 Z2959 60),(R Z7781 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4692 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1414,Z5675,Z1414,Z1414⟩,⟨(R u60 Z2250 60),(R Z6855 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3352⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5148,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6008,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7145,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3620⟩,⟨⟨Z993,(R (R Z5306 u63 63) u127 127),Z993,Z993⟩,⟨Z1831,(R (R Z6316 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4467 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,Z5532,Z1304,Z1304⟩,⟨(R (R Z2078 u72 72) u103 103),Z6636,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u76 Z486 76),Z5067,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1461 u124 124),(R Z5727 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3456⟩,⟨⟨Z724,(R (R Z5186 u63 63) u127 127),Z724,Z724⟩,⟨(R u88 Z1643 88),Z6084,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2506 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨(R u88 Z1022 88),Z5358,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1851,(R (R Z6344 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2731,(R (R Z7484 u16 16) u80 80),Z2731,Z2731⟩,(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,Z5419,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z6436,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2808 u56 56) u63 63),Z7580,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u8 Z262 8),Z4582,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1355,Z5589,Z1355,Z1355⟩,⟨(R u106 Z2187 106),(R Z6747 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3158⟩,⟨⟨(R u76 Z541 76),Z5104,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1498 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z7054,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3512⟩,⟨⟨Z906,Z5230,Z906,Z906⟩,⟨(R u106 Z1756 106),Z6208,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2530 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5455,Z1146,Z1146⟩,⟨Z1963,Z6536,Z1963,Z1963⟩,⟨(R u120 Z2883 120),(R Z7740 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4628 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1388,(R Z5627 u103 103),Z1388,Z1388⟩,⟨Z2229,(R Z6817 u64 64),Z2229,Z2229⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u76 Z600 76),(R Z5130 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z7088,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩,⟨⟨Z962,(R Z5269 u103 103),Z962,Z962⟩,⟨Z1819,(R (R Z6296 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4402,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5486 u103 103),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2032,Z6592,Z2032,Z2032⟩,⟨(R u106 Z2991 106),Z7800,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4708 u63 63) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u60 Z1420 60),(R (R Z5701 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6863,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5156 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,Z7156,Z2472,Z2472⟩,Z3637⟩,⟨⟨Z1003,Z5318,Z1003,Z1003⟩,⟨Z1835,(R (R Z6322 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2626,(R (R Z7466 u16 16) u80 80),Z2626,Z2626⟩,Z4134⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4491,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1315,Z5537,Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z6652 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u106 Z492 106),Z5073,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1471 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨(R Z771 u80 80),Z5198,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6100 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z7311,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨(R u88 Z1026 88),Z5368,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1855,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1855,Z1855⟩,⟨(R Z2755 u56 56),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24719 ok24719)
